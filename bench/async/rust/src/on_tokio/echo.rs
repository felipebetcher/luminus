//! echo: serves exactly 50 connections on 127.0.0.1:$ECHO_PORT (default
//! 47001), at most 64 alive; each echoes 32-byte requests until EOF.

use std::collections::VecDeque;
use std::io;

use bench_async::{bench_sizes, check, count_start, count_stop, report};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::runtime::Runtime;
use tokio::task::JoinHandle;

const CONNS: usize = 50;
const WINDOW: usize = 64;

async fn serve(mut s: TcpStream) -> io::Result<()> {
    let mut buf = [0u8; 32];
    loop {
        match s.read_exact(&mut buf).await {
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(()),
            Err(e) => return Err(e),
        }
        s.write_all(&buf).await?;
    }
}

pub fn main(rt: Runtime) {
    let port: u16 = std::env::var("ECHO_PORT")
        .ok()
        .and_then(|p| p.parse().ok())
        .unwrap_or(47001);
    let sizes = bench_sizes();
    let served = rt.block_on(async {
        let listener = TcpListener::bind(("127.0.0.1", port)).await.unwrap();
        let mut live: VecDeque<JoinHandle<io::Result<()>>> = VecDeque::with_capacity(WINDOW);
        let mut served = 0;
        for c in 0..CONNS {
            if live.len() == WINDOW {
                live.pop_front().unwrap().await.unwrap().unwrap();
                served += 1;
            }
            let (s, _) = listener.accept().await.unwrap();
            // One small request in flight per connection: do not let Nagle
            // hold the answer back.
            s.set_nodelay(true).unwrap();
            let conn = serve(s);
            // The last spawn is measured: by then every lock of the task
            // lists is set up (see `bench_async::tokio_sizes`).
            if sizes && c == CONNS - 1 {
                let size = std::mem::size_of_val(&conn);
                count_start();
                live.push_back(tokio::spawn(conn));
                let (allocs, bytes) = count_stop();
                report(size, allocs, bytes);
            } else {
                live.push_back(tokio::spawn(conn));
            }
        }
        drop(listener);
        for h in live {
            h.await.unwrap().unwrap();
            served += 1;
        }
        served
    });
    check(served == CONNS, "echo: 50 connections served");
}
