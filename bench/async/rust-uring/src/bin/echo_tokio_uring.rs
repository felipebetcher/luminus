// The echo server on tokio-uring: a task per connection, each read and write
// an entry of the ring with a buffer the runtime owns while the kernel works.
// It listens on 127.0.0.1 at the port ECHO_PORT names (47001 by default),
// takes CONNS connections, and echoes each request of 32 bytes until the
// client closes; then it closes its side.

use std::net::SocketAddr;
use tokio_uring::buf::BoundedBuf;
use tokio_uring::net::{TcpListener, TcpStream};

const CONNS: usize = 50;
const REQUEST: usize = 32;

async fn serve(stream: TcpStream) {
    let mut buf = vec![0u8; REQUEST];
    loop {
        let mut have = 0;
        while have < REQUEST {
            let (res, slice) = stream.read(buf.slice(have..)).await;
            buf = slice.into_inner();
            match res {
                Ok(0) | Err(_) => return,
                Ok(n) => have += n,
            }
        }
        let (res, back) = stream.write_all(buf).await;
        buf = back;
        if res.is_err() {
            return;
        }
    }
}

fn main() {
    let port: u16 = std::env::var("ECHO_PORT").ok().and_then(|p| p.parse().ok()).unwrap_or(47001);
    tokio_uring::start(async move {
        let at: SocketAddr = ([127, 0, 0, 1], port).into();
        let listener = TcpListener::bind(at).expect("bind");
        let mut handlers = Vec::with_capacity(CONNS);
        for _ in 0..CONNS {
            let (stream, _) = listener.accept().await.expect("accept");
            handlers.push(tokio_uring::spawn(serve(stream)));
        }
        for handler in handlers {
            handler.await.expect("join");
        }
        println!("echo: {CONNS} connections served");
    });
}
