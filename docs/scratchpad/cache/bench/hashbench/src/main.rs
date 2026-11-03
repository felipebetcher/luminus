//! Hashers for a content-addressed cache of elaboration, measured on the
//! shapes the cache hashes: small nodes made of child hashes, token streams
//! of a few hundred bytes to a few KB, and whole files.

use std::arch::x86_64::*;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::time::Instant;

// ---------------------------------------------------------------- BLAKE3, one block

const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const CHUNK_START: u32 = 1;
const CHUNK_END: u32 = 2;
const ROOT: u32 = 8;
const KEYED: u32 = 16;

#[inline(always)]
fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(x);
    s[d] = (s[d] ^ s[a]).rotate_right(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(12);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(y);
    s[d] = (s[d] ^ s[a]).rotate_right(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(7);
}

/// BLAKE3 of a message of at most 64 bytes, as one compression with the
/// flags of a root chunk of one block; the first 16 bytes of the output.
#[inline(always)]
fn blake3_one_block(cv: &[u32; 8], m: &[u32; 16], len: u32, flags: u32) -> u128 {
    let mut s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3], 0, 0, len,
        flags | CHUNK_START | CHUNK_END | ROOT,
    ];
    let mut m = *m;
    for r in 0..7 {
        g(&mut s, 0, 4, 8, 12, m[0], m[1]);
        g(&mut s, 1, 5, 9, 13, m[2], m[3]);
        g(&mut s, 2, 6, 10, 14, m[4], m[5]);
        g(&mut s, 3, 7, 11, 15, m[6], m[7]);
        g(&mut s, 0, 5, 10, 15, m[8], m[9]);
        g(&mut s, 1, 6, 11, 12, m[10], m[11]);
        g(&mut s, 2, 7, 8, 13, m[12], m[13]);
        g(&mut s, 3, 4, 9, 14, m[14], m[15]);
        if r < 6 {
            let mut p = [0u32; 16];
            for i in 0..16 {
                p[i] = m[PERM[i]];
            }
            m = p;
        }
    }
    let w = [s[0] ^ s[8], s[1] ^ s[9], s[2] ^ s[10], s[3] ^ s[11]];
    (w[0] as u128) | (w[1] as u128) << 32 | (w[2] as u128) << 64 | (w[3] as u128) << 96
}

fn words_of(bytes: &[u8]) -> [u32; 16] {
    let mut m = [0u32; 16];
    for (i, chunk) in bytes.chunks(4).enumerate() {
        let mut w = [0u8; 4];
        w[..chunk.len()].copy_from_slice(chunk);
        m[i] = u32::from_le_bytes(w);
    }
    m
}

/// Sixteen messages of one block at once, one in each lane of AVX-512:
/// BLAKE3's way of hashing chunks side by side, applied to independent
/// nodes. `t[w][lane]` is word `w` of the message of `lane`.
#[target_feature(enable = "avx512f")]
unsafe fn blake3_x16(cv: &[u32; 8], t: &[[u32; 16]; 16], lens: &[u32; 16], flags: u32, out: &mut [u128; 16]) {
    macro_rules! gv {
        ($s:ident, $a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {
            $s[$a] = _mm512_add_epi32(_mm512_add_epi32($s[$a], $s[$b]), $x);
            $s[$d] = _mm512_ror_epi32::<16>(_mm512_xor_si512($s[$d], $s[$a]));
            $s[$c] = _mm512_add_epi32($s[$c], $s[$d]);
            $s[$b] = _mm512_ror_epi32::<12>(_mm512_xor_si512($s[$b], $s[$c]));
            $s[$a] = _mm512_add_epi32(_mm512_add_epi32($s[$a], $s[$b]), $y);
            $s[$d] = _mm512_ror_epi32::<8>(_mm512_xor_si512($s[$d], $s[$a]));
            $s[$c] = _mm512_add_epi32($s[$c], $s[$d]);
            $s[$b] = _mm512_ror_epi32::<7>(_mm512_xor_si512($s[$b], $s[$c]));
        };
    }
    let mut m = [_mm512_setzero_si512(); 16];
    for w in 0..16 {
        m[w] = _mm512_loadu_si512(t[w].as_ptr() as *const _);
    }
    let len = _mm512_loadu_si512(lens.as_ptr() as *const _);
    let mut s = [
        _mm512_set1_epi32(cv[0] as i32),
        _mm512_set1_epi32(cv[1] as i32),
        _mm512_set1_epi32(cv[2] as i32),
        _mm512_set1_epi32(cv[3] as i32),
        _mm512_set1_epi32(cv[4] as i32),
        _mm512_set1_epi32(cv[5] as i32),
        _mm512_set1_epi32(cv[6] as i32),
        _mm512_set1_epi32(cv[7] as i32),
        _mm512_set1_epi32(IV[0] as i32),
        _mm512_set1_epi32(IV[1] as i32),
        _mm512_set1_epi32(IV[2] as i32),
        _mm512_set1_epi32(IV[3] as i32),
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
        len,
        _mm512_set1_epi32((flags | CHUNK_START | CHUNK_END | ROOT) as i32),
    ];
    for r in 0..7 {
        gv!(s, 0, 4, 8, 12, m[0], m[1]);
        gv!(s, 1, 5, 9, 13, m[2], m[3]);
        gv!(s, 2, 6, 10, 14, m[4], m[5]);
        gv!(s, 3, 7, 11, 15, m[6], m[7]);
        gv!(s, 0, 5, 10, 15, m[8], m[9]);
        gv!(s, 1, 6, 11, 12, m[10], m[11]);
        gv!(s, 2, 7, 8, 13, m[12], m[13]);
        gv!(s, 3, 4, 9, 14, m[14], m[15]);
        if r < 6 {
            let p = m;
            for i in 0..16 {
                m[i] = p[PERM[i]];
            }
        }
    }
    let mut o = [[0u32; 16]; 4];
    for w in 0..4 {
        _mm512_storeu_si512(o[w].as_mut_ptr() as *mut _, _mm512_xor_si512(s[w], s[w + 8]));
    }
    for lane in 0..16 {
        out[lane] = (o[0][lane] as u128)
            | (o[1][lane] as u128) << 32
            | (o[2][lane] as u128) << 64
            | (o[3][lane] as u128) << 96;
    }
}

// ---------------------------------------------------------------- AES rounds, one per child

const K: [u128; 5] = [
    0x243F6A8885A308D313198A2E03707344,
    0xA4093822299F31D0082EFA98EC4E6C89,
    0x452821E638D01377BE5466CF34E90C6C,
    0xC0AC29B7C97C50DD3F84D5B5B5470917,
    0x9216D5D98979FB1BD1310BA698DFB5AC,
];

#[inline(always)]
unsafe fn v(x: u128) -> __m128i {
    std::mem::transmute(x)
}

/// A node as AES rounds: each child hash goes in as the key of one round,
/// then three rounds mix. Not a cryptographic hash: whoever knows the keys
/// can steer the state.
#[target_feature(enable = "aes,sse2")]
unsafe fn aes_node(header: u128, children: &[u128]) -> u128 {
    let mut s = _mm_xor_si128(v(K[0]), v(header));
    s = _mm_aesenc_si128(s, v(K[1]));
    for &c in children {
        s = _mm_aesenc_si128(s, v(c));
    }
    s = _mm_aesenc_si128(s, v(K[2]));
    s = _mm_aesenc_si128(s, v(K[3]));
    s = _mm_aesenclast_si128(s, v(K[4]));
    std::mem::transmute(s)
}

/// As `aes_node`, with two rounds for each child.
#[target_feature(enable = "aes,sse2")]
unsafe fn aes2_node(header: u128, children: &[u128]) -> u128 {
    let mut s = _mm_xor_si128(v(K[0]), v(header));
    s = _mm_aesenc_si128(s, v(K[1]));
    for &c in children {
        s = _mm_aesenc_si128(_mm_aesenc_si128(s, v(c)), v(K[2]));
    }
    s = _mm_aesenc_si128(s, v(K[3]));
    s = _mm_aesenclast_si128(s, v(K[4]));
    std::mem::transmute(s)
}

// ---------------------------------------------------------------- byte-oriented hashers

type ByteHash = fn(&[u8]) -> u128;

fn h_default64(b: &[u8]) -> u128 {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    b.hash(&mut h);
    h.finish() as u128
}
fn h_sip128(b: &[u8]) -> u128 {
    use siphasher::sip128::{Hasher128, SipHasher13};
    let mut h = SipHasher13::new();
    h.write(b);
    h.finish128().as_u128()
}
fn h_blake3(b: &[u8]) -> u128 {
    let o = blake3::hash(b);
    u128::from_le_bytes(o.as_bytes()[..16].try_into().unwrap())
}
const KEY: [u8; 32] = *b"luminus cache key for this db...";
fn h_blake3_keyed(b: &[u8]) -> u128 {
    let o = blake3::keyed_hash(&KEY, b);
    u128::from_le_bytes(o.as_bytes()[..16].try_into().unwrap())
}
fn h_blake3_ours(b: &[u8]) -> u128 {
    debug_assert!(b.len() <= 64);
    blake3_one_block(&IV, &words_of(b), b.len() as u32, 0)
}
fn h_xxh3(b: &[u8]) -> u128 {
    xxhash_rust::xxh3::xxh3_128(b)
}
fn h_gxhash(b: &[u8]) -> u128 {
    gxhash::gxhash128(b, 0x5eed)
}
fn h_sha256(b: &[u8]) -> u128 {
    use sha2::Digest;
    let o = sha2::Sha256::digest(b);
    u128::from_le_bytes(o[..16].try_into().unwrap())
}

const BYTE_HASHERS: &[(&str, ByteHash)] = &[
    ("std DefaultHasher (SipHash-1-3, 64)", h_default64),
    ("SipHash-1-3 128 (rustc)", h_sip128),
    ("SHA-256 (no SHA-NI here)", h_sha256),
    ("BLAKE3 crate", h_blake3),
    ("BLAKE3 crate, keyed", h_blake3_keyed),
    ("XXH3-128", h_xxh3),
    ("GxHash-128 (AES)", h_gxhash),
];

// ---------------------------------------------------------------- timing

fn best<F: FnMut() -> u128>(reps: usize, mut f: F) -> (f64, u128) {
    let mut best = f64::MAX;
    let mut sink = 0u128;
    for _ in 0..reps {
        let t = Instant::now();
        sink ^= f();
        best = best.min(t.elapsed().as_secs_f64());
    }
    (best, sink)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

// ---------------------------------------------------------------- a DAG of nodes

/// A node of a hash-consed store: a tag, a payload, up to four children
/// before it. 40% leaves, 30% one child, 20% two, 7% three, 3% four.
struct Dag {
    tag: Vec<u32>,
    payload: Vec<u64>,
    children: Vec<[u32; 4]>,
    arity: Vec<u8>,
    level: Vec<u32>,
}

fn make_dag(n: usize) -> Dag {
    let mut r = Rng(0x9E3779B97F4A7C15);
    let mut d = Dag { tag: vec![], payload: vec![], children: vec![], arity: vec![], level: vec![] };
    for i in 0..n {
        let p = r.next() % 100;
        let arity = if i < 16 || p < 40 { 0 } else if p < 70 { 1 } else if p < 90 { 2 } else if p < 97 { 3 } else { 4 };
        let mut c = [0u32; 4];
        let mut level = 0;
        for k in 0..arity {
            // Mostly recent nodes, as a store made bottom-up has.
            let back = if r.next() % 4 == 0 { r.next() as usize % i } else { 1 + r.next() as usize % 64.min(i) };
            let j = i - back.max(1).min(i);
            c[k] = j as u32;
            level = level.max(d.level[j] + 1);
        }
        d.tag.push((r.next() % 27) as u32);
        d.payload.push(i as u64);
        d.children.push(c);
        d.arity.push(arity as u8);
        d.level.push(level);
    }
    d
}

fn dag_bytes(d: &Dag, hashes: &[u128], i: usize, buf: &mut [u8; 96]) -> usize {
    buf[0..4].copy_from_slice(&d.tag[i].to_le_bytes());
    buf[4..12].copy_from_slice(&d.payload[i].to_le_bytes());
    let mut at = 12;
    for k in 0..d.arity[i] as usize {
        buf[at..at + 16].copy_from_slice(&hashes[d.children[i][k] as usize].to_le_bytes());
        at += 16;
    }
    at
}

fn dag_bytes_hasher(d: &Dag, h: ByteHash) -> u128 {
    let n = d.tag.len();
    let mut hashes = vec![0u128; n];
    let mut buf = [0u8; 96];
    for i in 0..n {
        let len = dag_bytes(d, &hashes, i, &mut buf);
        hashes[i] = h(&buf[..len]);
    }
    hashes[n - 1]
}

fn header(d: &Dag, i: usize) -> u128 {
    d.tag[i] as u128 | (d.arity[i] as u128) << 32 | (d.payload[i] as u128) << 64
}

fn dag_aes(d: &Dag, two: bool) -> u128 {
    let n = d.tag.len();
    let mut hashes = vec![0u128; n];
    let mut kids = [0u128; 4];
    for i in 0..n {
        let a = d.arity[i] as usize;
        for k in 0..a {
            kids[k] = hashes[d.children[i][k] as usize];
        }
        hashes[i] = unsafe { if two { aes2_node(header(d, i), &kids[..a]) } else { aes_node(header(d, i), &kids[..a]) } };
    }
    hashes[n - 1]
}

/// The words of a node for one BLAKE3 block: tag, arity and payload in the
/// first four words, then each child hash in four words. A node of four
/// children needs 80 bytes and goes to the crate.
fn node_words(d: &Dag, hashes: &[u128], i: usize) -> ([u32; 16], u32) {
    let mut m = [0u32; 16];
    m[0] = d.tag[i];
    m[1] = d.arity[i] as u32;
    m[2] = d.payload[i] as u32;
    m[3] = (d.payload[i] >> 32) as u32;
    let a = (d.arity[i] as usize).min(3);
    for k in 0..a {
        let h = hashes[d.children[i][k] as usize];
        for w in 0..4 {
            m[4 + 4 * k + w] = (h >> (32 * w)) as u32;
        }
    }
    (m, 16 + 16 * a as u32)
}

fn dag_blake3_ours(d: &Dag) -> u128 {
    let n = d.tag.len();
    let mut hashes = vec![0u128; n];
    for i in 0..n {
        hashes[i] = node_b3(d, &hashes, i);
    }
    hashes[n - 1]
}

fn node_b3(d: &Dag, hashes: &[u128], i: usize) -> u128 {
    if d.arity[i] > 3 {
        let mut buf = [0u8; 96];
        let len = dag_words_bytes(d, hashes, i, &mut buf);
        return h_blake3(&buf[..len]);
    }
    let (m, len) = node_words(d, hashes, i);
    blake3_one_block(&IV, &m, len, 0)
}

/// The same bytes as `node_words`, for nodes too big for one block.
fn dag_words_bytes(d: &Dag, hashes: &[u128], i: usize, buf: &mut [u8; 96]) -> usize {
    buf[0..4].copy_from_slice(&d.tag[i].to_le_bytes());
    buf[4..8].copy_from_slice(&(d.arity[i] as u32).to_le_bytes());
    buf[8..16].copy_from_slice(&d.payload[i].to_le_bytes());
    let mut at = 16;
    for k in 0..d.arity[i] as usize {
        buf[at..at + 16].copy_from_slice(&hashes[d.children[i][k] as usize].to_le_bytes());
        at += 16;
    }
    at
}

/// Nodes by level, sixteen at a time: every node of a level has its
/// children in lower levels, so the nodes of a level are independent.
fn dag_blake3_x16(d: &Dag, order: &[u32], starts: &[usize]) -> u128 {
    let n = d.tag.len();
    let mut hashes = vec![0u128; n];
    let mut t = [[0u32; 16]; 16];
    let mut lens = [0u32; 16];
    let mut out = [0u128; 16];
    for l in 0..starts.len() - 1 {
        let level = &order[starts[l]..starts[l + 1]];
        let mut small = Vec::with_capacity(level.len());
        for &i in level {
            if d.arity[i as usize] > 3 {
                hashes[i as usize] = node_b3(d, &hashes, i as usize);
            } else {
                small.push(i);
            }
        }
        for batch in small.chunks(16) {
            for (lane, &i) in batch.iter().enumerate() {
                let (m, len) = node_words(d, &hashes, i as usize);
                for w in 0..16 {
                    t[w][lane] = m[w];
                }
                lens[lane] = len;
            }
            unsafe { blake3_x16(&IV, &t, &lens, 0, &mut out) };
            for (lane, &i) in batch.iter().enumerate() {
                hashes[i as usize] = out[lane];
            }
        }
    }
    hashes[n - 1]
}

fn main() {
    // The one-block BLAKE3 is BLAKE3: check it against the crate.
    for len in [0usize, 1, 16, 33, 63, 64] {
        let b: Vec<u8> = (0..len as u8).collect();
        assert_eq!(h_blake3_ours(&b), h_blake3(&b), "length {len}");
        let mut key = [0u32; 8];
        for i in 0..8 {
            key[i] = u32::from_le_bytes(KEY[4 * i..4 * i + 4].try_into().unwrap());
        }
        assert_eq!(blake3_one_block(&key, &words_of(&b), len as u32, KEYED), h_blake3_keyed(&b));
    }

    println!("# Small messages: ns per hash, 1M distinct messages, best of 5\n");
    println!("| hasher | 16 B | 32 B | 48 B | 64 B | 128 B | 256 B | 1 KB |");
    println!("|---|--:|--:|--:|--:|--:|--:|--:|");
    let lens = [16usize, 32, 48, 64, 128, 256, 1024];
    let count = 1 << 20;
    let mut data = vec![0u8; 1024 + count * 8];
    let mut r = Rng(7);
    for x in data.iter_mut() {
        *x = r.next() as u8;
    }
    let mut rows: Vec<(&str, Box<dyn Fn(&[u8]) -> u128>)> =
        BYTE_HASHERS.iter().map(|(n, h)| (*n, Box::new(*h) as Box<dyn Fn(&[u8]) -> u128>)).collect();
    rows.push(("BLAKE3, one block, ours (scalar)", Box::new(|b: &[u8]| if b.len() <= 64 { h_blake3_ours(b) } else { u128::MAX })));
    for (name, h) in &rows {
        let mut line = format!("| {name} |");
        for &len in &lens {
            if name.contains("ours") && len > 64 {
                line += " – |";
                continue;
            }
            let n = if len >= 256 { count / 4 } else { count };
            let (t, s) = best(5, || {
                let mut acc = 0u128;
                for i in 0..n {
                    acc ^= h(&data[i * 8..i * 8 + len]);
                }
                acc
            });
            black_box(s);
            line += &format!(" {:.1} |", t * 1e9 / n as f64);
        }
        println!("{line}");
    }

    {
        let n = count;
        let msgs: Vec<[u32; 16]> = (0..n).map(|i| words_of(&data[i * 8..i * 8 + 64])).collect();
        let lens = [64u32; 16];
        let (t, s) = best(5, || {
            let mut acc = 0u128;
            let mut tt = [[0u32; 16]; 16];
            let mut out = [0u128; 16];
            for batch in msgs.chunks(16) {
                for (lane, m) in batch.iter().enumerate() {
                    for w in 0..16 {
                        tt[w][lane] = m[w];
                    }
                }
                unsafe { blake3_x16(&IV, &tt, &lens, 0, &mut out) };
                acc ^= out[0] ^ out[15];
            }
            acc
        });
        black_box(s);
        println!("| BLAKE3, one block, ours, 16 per AVX-512 call | – | – | – | {:.1} | – | – | – |", t * 1e9 / n as f64);
        let (t, s) = best(5, || {
            let mut acc = 0u128;
            for i in 0..n {
                let b = &data[i * 8..i * 8 + 64];
                let h: [u128; 4] = std::array::from_fn(|k| u128::from_le_bytes(b[16 * k..16 * k + 16].try_into().unwrap()));
                acc ^= unsafe { aes_node(h[0], &h[1..]) };
            }
            acc
        });
        black_box(s);
        println!("| AES, one round per child, ours | – | – | – | {:.1} | – | – | – |", t * 1e9 / n as f64);
    }

    println!("\n# Throughput on long input: GB/s, best of 5\n");
    println!("| hasher | 16 KB | 1 MB | 16 MB |");
    println!("|---|--:|--:|--:|");
    let big: Vec<u8> = (0..(16 << 20)).map(|i: u32| (i.wrapping_mul(2654435761) >> 13) as u8).collect();
    for (name, h) in BYTE_HASHERS {
        let mut line = format!("| {name} |");
        for &len in &[16usize << 10, 1 << 20, 16 << 20] {
            let n = (64 << 20) / len;
            let (t, s) = best(5, || {
                let mut acc = 0u128;
                for i in 0..n {
                    let at = (i * 4096) % (big.len() - len + 1);
                    acc ^= h(&big[at..at + len]);
                }
                acc
            });
            black_box(s);
            line += &format!(" {:.2} |", (n * len) as f64 / t / 1e9);
        }
        println!("{line}");
    }

    for n in [256usize << 10, 4 << 20] {
    println!("\n# A DAG of {}K nodes, each hashed from its tag, payload and child hashes: ns per node, best of 3\n", n >> 10);
    let d = make_dag(n);
    let mut by_level: Vec<Vec<u32>> = vec![];
    for i in 0..n {
        let l = d.level[i] as usize;
        if by_level.len() <= l {
            by_level.resize(l + 1, vec![]);
        }
        by_level[l].push(i as u32);
    }
    let mut order = vec![];
    let mut starts = vec![0];
    for l in &by_level {
        order.extend_from_slice(l);
        starts.push(order.len());
    }
    println!("levels: {}, nodes per level: median {}", by_level.len(), {
        let mut s: Vec<usize> = by_level.iter().map(|l| l.len()).collect();
        s.sort();
        s[s.len() / 2]
    });
    println!("\n| hasher | ns per node | crypto |");
    println!("|---|--:|---|");
    for (name, h) in BYTE_HASHERS {
        let (t, s) = best(3, || dag_bytes_hasher(&d, *h));
        black_box(s);
        let crypto = if name.contains("BLAKE3") || name.contains("SHA") { "yes" } else { "no" };
        println!("| {name} | {:.1} | {crypto} |", t * 1e9 / n as f64);
    }
    let (t, s1) = best(3, || dag_blake3_ours(&d));
    println!("| BLAKE3 one block, ours, scalar | {:.1} | yes |", t * 1e9 / n as f64);
    let (t, s2) = best(3, || dag_blake3_x16(&d, &order, &starts));
    println!("| BLAKE3 one block, ours, 16 nodes per AVX-512 call | {:.1} | yes |", t * 1e9 / n as f64);
    assert_eq!(s1, s2, "the batched BLAKE3 gives the scalar's hashes");
    let (t, s) = best(3, || dag_aes(&d, false));
    black_box(s);
    println!("| AES, one round per child, ours | {:.1} | no |", t * 1e9 / n as f64);
    let (t, s) = best(3, || dag_aes(&d, true));
    black_box(s);
    println!("| AES, two rounds per child, ours | {:.1} | no |", t * 1e9 / n as f64);
    }
}
