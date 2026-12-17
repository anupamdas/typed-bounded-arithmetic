use S4_3_isqrt_exists::{extract_isqrt_exists, nat_to_tally, tally_to_nat, val_size};
use std::time::Instant;

fn main() {
    let builder = std::thread::Builder::new().stack_size(64 * 1024 * 1024);
    let handle = builder
        .spawn(|| {
            let start_all = Instant::now();
            for n in 0..=4usize {
                if start_all.elapsed().as_secs_f64() > 25.0 {
                    println!("{{\"stopped_early\": true, \"at_n\": {}}}", n);
                    break;
                }
                let nv = nat_to_tally(n);
                let t0 = Instant::now();
                let rv = extract_isqrt_exists(nv.clone());
                let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
                let r = tally_to_nat(&rv).expect("isqrt output must be valid N1 tally");
                assert!(val_size(&rv) <= val_size(&nv), "norm bound failed at n={}", n);
                assert!(
                    r * r <= n && n < (r + 1) * (r + 1),
                    "isqrt invariant failed at n={}: r={}",
                    n,
                    r
                );
                println!(
                    "{{\"n\": {}, \"r\": {}, \"elapsed_ms\": {:.3}, \"norm_ok\": true, \"matrix_ok\": true}}",
                    n, r, elapsed_ms
                );
            }
        })
        .expect("spawn failed");
    handle.join().expect("thread panicked");
}
