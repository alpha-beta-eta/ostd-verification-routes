// Replaces `main` of ../../bitmap.rs: every bitmap of 1..=18 clusters, exact and one extra byte,
// every start and length, against a brute-force search. NMIN=0 in the environment adds length 0.
fn main() {
    let nmin: u32 = std::env::var("NMIN").map_or(1, |s| s.parse().unwrap());
    std::panic::set_hook(Box::new(|_| {}));
    let mut n = 0u64;
    let mut bad: std::collections::BTreeMap<&str, (u64, String)> = Default::default();
    for total in 1u32..=18 {
        for bits in 0u64..1 << total {
            for extra in [None, Some(0u8), Some(0xFF)] {
                let mut bytes = bits.to_le_bytes()[..total.div_ceil(8) as usize].to_vec();
                bytes.extend(extra);
                let b = ExfatBitmap { bytes, num_clusters: total + 2 };
                for start in 2..=total + 2 {
                    for want in nmin..=total + 1 {
                        n += 1;
                        let mask = (1u64 << want) - 1;
                        let naive = (start..).take_while(|s| s + want <= total + 2).find(|s| bits >> (s - 2) & mask == 0);
                        let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.find_next_unused_cluster_range(start, want)));
                        let kind = match (&got, naive) {
                            (Err(_), _) => "panic",
                            (Ok(Err(_)), None) => continue,
                            (Ok(Ok(g)), Some(s)) if *g == (s..s + want) => continue,
                            (Ok(Err(_)), Some(_)) => "misses a free range",
                            (Ok(Ok(g)), _) if g.end - g.start != want => "wrong length",
                            (Ok(Ok(g)), _) if g.start < start => "starts before search_start",
                            (Ok(Ok(g)), _) if g.end > total + 2 => "beyond the valid clusters",
                            (Ok(Ok(g)), _) if bits >> (g.start - 2) & mask != 0 => "returns used clusters",
                            _ => "not the first free range",
                        };
                        bad.entry(kind).or_insert_with(|| (0, format!("clusters={total} used={bits:#b} extra={extra:?} start={start} want={want} got={got:?} brute={naive:?}"))).0 += 1;
                    }
                }
            }
        }
    }
    println!("calls={n} bad={}", bad.values().map(|v| v.0).sum::<u64>());
    for (k, (c, e)) in bad { println!("{k}: {c}, first: {e}"); }
}
