//! 1. Tests the facts about `time` that parse.rs assumes, by running the original as_duration.
//! 2. Runs the original arithmetic on the rejected inputs. Compare debug and release.
use std::panic::catch_unwind;
use std::time::Duration;
use time::{Date, Month, OffsetDateTime, PrimitiveDateTime, Time};

fn bits(v: u16, r: std::ops::Range<usize>) -> u16 { (v >> r.start) & ((1 << (r.end - r.start)) - 1) }

fn as_duration(date: u16, tm: u16, inc: u8, off: u8) -> Option<Duration> {
    let year = 1980 + bits(date, 9..16) as u32;
    let month = Month::try_from(bits(date, 5..9) as u8).ok()?;
    let d = Date::from_calendar_date(year as i32, month, bits(date, 0..5) as u8).ok()?;
    let t = Time::from_hms(bits(tm, 11..16) as u8, bits(tm, 5..11) as u8, (bits(tm, 0..5) * 2) as u8).ok()?;
    let ts = PrimitiveDateTime::new(d, t).assume_utc().unix_timestamp();
    assert!((0..=253_402_300_799).contains(&ts) && d.year() == year as i32);
    let mut sec = ts as u64;
    let mut nano = 0u32;
    if inc != 0 { sec += inc as u64 / 100; nano = (inc as u32 % 100) * 10 * 1_000_000; }
    if off & 0x80 != 0 {
        let z = off & 0x7F;
        sec += if z <= 0x3F { z as u64 * 900 } else { (0x80u8 - z) as u64 * 900 };
    }
    Some(Duration::new(sec, nano))
}

fn from_duration(d: Duration) -> bool {
    let Ok(t) = OffsetDateTime::from_unix_timestamp_nanos(d.as_nanos() as i128) else { return false };
    assert!((-999_999..=999_999).contains(&t.year()) && (1..=31).contains(&t.day()) && t.hour() < 24);
    assert!(t.minute() < 60 && t.second() < 60 && t.nanosecond() < 1_000_000_000);
    let _ = (t.year() - 1980) as u16;
    let _ = (t.second() as u32 % 2 * 100 + t.nanosecond() / 10_000_000) as u8;
    true
}

fn align_up(x: usize, a: usize) -> usize {
    assert!(a.is_power_of_two() && a >= 2);
    x.checked_add(a - 1).unwrap() & !(a - 1)
}

fn show<T: std::fmt::Debug>(what: &str, f: impl FnOnce() -> T + std::panic::UnwindSafe) {
    match catch_unwind(f) {
        Ok(v) => println!("{what}: returns {v:?}"),
        Err(e) => println!("{what}: PANIC {}", e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()),
    }
}
use std::hint::black_box as b;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let (mut n, mut ok) = (0u64, 0u64);
    for date in 0..=u16::MAX { for tm in (0..=u16::MAX).step_by(509).chain([u16::MAX]) { for (i, o) in [(0, 0), (255, 0xC0), (199, 0xBF), (100, 0xFF)] {
        n += 1; ok += as_duration(date, tm, i, o).is_some() as u64;
    } } }
    for s in [0, 1, 315532799, 315532800, 253402300799, 253402300800, u64::MAX].into_iter().chain((0..5_000_000).map(|k| k * 60_013)) {
        n += 1; ok += from_duration(Duration::new(s, 999_999_999)) as u64;
    }
    println!("time facts: {n} inputs, {ok} accepted, no panic");
    show("P1 entry=u32::MAX", || { let mut e: u32 = b(u32::MAX); e += 1; e });
    show("P2 size=u64::MAX, align_up", || align_up(b(u64::MAX) as usize, 4096));
    show("P2 size=1<<63, vec!", || vec![0u8; b(1usize << 63)].len());
    show("P3 start_cluster=0", || (b(0u32) - 2) as usize * 4096);
    show("P4 bits 0xF7 + 9, limit check", || (b(0xF7u8) + b(9u8) > 25, 1u32 << (b(0xF7u8) + b(9u8)) as u32));
    show("P4 then align_up(cluster_size=1)", || align_up(5836, 1));
    show("P5 cluster_count=0xFFFFFFFE", || b(0xFFFF_FFFEu32) + 2);
}
