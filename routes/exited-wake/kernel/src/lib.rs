// SPDX-License-Identifier: MPL-2.0
//! Wakes a task that has exited, with safe code only. `wake=` on the command line
//! chooses the scenario.
#![no_std]
#![deny(unsafe_code)]

extern crate alloc;

use alloc::sync::Arc;
use core::sync::atomic::{AtomicBool, Ordering};

use ostd::{
    boot::boot_info,
    power::{ExitCode, poweroff},
    prelude::*,
    sync::{SpinLock, Waiter, Waker},
    task::{Task, TaskOptions},
};

static WAKER: SpinLock<Option<Arc<Waker>>> = SpinLock::new(None);
static LEAVING: AtomicBool = AtomicBool::new(false);

/// `Waiter` is `!Send`, so it cannot be put in a static; a cycle leaks it just as well.
struct Cycle {
    _waiter: Waiter,
    me: spin::Once<Arc<Cycle>>,
}

fn sleeper(scenario: &str) {
    let (waiter, waker) = Waiter::new_pair();
    *WAKER.lock() = Some(waker);
    match scenario {
        "drop" => drop(waiter),
        "forget" => core::mem::forget(waiter),
        "cycle" => {
            #[expect(clippy::arc_with_non_send_sync)]
            let c = Arc::new(Cycle { _waiter: waiter, me: spin::Once::new() });
            c.me.call_once(|| c.clone());
        }
        _ => panic!("unknown scenario"),
    }
    println!("T sleeper returns");
    LEAVING.store(true, Ordering::Release);
}

fn controller(scenario: &'static str) {
    let task = Arc::new(TaskOptions::new(move || sleeper(scenario)).build().unwrap());
    let weak = Arc::downgrade(&task);
    task.start();
    drop(task);
    while !LEAVING.load(Ordering::Acquire) {
        Task::yield_now();
    }
    // With one CPU, the sleeper left the CPU for the last time before we got here.
    for _ in 0..10 {
        Task::yield_now();
    }
    println!("T references to the exited task: {}", weak.strong_count());
    let waker = WAKER.lock().take().unwrap();
    println!("T wake_up = {}", waker.wake_up());
    for _ in 0..10 {
        Task::yield_now();
    }
    println!("T survived");
    poweroff(ExitCode::Success);
}

#[ostd::main]
fn kernel_main() {
    let scenario = boot_info()
        .kernel_cmdline
        .split_whitespace()
        .find_map(|a| a.strip_prefix("wake="))
        .unwrap_or("none");
    println!("T scenario {}", scenario);
    TaskOptions::new(move || controller(scenario)).spawn().unwrap();
    Task::yield_now();
    unreachable!()
}
