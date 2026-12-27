cd /mnt/d/anneal-ostd-eval/routes/exfat-fat; T=$(mktemp -d)
RC="rustc +1.100.1"; $RC --version || RC=rustc
$RC -C overflow-checks=on native.rs -o $T/dbg && $RC -O native.rs -o $T/rel
for m in dbg rel; do echo "== $m"; $T/$m 4294967295 2>&1; done; rm -r $T
