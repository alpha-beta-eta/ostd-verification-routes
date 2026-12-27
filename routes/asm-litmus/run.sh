#!/bin/bash
# 运行全部 litmus 测试. 在 WSL 中执行: bash run.sh
# Ubuntu 的 herdtools7 包只有程序, 没有 .cat 模型. 模型取自同版本的源码包, 按 sha512 核对后放在缓存目录.
# HERDLIB=<目录> 可以指定已有的模型目录. N=<个数> 指定同时运行几个 herd7.
set -euo pipefail
cd "$(dirname "$0")"
sha=a8acfafe1b95867f50cfac41ec5f5d46f10a14babe3c6a34fcb412b89cbeb163de539f19a7f35690cf4ba1420480b0aaa17a7f4429f8482a810b1405bc224f94
cache=${XDG_CACHE_HOME:-$HOME/.cache}/asm-litmus/herdtools7-7.58
if [ -z "${HERDLIB:-}" ]; then
  HERDLIB=$cache/herd/libdir
  if [ ! -d "$HERDLIB" ]; then
    mkdir -p "$cache"
    curl -fsSL -m 120 -o "$cache/src.tgz" https://github.com/herd/herdtools7/archive/refs/tags/7.58.tar.gz
    echo "$sha  $cache/src.tgz" | sha512sum -c --quiet
    tar xzf "$cache/src.tgz" -C "$cache" --strip-components=1 herdtools7-7.58/herd/libdir
  fi
fi
export HERDLIB
exec python3 run.py
