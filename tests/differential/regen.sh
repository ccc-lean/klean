#!/bin/sh
# 用 Lean 4.14.0 重新生成黄金文件。需要 lean 在 PATH 中。
set -e
cd "$(dirname "$0")"
lean Dump.lean > golden.txt
echo "已写入 golden.txt（$(wc -l < golden.txt) 行）"
