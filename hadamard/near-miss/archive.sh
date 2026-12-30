#!/bin/bash
# The minimal raw files needed by summarize.py, with stable metadata.
set -euo pipefail
tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner -czf raw/inputs.tar.gz \
    raw/input.csv raw/four.csv raw/run*.csv raw/four[0-9]*.csv raw/proof{16,20,28,32} \
    raw/{decoded.csv,wide,polished,details.csv,c8,c12,c16}
wc -c raw/inputs.tar.gz
sha256sum raw/inputs.tar.gz
