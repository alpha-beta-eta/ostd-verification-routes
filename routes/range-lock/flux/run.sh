#!/bin/bash
# Rebuilds both inputs and checks them. Run in WSL from this directory.
F=../../flux/fx.sh
python3 annotate.py ../range_lock_core.rs annot.txt range_lock_flux.rs
python3 annotate.py ../range_lock_core.rs annot.txt rewrites.txt range_lock_flux_rw.rs
for f in range_lock_flux range_lock_flux_rw; do bash $F strict $f.rs -Fstd-extern-specs "$@"; done
