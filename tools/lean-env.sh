# Source before any lake or lean command:  . tools/lean-env.sh
#
# Turns on Lake's artifact cache, which keeps every compiled module
# keyed by its inputs, so a later build with the same inputs restores
# it instead of compiling it again. Cached outputs are also copied into
# the work tree, so `lake env` and the audit files find them there.
# On Sookie the toolchain and both caches live on the HDD under
# /mnt/data/paf/lean; elsewhere they stay in ~/.elan and ~/.cache.

if [ -f /mnt/data/paf/lean/env.sh ]; then
	. /mnt/data/paf/lean/env.sh
else
	export LAKE_ARTIFACT_CACHE=true
	export LAKE_RESTORE_ARTIFACTS=true
fi
