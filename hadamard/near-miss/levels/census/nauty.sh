#!/bin/sh
# Build a private copy in the current scratch directory.
set -eu
file=nauty2_8_9.tar.gz
if ! test -f "$file"; then
    curl -fsSLO "https://pallini.di.uniroma1.it/$file"
fi
echo "c97ab42bf48796a86a598bce3e9269047ca2b32c14fc23e07208a244fe52c4ee  $file" | sha256sum -c
tar xzf "$file"
cd nauty2_8_9
./configure --disable-shared
make -j4 nauty.a
