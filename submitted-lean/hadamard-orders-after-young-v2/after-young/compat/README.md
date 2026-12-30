# Arithmetic dependencies

The submission uses a version of BombieriVinogradov that imports
a fork of PrimeNumberTheoremAnd. The fork contains the particular
L-function and prime number theorem lemmas used by this project.
These checkouts target an earlier Mathlib. The [preparation script](../prepare.sh)
applies the patches here to the revisions in the [manifest](../lake-manifest.json).

* [BombieriVinogradov](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac)
  needs explicit membership in sets, including rectangle borders and
  sets obtained from finite sums. Some estimates also need the new
  ordered product lemmas or explicit arguments to derivative lemmas.
* [PrimeNumberTheoremAnd](https://github.com/kimihiro64/PrimeNumberTheoremAnd/tree/0f15a38c619298b5cd786d39a84dd4bb8997324c)
  needs new import paths and more specific imports. Its logarithmic
  derivative proofs distinguish a product of functions from an explicit
  function returning a product. The integrability proofs use the new
  null measurability and restriction lemmas.
* [Robin1984](https://github.com/kimihiro64/Robin1984/tree/bfa72aec0c25c8ee29cefe4449d778ff30412bee)
  needs an explicit endpoint for the open half-plane in the proof of
  the logarithmic derivative identity.

Tau Ceti and the PNT fork both declare lemmas on sums, derivatives,
Weierstrass factors, the digamma function and cosine. Their statements
can differ even when the names agree. The patches rename the overlapping
PNT declarations and their uses in both projects. The original proofs
are retained.

These patches modify the three upstream projects for Lean 4.38.0-rc2.
All three projects use the Apache License, Version 2.0. See the LICENSE
files in their respective checkouts. The preparation script checks
each patch before applying it and skips a patch already in place.
Use the pinned revisions when regenerating a patch with `git diff`
from the corresponding checkout.
