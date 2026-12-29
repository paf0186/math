# Coupled Plotkin arrays

The two JSON files here are unmodified copies of `anc/coupled40.json` and `anc/coupled56.json` from Austin Schumer, [*Hadamard matrices of order 6852*, §9 and Proposition 9.1](https://hexagonmath.org/2612.04079v2), [version 2 source archive](https://hexagonmath.org/src/2612.04079v2), 19 December 2026. They are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Schumer obtains the coupled forms from Tables 5 and 6 in Holzmann and Kharaghani, [*On the Plotkin arrays*](https://ajc.maths.uq.edu.au/pdf/22/ocr-ajc-v22-p287.pdf).

The [conversion script](../check_tables.py) permutes the even and odd labels independently, retains signs A and C, and uses AD as the direction. The resulting cells in [Tables.lean](../Tables.lean) are encoded as bytes, with the first column in the least significant byte. The Lean proof checks the decoded cells directly.
