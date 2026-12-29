# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificate.py` | Standalone parser and exact-arithmetic verifier for Lean 4 certificates and witness tables in `lean/CayleyGraphsSecondEigenvalue/` (zero floats, zero hardcoded answers). | Sections 4, 7 | not run for this page |
| `paper/figures/make_discovery_architecture.py` | Section 1 Discovery & Proof Architecture schematic (`figure*[t]`, 1:1 scale). | not named in the text | 2 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner at 1:1 print scale (5.90 in x 1.41 in, aspect 4.18:1). | not named in the text | 1 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `certificate.out`.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-24-v9 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `figures/make_discovery_architecture.py`: the words are those of the corrected paper; the code and the recorded output are the same. SHA-256 of the original: `c3b363e60e18f6a02f864a182e89960de2f8d0f9aa01fbf0a3396615433707ff`; of this copy: `079ed009993877a44ef7bf8e4d61150e8f993b3ddea0f250a280c3b9151d1cfc`.
