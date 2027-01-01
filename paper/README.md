# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificate.py` | Exact checks of finite data stated in `lean/CayleyGraphsSecondEigenvalue/` (zero floats, standard library only). | Sections 4, 7 | not run for this page |
| `paper/figures/make_discovery_architecture.py` | Section 1 Discovery & Proof Architecture schematic (nominal 7-inch source width, scaled to 0.98 of text width in each edition). | not named in the text | 2 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner at nominal source size (5.90 in x 1.41 in, aspect 4.18:1). | not named in the text | 1 s |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `certificate.out`.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-30-v8 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-30-v10 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `figures/make_discovery_architecture.py`: only comments differ. SHA-256 of the original: `079ed009993877a44ef7bf8e4d61150e8f993b3ddea0f250a280c3b9151d1cfc`; of this copy: `864acbf5d6ab849be0e48be5f7ec24996e9703eadf7428f107fe21d7478fa35a`.
- `figures/make_hero_graphic.py`: only comments differ. SHA-256 of the original: `918b693230d37fa7277b6a2ff35270792691a8fc319d8c5981e3afbe8a980064`; of this copy: `2c9c015677f34a46036acacedb409c241747d390e886a6c7ba8f6503ec7a2560`.
