# Seven dimensions for binary nilpotent matrices of size five and rank three

An affine space of 5 × 5 matrices over the two-element field, all nilpotent and of rank three, has at most 128 members. The [paper](paper/nilpotent-flats.pdf) proves the upper bound by a reduction and a finite computation. The example attaining it and the open question come from [J. Nicolas, Section 10.2, pp. 44–47](https://doi.org/10.5281/zenodo.24448224).

## Reproduce the finite computation

The two programs require only C++17 and the standard library. They take no input. On a system with a C++ compiler and Python 3, run the following from the repository root.

```sh
c++ -std=c++17 -O2 search.cpp -o search
c++ -std=c++17 -O2 crosscheck.cpp -o crosscheck
./search > search.txt
./crosscheck > crosscheck.txt
python3 compare.py search.txt crosscheck.txt
```

The original runs used the x64 Visual C++ compiler. In a Developer Command Prompt for Visual Studio, use these commands.

```bat
cl /nologo /std:c++17 /EHsc /O2 /W4 /WX /utf-8 search.cpp
cl /nologo /std:c++17 /EHsc /O2 /W4 /WX /utf-8 crosscheck.cpp
search.exe > search.txt
crosscheck.exe > crosscheck.txt
python compare.py search.txt crosscheck.txt
```

Both programs must exit successfully and end with `PASS: no common lift`. Each enumerates 214,200 admissible matrices with a distinguished diagonal entry fixed to zero. The first also checks the 128 distinct matrices of the lower bound. The comparison script checks both sets of output against the paper, ignoring the numeric anchor IDs, which depend on the encoding. It should print

```text
Agreement on 27 cumulative counts and 20 triples.
Totals: 1328 592 0
```

The three totals count tuples of an anchor and three subspaces. They count the survivors of the initial offset test, the test of linearity at label zero alone, and the test of a common linear part across all labels. See Sections 4 and 5 for the tables and the argument that the search covers every possibility.

- [search.cpp](search.cpp) uses column packing, kernel sizes, fifth powers, least representatives and row cosets.
- [crosscheck.cpp](crosscheck.cpp) puts the distinguished coordinate first and uses row packing, elimination, fourth powers, reduced bases and all row increments. The programs share the mathematical reduction. Neither imports search code or tables from the other.
- [compare.py](compare.py) checks counts. It needs only the Python standard library.

## Check the formal reduction

[Reduction.lean](formal/Reduction.lean) proves the incidence bound, a row constraint and the existence of one linear part shared by all labels. The main theorem `Five.reduction` starts from a hypothetical eight-dimensional affine space. The choice of Jordan representatives, the finite exclusion and the construction attaining dimension seven remain outside the Lean proof.

With elan installed, use the pinned Lean 4.33.0 toolchain and Mathlib revision recorded in [lakefile.toml](formal/lakefile.toml) and [lake-manifest.json](formal/lake-manifest.json). A fresh checkout needs network access for dependencies and the optional binary cache.

```sh
cd formal
lake exe cache get Mathlib.LinearAlgebra.Dual.Lemmas Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.Tactic.Linarith Mathlib.Tactic.Module Mathlib.Tactic.NormNum
lake build Reduction
lake env lean Reduction.lean
lake env leanchecker -v Reduction
```

The file prints the axioms for `Five.incidence`, `Five.common_lift`, `Five.pair_rule` and `Five.reduction`. Each uses only `propext`, `Classical.choice` and `Quot.sound`. The kernel replay should report `replaying Reduction` and exit successfully.

## Manuscript

Compile [the source](paper/nilpotent-flats.tex) twice with `pdflatex -no-shell-escape -halt-on-error nilpotent-flats.tex` in the paper directory. The document uses AMS classes, Latin Modern, microtype, booktabs, TikZ and hyperref.

AI tools developed the argument, wrote the manuscript and produced both implementations in the same investigation. Human mathematical review and peer review are pending. Please include the commit and the section number when reporting an error or earlier result.
