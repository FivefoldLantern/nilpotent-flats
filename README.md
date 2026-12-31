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

## Check the theorem in Lean

[Five.seven](formal/Seven.lean) states that the set of possible affine dimensions has greatest element seven. It quantifies over any two-element field and any five-dimensional vector space. An affine space is written as a translate of a linear subspace of endomorphisms. The hypotheses use rank and nilpotence directly. [Attainment](formal/Attainment.lean) constructs the seven-dimensional family. [Dimension](formal/Dimension.lean) restricts any larger family to dimension eight and uses stabilization of kernels to obtain the fifth-power test.

The PDF describes the original reduction and two C++ searches. The Lean extension below proves the upper bound with its own finite checks. It does not take the C++ results or the reported counts as assumptions.

1. [Reduction](formal/Reduction.lean) proves the incidence bound and the existence of a common linear part. [Coordinates](formal/Coordinates.lean) and [Bridge](formal/Bridge.lean) transport every such family to binary coordinates, including changes of basis and origin.
2. [Planes](formal/Planes.lean) and [Truth](formal/Truth.lean) compute the necessary row masks in parallel over all 65,536 corners at each of 256 column and row pairs. The rank test uses the third binary digit of the kernel count. Four kernel elements always pass. The proof only needs this implication.
3. [Explore](formal/Explore.lean) and [Coverage](formal/Coverage.lean) justify the pivot recursion and deletion of equivalent choices. [Anchors](formal/Anchors.lean) checks changes of basis for the first points and directions. The three starting points use codes 72, 20 and 315. The certificate includes the transformations and their inverses, so no Jordan classification is assumed.
4. [Lifts](formal/Lifts.lean) rules out a shared lift by testing necessary row counts and common increments. [Last](formal/Last.lean) checks the terminal lists. [Seven](formal/Seven.lean) identifies those lists with the outputs certified by the search. Their 562, 583 and 5 entries count cases after changing coordinates and pruning. They measure a different stage from the C++ tables.

The encoded lists are untrusted input. Lean checks their coverage and all the exclusions by kernel reduction. These checks can take considerable time and memory. For a serial run, set `LEAN_NUM_THREADS=1` in the shell before building and replaying, especially when checking the eighteen submodules of `Last`.

With elan installed, use the pinned Lean 4.33.0 toolchain and Mathlib revision recorded in [lakefile.toml](formal/lakefile.toml) and [lake-manifest.json](formal/lake-manifest.json). A fresh checkout needs network access for dependencies and the optional binary cache.

```sh
cd formal
lake exe cache get Mathlib.LinearAlgebra.Dual.Lemmas Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.Tactic.Linarith Mathlib.Tactic.Module Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build Seven
lake env lean Seven.lean
lake env leanchecker -v Reduction Attainment BinaryTest Coordinates Setup Planes ShiftMask Truth Explore Catalog Prepare
lake env leanchecker -v Batch72 Batch20 Batch315 Coverage Anchors
lake env leanchecker -v Lifts Last
lake env leanchecker -v Bridge Dimension Seven
```

The final module prints the axioms for `Five.Test.no_picture`, `Five.upper`, `Five.attainment` and `Five.seven`. Each report should list only `propext`, `Classical.choice` and `Quot.sound`. The replay commands include the submodules of `Coordinates` and `Last`. The formal statement does not classify extremizers or certify the intermediate counts printed by the two programs.

## Manuscript

Compile [the source](paper/nilpotent-flats.tex) twice with `pdflatex -no-shell-escape -halt-on-error nilpotent-flats.tex` in the paper directory. The document uses AMS classes, Latin Modern, microtype, booktabs, TikZ and hyperref.

AI tools developed the argument, wrote the manuscript and produced both implementations in the same investigation. Human mathematical review and peer review are pending. Please include the commit and the section number when reporting an error or earlier result.
