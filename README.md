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

The final module prints the axioms for `Five.Test.no_picture`, `Five.upper`, `Five.attainment` and `Five.seven`. Each report should list only `propext`, `Classical.choice` and `Quot.sound`. The replay commands include the submodules of `Coordinates` and `Last`. The main theorem determines the greatest dimension. The classification of extremizers remains open here.

## Check the intermediate counts in Lean

The separate Counts target checks both tables in the paper. It also verifies all 128 distinct parameter choices in the example and the local census of 214,200 admissible triples and 3,990 zero-label corners. The checks are memory intensive. Run them one at a time from the same formal directory. To limit parallel work use `export LEAN_NUM_THREADS=1` in a POSIX shell or `$env:LEAN_NUM_THREADS="1"` in PowerShell.

~~~sh
lake build Counts
lake env lean AuditCounts.lean
lake env leanchecker -v Population Parameters Marked Stabilizers OffsetCore ConstantRows Dir16912x0 Dir16912x1 Dir16912x2 Dir16912x3
lake env leanchecker -v Dir16912x4 Dir16912x5 Dir16912x6 Dir16912x7 Dir16912x8 Dir16912x9 Dir16912x10 Dir16912x11 Dir16912x12 Dir16912x13
lake env leanchecker -v Dir16912x14 Dir16912x15 Dir16912x16 Dir16912x17 Dir528x0 Dir528x1 Dir528x2 Dir528x3 Dir528x4 Dir528x5
lake env leanchecker -v Dir528x6 Dir528x7 Dir528x8 Dir528x9 Dir528x10 Dir528x11 Dir528x12 Dir528x13 Dir16400x0 Dir16400x1
lake env leanchecker -v Dir16400x2 Projections Rows16912x0 Rows16912x1 Rows16912x2 Rows16912x3 Rows16912x4 Rows16912x5 Rows16912x6 Rows16912x7
lake env leanchecker -v Rows16912x8 Rows16912x9 Rows16912x10 Rows16912x11 Rows16912x12 Rows16912x13 Rows16912x14 Rows16912x15 Rows16912x16 Rows16912x17
lake env leanchecker -v Rows528x0 Rows528x1 Rows528x2 Rows528x3 Rows528x4 Rows528x5 Rows528x6 Rows528x7Unit0 Rows528x7Unit1 Rows528x7Unit2
lake env leanchecker -v Rows528x7Unit3 Rows528x7Unit4 Rows528x7Unit5 Rows528x7Unit6 Rows528x7Unit7 Rows528x7Unit8 Rows528x7Unit9 Rows528x7Unit10 Rows528x7Unit11 Rows528x7Unit12
lake env leanchecker -v Rows528x7Unit13 Rows528x7Unit14 Rows528x7 Rows528x8 Rows528x9 Rows528x10 Rows528x11 Rows528x12 Rows528x13 Rows16400x0
lake env leanchecker -v Rows16400x1Unit0 Rows16400x1Unit1 Rows16400x1Unit2 Rows16400x1Unit3 Rows16400x1Unit4 Rows16400x1Unit5 Rows16400x1Unit6 Rows16400x1Unit7 Rows16400x1Unit8 Rows16400x1Unit9
lake env leanchecker -v Rows16400x1Unit10 Rows16400x1Unit11 Rows16400x1Unit12 Rows16400x1Unit13 Rows16400x1Unit14 Rows16400x1Unit15 Rows16400x1Unit16 Rows16400x1Unit17 Rows16400x1Unit18 Rows16400x1Unit19
lake env leanchecker -v Rows16400x1Unit20 Rows16400x1Unit21 Rows16400x1Unit22 Rows16400x1Unit23 Rows16400x1Unit24 Rows16400x1Unit25 Rows16400x1Unit26 Rows16400x1Unit27 Rows16400x1Unit28 Rows16400x1Unit29
lake env leanchecker -v Rows16400x1Unit30 Rows16400x1Unit31 Rows16400x1Unit32 Rows16400x1Unit33 Rows16400x1Unit34 Rows16400x1Unit35 Rows16400x1Unit36 Rows16400x1Unit37 Rows16400x1Unit38 Rows16400x1Unit39
lake env leanchecker -v Rows16400x1Unit40 Rows16400x1Unit41 Rows16400x1Unit42 Rows16400x1Unit43 Rows16400x1Unit44 Rows16400x1Unit45 Rows16400x1Unit46 Rows16400x1 Rows16400x2Unit0 Rows16400x2Unit1
lake env leanchecker -v Rows16400x2Unit2 Rows16400x2Unit3 Rows16400x2Unit4 Rows16400x2Unit5 Rows16400x2Unit6 Rows16400x2Unit7 Rows16400x2Unit8 Rows16400x2Unit9 Rows16400x2Unit10 Rows16400x2Unit11
lake env leanchecker -v Rows16400x2Unit12 Rows16400x2Unit13 Rows16400x2Unit14 Rows16400x2Unit15 Rows16400x2Unit16 Rows16400x2Unit17 Rows16400x2 OffsetTotals Rows528x10Case0 Rows528x10Case1
lake env leanchecker -v Rows528x10Case2 Rows528x10Case3 Rows528x10Case4 Rows528x10Case5 Rows528x10Case6 Rows528x10Case7 Rows528x10Case8
~~~

[Population](formal/Population.lean) checks both implications between the row mask and the exact rank and power tests. [Parameters](formal/Parameters.lean) packs the entries in the displayed family. Each of the 128 parameter words gives a distinct pair consisting of the final column and the corner. The final row vanishes.

[Marked](formal/Marked.lean) groups potential first directions into stabilizer orbits. [Stabilizers](formal/Stabilizers.lean) checks transformations fixing the three anchors in the paper's column convention. Their codes are 16912, 528 and 16400. For each orbit, count only spaces avoiding earlier orbits. If the orbit has size e and a space meets it in k nonzero vectors, mark one such vector. By transitivity, counting the spaces through a chosen vector with weight e/k recovers the unmarked count. The checker verifies the orbit, the quotient and the complete list of extensions for each batch. [Projections](formal/Projections.lean) joins the batches and sums by dimension. There are no projections of dimension seven or eight.

[OffsetCore](formal/OffsetCore.lean) generates subspaces of the four-bit space, tests cosets for every allowed offset and searches for a common linear part at zero. [ConstantRows](formal/ConstantRows.lean) proves that attempting a constant lift first preserves the test. A simultaneous lift would have to pass the obstruction test in [Lifts](formal/Lifts.lean). In the zero-dimensional label case the two lift tests coincide. [OffsetTotals](formal/OffsetTotals.lean) adds the weighted contributions in order of increasing projected dimension and then increasing label dimension. The totals are 1,328 tuples, 592 admitting a lift at zero and none admitting one at all labels.

The audit visits all 167 supplemental modules. The kernel checks the stated equalities and finite tests. The interpretation of the enumeration, including the orbit weighting and its correspondence to the printed rows, still calls for mathematical review. The two C++ implementations remain independent checks of these numbers.

## Manuscript

Compile [the source](paper/nilpotent-flats.tex) twice with `pdflatex -no-shell-escape -halt-on-error nilpotent-flats.tex` in the paper directory. The document uses AMS classes, Latin Modern, microtype, booktabs, TikZ and hyperref.

AI tools developed the argument, wrote the manuscript and produced both implementations in the same investigation. Human mathematical review and peer review are pending. Please include the commit and the section number when reporting an error or earlier result.
