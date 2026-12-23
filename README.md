# OEIS A379263 from arbitrary starting values

Each new term is the least unused positive integer coprime to a(n-3) and not coprime to a(n-2)a(n-1). From 1, 2, 3 the sequence stops after 72,888 terms: this was proved by CydeWeys with a Gemini model (Left to Solve, November 2026) and is **not** ours. This repository studies other starts.

Not peer reviewed. No external human review, and no independent AI comparison of the Lean statements with the note so far.

| Result | Lean theorem | File |
|---|---|---|
| A term exists unless every prime of the last two terms divides the term to avoid | `blocked_iff` | `A379263/OddStarts.lean` |
| Three odd starting values: at most 8 terms, attained by 3, 15, 21 | `odd_starts`, `eight_attained` | same |
| First value even, neither 2 nor twice a prime, then two odd values: at most 9 terms, attained by 12, 7, 9 | `even_odd_odd_start`, `nine_attained` | same |
| If every start is finite, lengths are bounded for each fixed pair of second and third values | `length_bounded_of_all_finite` | `A379263/Boundedness.lean` |

Reading the statements: `Step a n` says that a(n+3) obeys the rule, so "`Step a n` for all n < k" means at least k + 3 terms. Definitions are in `A379263/Basic.lean`. The sequence itself from 1, 2, 3 and the computations below are not formalised.

Computed, not in Lean: all 24,360 starts up to 30 stop; every start x, 2, 3 stops (longest: x = 47423, 231,636,561 terms, confirmed by a second program); every start 3, 2, 3r with r prime stops (longest: 122,713,771 terms). Proofs, scope and limits: `note/note.md`. Data columns: three starting values, length, last three terms, and, for the two families, the maximum term.

## Build

```
lake exe cache get
lake build
```

`Challenge.lean` states the six theorems with `sorry`, as the Palomar comparison requires; `Solution.lean` gathers their proofs, and there is no other `sorry`.

Lean 4.36.0, Mathlib v4.36.0. Axioms: propext, Classical.choice, Quot.sound (`lake_build_axioms.txt`).
Programs: `g++ -O2 -fopenmp code/lst.cpp -o lst` (arguments: file of starts, output file, maximum length) and `g++ -O2 code/verif.cpp -o verif` (arguments: the three starting values; about 1 GB of memory).

## Contributions

Valentin Strach asked the question and directed the work. Claude Opus 5.6 (Anthropic) wrote the proofs, the programs, the Lean code and the texts. Licence: Apache 2.0.
