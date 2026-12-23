/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The rule of OEIS A379263, from arbitrary starting values

A sequence is a function `a : ℕ → ℕ` whose first three values are the start.
-/

@[expose] public section

namespace A379263

/-- `m` may follow the terms `a 0, ..., a (n+2)`: it is positive, unused, coprime to `a n`
and not coprime to `a (n+1) * a (n+2)`. -/
def Candidate (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i < n + 3, a i ≠ m) ∧ Nat.Coprime m (a n) ∧ ¬ Nat.Coprime m (a (n + 1) * a (n + 2))

/-- The term `a (n+3)` obeys the rule: it is the least candidate. So "`a` obeys the rule for all
`n < k`" says that the start `a 0, a 1, a 2` gives a sequence with at least `k + 3` terms. -/
def Step (a : ℕ → ℕ) (n : ℕ) : Prop := IsLeast {m | Candidate a n m} (a (n + 3))

/-- A valid start: three positive integers, pairwise distinct. -/
def Start (a : ℕ → ℕ) : Prop :=
  0 < a 0 ∧ 0 < a 1 ∧ 0 < a 2 ∧ a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2

end A379263
