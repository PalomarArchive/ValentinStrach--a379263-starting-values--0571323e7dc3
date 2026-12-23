/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# OEIS A379263 from arbitrary starting values

Rule: each new term is the least unused positive integer that is coprime to the third last term and
not coprime to the product of the last two. A sequence is a function `a : ℕ → ℕ` whose first three
values are the start. `Step a n` says that `a (n + 3)` obeys the rule, so "`Step a n` for all `n < k`"
says that the start gives at least `k + 3` terms, and its negation that it gives at most `k + 2`.

* `blocked_iff`: no term can follow exactly when every prime factor of the last two terms divides the
  third last term;
* `odd_starts`, `eight_attained`: three odd starting values give at most eight terms, and eight is
  attained;
* `even_odd_odd_start`, `nine_attained`: a first value that is even, neither 2 nor twice a prime,
  followed by two odd values gives at most nine terms, and nine is attained;
* `length_bounded_of_all_finite`: if every start gives a finite sequence, then for fixed second and third
  values the lengths are bounded, whatever the first value.

Whether every start gives a finite sequence is open, to our knowledge. That the start `1, 2, 3` stops
after 72888 terms was proved by CydeWeys (Left to Solve, 2026); it is neither used nor proved here.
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

/-- The sequence is blocked after `a (n + 2)`: no candidate exists, exactly when every prime factor of
`a (n + 1) * a (n + 2)` divides `a n`. -/
theorem blocked_iff (a : ℕ → ℕ) (n : ℕ) :
    (¬ ∃ m, Candidate a n m) ↔ ∀ p, p.Prime → p ∣ a (n + 1) * a (n + 2) → p ∣ a n := by sorry

/-- Neither 2 nor twice a prime. Every odd integer is neutral. -/
def Neutral (m : ℕ) : Prop := m ≠ 2 ∧ ∀ p, p.Prime → m ≠ 2 * p

/-- Three odd starting values give at most eight terms: there is no ninth term. -/
theorem odd_starts (a : ℕ → ℕ) (h0 : Odd (a 0)) (h1 : Odd (a 1)) (h2 : Odd (a 2)) :
    ¬ ∀ n < 6, Step a n := by sorry

/-- The start 3, 15, 21 gives eight terms: 3, 15, 21, 5, 7, 10, 2, 4. -/
def start8 : ℕ → ℕ := fun n => [3, 15, 21, 5, 7, 10, 2, 4].getD n 0

/-- Eight terms are attained by three odd starting values. -/
theorem eight_attained : Odd (start8 0) ∧ Odd (start8 1) ∧ Odd (start8 2) ∧ ∀ n < 5, Step start8 n := by sorry

/-- First value even, neither 2 nor twice a prime, then two odd values: at most nine terms. -/
theorem even_odd_odd_start (a : ℕ → ℕ) (h0 : Even (a 0)) (hN : Neutral (a 0))
    (h1 : Odd (a 1)) (h2 : Odd (a 2)) : ¬ ∀ n < 7, Step a n := by sorry

/-- The start 12, 7, 9 gives nine terms: 12, 7, 9, 35, 3, 5, 6, 2, 4. -/
def start9 : ℕ → ℕ := fun n => [12, 7, 9, 35, 3, 5, 6, 2, 4].getD n 0

/-- Nine terms are attained under the hypotheses of `even_odd_odd_start`. -/
theorem nine_attained : Even (start9 0) ∧ Neutral (start9 0) ∧ Odd (start9 1) ∧ Odd (start9 2) ∧ ∀ n < 6, Step start9 n := by sorry

/-- **Boundedness.** If every start gives a finite sequence, then for fixed second and third values
`y, z` the lengths are bounded, whatever the first value. -/
theorem length_bounded_of_all_finite (allFinite : ∀ a : ℕ → ℕ, Start a → ∃ n, ¬ Step a n) (y z : ℕ) :
    ∃ L, ∀ a : ℕ → ℕ, Start a → a 1 = y → a 2 = z → ¬ ∀ n < L, Step a n := by sorry

end A379263
