/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import A379263.Basic

@[expose] public section

namespace A379263

lemma candidate_congr {a b : ℕ → ℕ} {n m : ℕ} (h : ∀ i < n + 3, a i = b i) :
    Candidate a n m ↔ Candidate b n m := by
  unfold Candidate
  rw [h n (by omega), h (n + 1) (by omega), h (n + 2) (by omega)]
  have : (∀ i < n + 3, a i ≠ m) ↔ (∀ i < n + 3, b i ≠ m) :=
    forall₂_congr fun i hi => by rw [h i hi]
  rw [this]

/-- The greedy sequence from `x, y, z`: it obeys the rule as long as a candidate exists. -/
lemma exists_greedy (x y z : ℕ) : ∃ g : ℕ → ℕ, g 0 = x ∧ g 1 = y ∧ g 2 = z ∧
    ∀ n, (∃ m, Candidate g n m) → Step g n := by
  classical
  let G : ℕ → ℕ → ℕ := fun n => Nat.rec (fun i => if i = 0 then x else if i = 1 then y else z)
    (fun k f => Function.update f (k + 3) (sInf {m | Candidate f k m})) n
  have hS : ∀ n, G (n + 1) = Function.update (G n) (n + 3) (sInf {m | Candidate (G n) n m}) :=
    fun _ => rfl
  have stable : ∀ n k i, i < n + 3 → G (n + k) i = G n i := by
    intro n k i hi
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, hS, Function.update_of_ne (by omega), ih]
  have hg : ∀ n i, i < n + 3 → G i i = G n i := by
    intro n i hi
    rcases Nat.le_total i n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (stable i k i (by omega)).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact stable n k (n + k) hi
  refine ⟨fun i => G i i, ?_, ?_, ?_, ?_⟩
  · rfl
  · exact hg 0 1 (by omega)
  · exact hg 0 2 (by omega)
  · intro n hn
    have hc : ∀ m, Candidate (fun i => G i i) n m ↔ Candidate (G n) n m :=
      fun m => candidate_congr (fun i hi => hg n i hi)
    have e : G (n + 3) (n + 3) = sInf {m | Candidate (G n) n m} := by
      rw [hg (n + 1) (n + 3) (by omega), hS, Function.update_self]
    have hne : {m | Candidate (G n) n m}.Nonempty := by
      obtain ⟨m, hm⟩ := hn
      exact ⟨m, (hc m).mp hm⟩
    refine ⟨?_, fun m hm => ?_⟩
    · show Candidate _ n (G (n + 3) (n + 3))
      rw [hc, e]
      exact Nat.sInf_mem hne
    · show G (n + 3) (n + 3) ≤ m
      rw [e]
      exact Nat.sInf_le ((hc m).mp hm)

/-- The fourth term is bounded independently of the first one. -/
lemma fourth_term_le {a : ℕ → ℕ} (h : Step a 0) (h1 : 0 < a 1) (h2 : 0 < a 2) :
    a 3 ≤ (a 1 * a 2) ^ 4 := by
  obtain ⟨_, _, c1, c2⟩ := h.1
  obtain ⟨p, hp, h3, h4⟩ := Nat.Prime.not_coprime_iff_dvd.mp c2
  have h5 : ¬ p ∣ a 0 := fun h5 => hp.one_lt.ne' (Nat.dvd_one.mp (c1 ▸ Nat.dvd_gcd h3 h5))
  have hle : p ≤ a 1 * a 2 := Nat.le_of_dvd (Nat.mul_pos h1 h2) h4
  have m1 : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have m2 : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have m3 : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have : ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ p ^ k ≠ a 0 ∧ p ^ k ≠ a 1 ∧ p ^ k ≠ a 2 := by
    by_contra hcon
    push Not at hcon
    have q1 := hcon 1 (by omega) (by omega)
    have q2 := hcon 2 (by omega) (by omega)
    have q3 := hcon 3 (by omega) (by omega)
    have q4 := hcon 4 (by omega) (by omega)
    omega
  obtain ⟨k, k1, k4, n0, n1, n2⟩ := this
  have hc : Candidate a 0 (p ^ k) := by
    refine ⟨pow_pos hp.pos _, fun i hi => ?_, ?_, ?_⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact n0.symm
      · exact n1.symm
      · exact n2.symm
    · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr h5)
    · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_pow_self p (by omega), h4⟩
  calc a 3 ≤ p ^ k := h.2 hc
    _ ≤ p ^ 4 := Nat.pow_le_pow_right hp.pos k4
    _ ≤ (a 1 * a 2) ^ 4 := Nat.pow_le_pow_left hle 4

/-- Two sequences with the same start that obey the rule coincide. -/
lemma greedy_unique {a g : ℕ → ℕ} {N : ℕ} (h0 : a 0 = g 0) (h1 : a 1 = g 1) (h2 : a 2 = g 2)
    (ha : ∀ n < N, Step a n) (hg : ∀ n < N, Step g n) : ∀ i < N + 3, a i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.lt_or_ge i 3 with h | h
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
      have hc : ∀ m, Candidate a n m ↔ Candidate g n m :=
        fun m => candidate_congr fun j hj => ih j hj (by omega)
      have A := ha n (by omega)
      have B := hg n (by omega)
      exact le_antisymm (A.2 ((hc _).mpr B.1)) (B.2 ((hc _).mp A.1))

/-- If every start is finite, the length is bounded for each fixed start. -/
lemma length_bounded_of_start (allFinite : ∀ a : ℕ → ℕ, Start a → ∃ n, ¬ Step a n) (x y z : ℕ) :
    ∃ N, ∀ a : ℕ → ℕ, Start a → a 0 = x → a 1 = y → a 2 = z → ¬ ∀ n < N, Step a n := by
  classical
  obtain ⟨g, g0, g1, g2, hg⟩ := exists_greedy x y z
  by_cases hd : Start g
  swap
  · refine ⟨0, fun a da h0 h1 h2 => absurd ?_ hd⟩
    unfold Start at da ⊢
    rwa [g0, g1, g2, ← h0, ← h1, ← h2]
  replace allFinite := allFinite g hd
  have hN := Nat.find_spec allFinite
  have hlt : ∀ n < Nat.find allFinite, Step g n := fun n hn => not_not.mp (Nat.find_min allFinite hn)
  refine ⟨Nat.find allFinite + 1, fun a _ h0 h1 h2 H => hN (hg _ ?_)⟩
  have e := greedy_unique (h0.trans g0.symm) (h1.trans g1.symm) (h2.trans g2.symm)
    (fun n hn => H n (by omega)) hlt
  exact ⟨_, (candidate_congr e).mp (H _ (by omega)).1⟩

/-- For fixed `y, z` and fourth term `w`, all large enough first terms give bounded lengths. -/
lemma length_bounded_of_large (allFinite : ∀ a : ℕ → ℕ, Start a → ∃ n, ¬ Step a n) (y z w : ℕ) :
    ∃ N M, ∀ a : ℕ → ℕ, Start a → M < a 0 → a 1 = y → a 2 = z → a 3 = w → ¬ ∀ n < N, Step a n := by
  classical
  obtain ⟨g, g0, g1, g2, hg⟩ := exists_greedy y z w
  by_cases hd : Start g
  swap
  · refine ⟨1, 0, fun a da _ h1 h2 h3 H => absurd ?_ hd⟩
    obtain ⟨c0, c1, _⟩ := (H 0 (by omega)).1
    have u1 : a 1 ≠ a 3 := c1 1 (by omega)
    have u2 : a 2 ≠ a 3 := c1 2 (by omega)
    have u0 : 0 < a 3 := c0
    unfold Start at da ⊢
    rw [g0, g1, g2, ← h1, ← h2, ← h3]
    exact ⟨da.2.1, da.2.2.1, u0, da.2.2.2.2.2, u1, u2⟩
  replace allFinite := allFinite g hd
  set K := Nat.find allFinite with hK
  have hN : ¬ Step g K := Nat.find_spec allFinite
  have hlt : ∀ n < K, Step g n := fun n hn => not_not.mp (Nat.find_min allFinite hn)
  refine ⟨K + 2, ∑ i ∈ Finset.range (K + 3), g i, fun a _ h0 h1 h2 h3 H => ?_⟩
  have petit : ∀ i < K + 3, g i < a 0 := fun i hi =>
    lt_of_le_of_lt (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)) h0
  -- a candidate for `a` at `n+1` is a candidate for `g` at `n` other than `a 0`
  have hc : ∀ n m, (∀ i < n + 3, a (i + 1) = g i) →
      (Candidate a (n + 1) m ↔ Candidate g n m ∧ a 0 ≠ m) := by
    intro n m e
    unfold Candidate
    rw [show a (n + 1) = g n from e n (by omega), show a (n + 1 + 1) = g (n + 1) from e _ (by omega),
      show a (n + 1 + 2) = g (n + 2) from e (n + 2) (by omega)]
    constructor
    · rintro ⟨p, u, c, d⟩
      exact ⟨⟨p, fun i hi => e i hi ▸ u (i + 1) (by omega), c, d⟩, u 0 (by omega)⟩
    · rintro ⟨⟨p, u, c, d⟩, u0⟩
      refine ⟨p, fun i hi => ?_, c, d⟩
      cases i with
      | zero => exact u0
      | succ j => exact e j (by omega) ▸ u j (by omega)
  have e : ∀ i < K + 3, a (i + 1) = g i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.lt_or_ge i 3 with h | h
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact h1.trans g0.symm
        · exact h2.trans g1.symm
        · exact h3.trans g2.symm
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
        have c := fun m => hc n m fun j hj => ih j hj (by omega)
        have A := H (n + 1) (by omega)
        have B := hlt n (by omega)
        exact le_antisymm (A.2 ((c _).mpr ⟨B.1, (petit _ hi).ne'⟩)) (B.2 ((c _).mp A.1).1)
  exact hN (hg K ⟨_, ((hc K _ e).mp (H (K + 1) (by omega)).1).1⟩)

/-- **Boundedness.** If every start gives a finite sequence, then for fixed second and third values
`y, z` the lengths are bounded, whatever the first value. -/
theorem length_bounded_of_all_finite (allFinite : ∀ a : ℕ → ℕ, Start a → ∃ n, ¬ Step a n) (y z : ℕ) :
    ∃ L, ∀ a : ℕ → ℕ, Start a → a 1 = y → a 2 = z → ¬ ∀ n < L, Step a n := by
  classical
  choose N1 M h1 using length_bounded_of_large allFinite y z
  choose N2 h2 using fun x => length_bounded_of_start allFinite x y z
  let W := (y * z) ^ 4
  let S := ∑ w ∈ Finset.range (W + 1), M w
  let L1 := ∑ w ∈ Finset.range (W + 1), N1 w
  let L2 := ∑ x ∈ Finset.range (S + 1), N2 x
  refine ⟨1 + L1 + L2, fun a da a1 a2 H => ?_⟩
  have hw : a 3 ≤ W := by
    have := fourth_term_le (H 0 (by omega)) da.2.1 da.2.2.1
    rwa [a1, a2] at this
  have hw' : a 3 ∈ Finset.range (W + 1) := Finset.mem_range.mpr (by omega)
  rcases Nat.lt_or_ge S (a 0) with hx | hx
  · have hM : M (a 3) ≤ S := Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) hw'
    have hN : N1 (a 3) ≤ L1 := Finset.single_le_sum (f := N1) (fun _ _ => Nat.zero_le _) hw'
    exact h1 (a 3) a da (by omega) a1 a2 rfl fun n hn => H n (by omega)
  · have hN : N2 (a 0) ≤ L2 := Finset.single_le_sum (f := N2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
    exact h2 (a 0) a da rfl a1 a2 fun n hn => H n (by omega)

end A379263
