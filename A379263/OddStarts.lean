/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import A379263.Basic

@[expose] public section

namespace A379263

/-- A candidate shares a prime factor with the last two terms that does not divide the term to avoid. -/
lemma exists_prime_factor {a : ℕ → ℕ} {n m : ℕ} (h : Candidate a n m) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p ∣ a (n + 1) * a (n + 2) ∧ ¬ p ∣ a n := by
  obtain ⟨_, _, h1, h2⟩ := h
  obtain ⟨p, hp, h3, h4⟩ := Nat.Prime.not_coprime_iff_dvd.mp h2
  exact ⟨p, hp, h3, h4, fun h5 => hp.one_lt.ne' (Nat.dvd_one.mp (h1 ▸ Nat.dvd_gcd h3 h5))⟩

/-- The sequence is blocked after `a (n + 2)`: no candidate exists, exactly when every prime factor of
`a (n + 1) * a (n + 2)` divides `a n`. -/
theorem blocked_iff (a : ℕ → ℕ) (n : ℕ) :
    (¬ ∃ m, Candidate a n m) ↔ ∀ p, p.Prime → p ∣ a (n + 1) * a (n + 2) → p ∣ a n := by
  constructor
  · intro h p hp h1
    by_contra h2
    -- a large enough power of `p` is unused
    let B := ∑ i ∈ Finset.range (n + 3), a i
    refine h ⟨p ^ (B + 1), pow_pos hp.pos _, fun i hi h3 => ?_, ?_, ?_⟩
    · have h4 : a i ≤ B := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hi)
      have h5 : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hp.one_lt
      omega
    · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr h2)
    · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_pow_self p (Nat.succ_ne_zero _), h1⟩
  · rintro h ⟨m, hm⟩
    obtain ⟨p, hp, _, h1, h2⟩ := exists_prime_factor hm
    exact h2 (h p hp h1)

/-- Neither 2 nor twice a prime. Every odd integer is neutral. -/
def Neutral (m : ℕ) : Prop := m ≠ 2 ∧ ∀ p, p.Prime → m ≠ 2 * p

lemma neutral_of_odd {m : ℕ} (h : Odd m) : Neutral m := by
  obtain ⟨k, hk⟩ := h
  exact ⟨by omega, fun p _ => by omega⟩

/-- If the last three terms are odd and all terms so far are neutral, the next term is `p` or `2p`. -/
lemma next_term {a : ℕ → ℕ} {n : ℕ} (h : Step a n) (hi : ∀ i < n + 3, Neutral (a i))
    (o0 : Odd (a n)) (o1 : Odd (a (n + 1))) (o2 : Odd (a (n + 2))) :
    ∃ p, p.Prime ∧ Odd p ∧ p ∣ a (n + 1) * a (n + 2) ∧ ¬ p ∣ a n ∧
      (a (n + 3) = p ∨ a (n + 3) = 2 * p) := by
  obtain ⟨p, hp, h1, h2, h3⟩ := exists_prime_factor h.1
  have hpo : Odd p := (o1.mul o2).of_dvd_nat h2
  have hc : Candidate a n (2 * p) := by
    refine ⟨by have := hp.pos; omega, fun i hi' => (hi i hi').2 p hp, ?_, ?_⟩
    · exact Nat.Coprime.mul_left (Nat.coprime_two_left.mpr o0)
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr h3)
    · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_mul_left p 2, h2⟩
  have hle : a (n + 3) ≤ 2 * p := h.2 hc
  have hpos : 0 < a (n + 3) := h.1.1
  obtain ⟨k, hk⟩ := h1
  have hk2 : k ≤ 2 := by
    by_contra h4
    have : p * 3 ≤ p * k := Nat.mul_le_mul_left p (by omega)
    have := hp.pos
    omega
  refine ⟨p, hp, hpo, h2, h3, ?_⟩
  interval_cases k <;> omega

/-- After a term `2p` at most two more terms follow. -/
lemma after_two_p {a : ℕ → ℕ} {n p : ℕ} (hi : ∀ i < n + 3, Neutral (a i))
    (o1 : Odd (a (n + 1))) (o2 : Odd (a (n + 2))) (hp : p.Prime) (hpo : Odd p)
    (hN : a (n + 3) = 2 * p) (h1 : Step a (n + 1)) (h2 : Step a (n + 2)) : ¬ Step a (n + 3) := by
  intro h3
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hpo with ⟨k, hk⟩
    omega
  have e1 : a (n + 4) = 2 := by
    have hc : Candidate a (n + 1) 2 := by
      refine ⟨by omega, fun i hi' h4 => ?_, Nat.coprime_two_left.mpr o1, ?_⟩
      · rcases Nat.lt_or_ge i (n + 3) with h5 | h5
        · exact (hi i h5).1 h4
        · have : i = n + 3 := by omega
          subst this
          omega
      · refine Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, dvd_rfl, ?_⟩
        exact Dvd.dvd.mul_left (show 2 ∣ a (n + 3) from hN ▸ dvd_mul_right 2 p) _
    have hle : a (n + 4) ≤ 2 := h1.2 hc
    obtain ⟨q, hq, h4, _, _⟩ := exists_prime_factor h1.1
    have h7 : q ≤ a (n + 4) := Nat.le_of_dvd h1.1.1 h4
    have := hq.two_le
    omega
  have e2 : a (n + 5) ≤ 4 := by
    refine h2.2 ⟨by omega, fun i hi' h4 => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge i (n + 3) with h5 | h5
      · exact (hi i h5).2 2 Nat.prime_two h4
      · have : i = n + 3 ∨ i = n + 4 := by omega
        rcases this with rfl | rfl
        · rw [hN] at h4
          have : p = 2 := by omega
          omega
        · omega
    · exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr o2)
    · refine Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, by norm_num, ?_⟩
      exact Dvd.dvd.mul_left (show 2 ∣ a (n + 4) from e1 ▸ dvd_rfl) _
  -- every prime factor of the term after 2 divides 2p
  have e3 : ∀ q, q.Prime → q ∣ a (n + 5) → q ∣ 2 * p := by
    intro q hq h4
    obtain ⟨r, hr, h5, h6, _⟩ := exists_prime_factor h2.1
    have h7 : r ∣ 2 * p * 2 := by
      have : r ∣ a (n + 3) * a (n + 4) := h6
      rwa [hN, e1] at this
    have h5' : r ∣ a (n + 5) := h5
    have h8 : 0 < a (n + 5) := h2.1.1
    have h9 : a (n + 5) ≠ 2 := fun h10 =>
      h2.1.2.1 (n + 4) (by omega) (by rw [e1]; exact h10.symm)
    have h11 := hr.two_le
    have h12 := Nat.le_of_dvd h8 h5'
    have h13 : a (n + 5) = 3 ∨ a (n + 5) = 4 := by omega
    rcases h13 with h13 | h13
    · rw [h13] at h4 h5'
      have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h4
      have hr3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h5'
      rw [hr3] at h7
      rw [hq3]
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h7 with h | h
      · exact h
      · exact absurd h (by norm_num)
    · rw [h13] at h4
      have : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h4)
      exact this.mul_right p
  obtain ⟨q, hq, _, h4, h5⟩ := exists_prime_factor h3.1
  rw [hN] at h5
  have h6 : q ∣ a (n + 4) * a (n + 5) := h4
  rcases (Nat.Prime.dvd_mul hq).mp h6 with h | h
  · rw [e1] at h
    exact h5 (h.mul_right p)
  · exact h5 (e3 q hq h)

/-- Three consecutive odd terms, all terms so far being neutral: at most five more terms follow. -/
theorem three_odd_terms (a : ℕ → ℕ) (k : ℕ) (hk : ∀ i < k + 3, Neutral (a i))
    (h0 : Odd (a k)) (h1 : Odd (a (k + 1))) (h2 : Odd (a (k + 2))) :
    ¬ ∀ n < 6, Step a (k + n) := by
  intro H
  have H0 : Step a k := H 0 (by omega)
  have H1 : Step a (k + 1) := H 1 (by omega)
  have H2 : Step a (k + 2) := H 2 (by omega)
  have H3 : Step a (k + 3) := H 3 (by omega)
  have H4 : Step a (k + 4) := H 4 (by omega)
  have H5 : Step a (k + 5) := H 5 (by omega)
  obtain ⟨p, hp, hpo, _, _, h3 | h3⟩ := next_term H0 hk h0 h1 h2
  swap
  · exact after_two_p hk h1 h2 hp hpo h3 H1 H2 H3
  have o3 : Odd (a (k + 3)) := h3 ▸ hpo
  have hk1 : ∀ i < k + 1 + 3, Neutral (a i) := fun i hi => by
    rcases Nat.lt_or_ge i (k + 3) with h | h
    · exact hk i h
    · obtain rfl : i = k + 3 := by omega
      exact neutral_of_odd o3
  obtain ⟨q, hq, hqo, hq1, _, h4 | h4⟩ := next_term H1 hk1 h1 h2 o3
  swap
  · exact after_two_p hk1 h2 o3 hq hqo h4 H2 H3 H4
  have h4 : a (k + 4) = q := h4
  have o4 : Odd (a (k + 4)) := h4 ▸ hqo
  have hpq : p ≠ q := by
    intro h
    exact H1.1.2.1 (k + 3) (by omega) (by show a (k + 3) = a (k + 4); rw [h3, h4, h])
  have hq2 : q ∣ a (k + 2) := by
    have h5 : q ∣ a (k + 2) * a (k + 3) := hq1
    rcases (Nat.Prime.dvd_mul hq).mp h5 with h | h
    · exact h
    · rw [h3] at h
      exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm hpq
  have hk2 : ∀ i < k + 2 + 3, Neutral (a i) := fun i hi => by
    rcases Nat.lt_or_ge i (k + 1 + 3) with h | h
    · exact hk1 i h
    · obtain rfl : i = k + 4 := by omega
      exact neutral_of_odd o4
  obtain ⟨r, hr, hro, hr1, hr2, h5⟩ := next_term H2 hk2 h2 o3 o4
  have hrp : r = p := by
    have h6 : r ∣ a (k + 3) * a (k + 4) := hr1
    rw [h3, h4] at h6
    rcases (Nat.Prime.dvd_mul hr).mp h6 with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h
    · have h7 := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
      rw [h7] at hr2
      exact absurd hq2 hr2
  rcases h5 with h5 | h5
  · exact H2.1.2.1 (k + 3) (by omega)
      (by show a (k + 3) = a (k + 2 + 3); rw [h3, ← hrp]; exact h5.symm)
  · exact after_two_p hk2 o3 o4 hr hro h5 H3 H4 H5

/-- Three odd starting values give at most eight terms: there is no ninth term. -/
theorem odd_starts (a : ℕ → ℕ) (h0 : Odd (a 0)) (h1 : Odd (a 1)) (h2 : Odd (a 2)) :
    ¬ ∀ n < 6, Step a n := by
  intro H
  refine three_odd_terms a 0 (fun i hi => ?_) h0 h1 h2 (fun n hn => by simpa using H n hn)
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> exact neutral_of_odd (by assumption)

/-- First value even, neither 2 nor twice a prime, then two odd values: at most nine terms. -/
theorem even_odd_odd_start (a : ℕ → ℕ) (h0 : Even (a 0)) (hN : Neutral (a 0))
    (h1 : Odd (a 1)) (h2 : Odd (a 2)) : ¬ ∀ n < 7, Step a n := by
  intro H
  have h3 : Odd (a 3) := by
    have hc : Nat.Coprime (a 3) (a 0) := (H 0 (by omega)).1.2.2.1
    exact Nat.coprime_two_right.mp (hc.coprime_dvd_right h0.two_dvd)
  refine three_odd_terms a 1 (fun i hi => ?_) h1 h2 h3 (fun n hn => H (1 + n) (by omega))
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact hN
  all_goals exact neutral_of_odd (by assumption)

/-- The start 3, 15, 21 gives eight terms: 3, 15, 21, 5, 7, 10, 2, 4. -/
def start8 : ℕ → ℕ := fun n => [3, 15, 21, 5, 7, 10, 2, 4].getD n 0

instance (a : ℕ → ℕ) (n m : ℕ) : Decidable (Candidate a n m) := by
  unfold Candidate; infer_instance

/-- Eight terms are attained by three odd starting values. -/
theorem eight_attained : Odd (start8 0) ∧ Odd (start8 1) ∧ Odd (start8 2) ∧ ∀ n < 5, Step start8 n := by
  have h1 : ∀ n < 5, Candidate start8 n (start8 (n + 3)) := by decide
  have h2 : ∀ n < 5, ∀ m < start8 (n + 3), ¬ Candidate start8 n m := by decide
  exact ⟨by decide, by decide, by decide, fun n hn =>
    ⟨h1 n hn, fun m hm => not_lt.mp fun h => h2 n hn m h hm⟩⟩

/-- The start 12, 7, 9 gives nine terms: 12, 7, 9, 35, 3, 5, 6, 2, 4. -/
def start9 : ℕ → ℕ := fun n => [12, 7, 9, 35, 3, 5, 6, 2, 4].getD n 0

/-- Nine terms are attained under the hypotheses of `even_odd_odd_start`. -/
theorem nine_attained : Even (start9 0) ∧ Neutral (start9 0) ∧ Odd (start9 1) ∧ Odd (start9 2) ∧ ∀ n < 6, Step start9 n := by
  have h1 : ∀ n < 6, Candidate start9 n (start9 (n + 3)) := by decide
  have h2 : ∀ n < 6, ∀ m < start9 (n + 3), ¬ Candidate start9 n m := by decide
  have h3 : Neutral (start9 0) := by
    refine ⟨by decide, fun p hp h => ?_⟩
    have h4 : p = 6 := by
      have : start9 0 = 12 := by decide
      omega
    subst h4
    exact absurd hp (by norm_num)
  exact ⟨by decide, h3, by decide, by decide, fun n hn =>
    ⟨h1 n hn, fun m hm => not_lt.mp fun h => h2 n hn m h hm⟩⟩

end A379263
