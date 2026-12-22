import OMAStatements.S_oeis_a030210

namespace OMA.R_oeis_a030210_R1

open OMA.S_oeis_a030210
open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ p ∣ 5 →
    ∃ t : ℝ, ∀ n : ℕ, 0 < n →
      (etaCoeff (p * n) : ℝ) + (if p ∣ n then (p : ℝ) ^ 3 * etaCoeff (n / p) else 0) =
        t * etaCoeff n

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ p ∣ 5 → ∀ t : ℝ,
    (∀ n : ℕ, 0 < n →
      (etaCoeff (p * n) : ℝ) + (if p ∣ n then (p : ℝ) ^ 3 * etaCoeff (n / p) else 0) =
        t * etaCoeff n) →
    |t| ≤ 2 * Real.sqrt ((p : ℝ) ^ 3)

lemma four_factors (k : ℕ) (f : Polynomial ℤ) :
    (1 - X ^ k) ^ 4 * f =
      (1 - X ^ k) * ((1 - X ^ k) * ((1 - X ^ k) * ((1 - X ^ k) * f))) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

lemma coeff_step (k n : ℕ) (f : Polynomial ℤ) :
    ((1 - X ^ k) * f).coeff n =
      f.coeff n - (if k ≤ n then f.coeff (n - k) else 0) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']

lemma eta_one : etaCoeff 1 = 1 := by
  unfold etaCoeff
  rw [mul_comm, show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide]
  simp only [Finset.prod_singleton, mul_assoc, four_factors]
  simp only [coeff_step, coeff_X, Nat.reduceMul, Nat.reduceSub, ↓reduceIte]
  norm_num

set_option maxHeartbeats 1000000 in
lemma eta_five : etaCoeff 5 = -5 := by
  unfold etaCoeff
  rw [mul_comm, show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, mul_assoc, four_factors]
  simp only [coeff_step, coeff_X, Nat.reduceMul, Nat.reduceSub, ↓reduceIte]
  norm_num

lemma no_square {p : ℕ} (hp : Nat.Prime p) (a : ℕ) : a ^ 2 ≠ 4 * p ^ 3 := by
  intro h
  have hd : 2 ∣ a ^ 2 := by
    rw [h]
    exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _
  obtain ⟨b, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow hd
  rw [mul_pow] at h
  have hb : b ^ 2 = p ^ 3 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h
  have hd' : p ∣ b ^ 2 := by
    rw [hb, pow_succ]
    exact dvd_mul_left _ _
  obtain ⟨c, rfl⟩ := hp.dvd_of_dvd_pow hd'
  rw [mul_pow, pow_succ p 2] at hb
  have hc : c ^ 2 = p := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hb
  have hcp : c ∣ p := by
    rw [← hc, sq]
    exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hcp with h1 | he
  · rw [h1, one_pow] at hc
    exact hp.ne_one hc.symm
  · rw [he, sq] at hc
    have hpp : p * p = p * 1 := by simpa using hc
    exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos hpp)

lemma weak_bound (h1 : H1) (h2 : H2) {p : ℕ} (hp : Nat.Prime p) (hg : ¬ p ∣ 5) :
    (etaCoeff p) ^ 2 ≤ 4 * (p : ℤ) ^ 3 := by
  obtain ⟨t, ht⟩ := h1 p hp hg
  have hnd : ¬ p ∣ 1 := by simpa using hp.ne_one
  have hval : (etaCoeff p : ℝ) = t := by
    simpa [hnd, eta_one] using ht 1 (by decide)
  have hbound := h2 p hp hg t ht
  rw [← hval] at hbound
  have hs := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hs
  norm_num at hs
  exact_mod_cast hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030210.main := by
  intro h1 h2 p hp
  by_cases he : p = 5
  · subst p
    norm_num [eta_five]
  have hg : ¬ p ∣ 5 := by
    intro hd
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).elim hp.ne_one he
  apply lt_of_le_of_ne (weak_bound h1 h2 hp hg)
  intro h
  apply no_square hp (etaCoeff p).natAbs
  simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h

end OMA.R_oeis_a030210_R1
