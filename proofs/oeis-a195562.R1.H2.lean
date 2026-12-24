import OMAReductions.R_oeis_a195562_R1

-- Reused from the merged proof file proofs/oeis-a195562.lean of this repository (Apache 2.0), adapted to this step.
import Mathlib

namespace OMA.S_oeis_a195562

def Sstep (q : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (q * p.1 + p.2, p.1)

def S : ℕ → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1, 0), (1, 0), (1, 0))
  | n + 1 => (Sstep 1 (S n).2.1, Sstep 3 (S n).2.2, Sstep 1 (S n).1)

lemma fl (x : ℝ) (q : ℕ) (h1 : (q : ℝ) ≤ x) (h2 : x < q + 1) : ⌊x⌋₊ = q :=
  (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg q) h1)).2 ⟨h1, h2⟩

lemma conv_inst : ∀ n, conv ((1+√17)/4) n = (S n).1 ∧ conv ((3+√17)/2) n = (S n).2.1 ∧
    conv ((3+√17)/4) n = (S n).2.2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have hl : (3:ℝ) < √17 := by nlinarith [Real.sqrt_nonneg 17]
  have hh : √17 < 5 := by nlinarith [Real.sqrt_nonneg 17]
  have f0 : ⌊(1+√17)/4⌋₊ = 1 := fl _ _ (by push_cast; linarith) (by push_cast; linarith)
  have f1 : ⌊(3+√17)/2⌋₊ = 3 := fl _ _ (by push_cast; linarith) (by push_cast; linarith)
  have f2 : ⌊(3+√17)/4⌋₊ = 1 := fl _ _ (by push_cast; linarith) (by push_cast; linarith)
  have r0 : ((1+√17)/4 - (1:ℕ))⁻¹ = (3+√17)/2 := by
    apply inv_eq_of_mul_eq_one_right; push_cast; linear_combination (1/8) * h
  have r1 : ((3+√17)/2 - (3:ℕ))⁻¹ = (3+√17)/4 := by
    apply inv_eq_of_mul_eq_one_right; push_cast; linear_combination (1/8) * h
  have r2 : ((3+√17)/4 - (1:ℕ))⁻¹ = (1+√17)/4 := by
    apply inv_eq_of_mul_eq_one_right; push_cast; linear_combination (1/16) * h
  intro n
  induction n with
  | zero => simp [conv, S]
  | succ n ih =>
    rw [conv, conv, conv, f0, f1, f2, r0, r1, r2, ih.1, ih.2.1, ih.2.2]
    simp [S, Sstep]

def Inv (p : ℕ × ℕ) : Prop := Nat.Coprime p.1 p.2 ∧ p.2 ≤ p.1

lemma Inv_step (q : ℕ) (hq : 1 ≤ q) (p : ℕ × ℕ) (h : Inv p) : Inv (Sstep q p) :=
  ⟨by simpa [Sstep] using h.1.symm, by simp [Sstep]; nlinarith⟩

lemma S_inv : ∀ n, Inv (S n).1 ∧ Inv (S n).2.1 ∧ Inv (S n).2.2 := by
  intro n
  induction n with
  | zero => simp [S, Inv]
  | succ n ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    exact ⟨Inv_step _ le_rfl _ i1, Inv_step _ (by norm_num) _ i2, Inv_step _ le_rfl _ i0⟩

lemma red_eq {p : ℕ × ℕ} (h : Inv p) :
    reduced p = if (p.1 + p.2) % 2 = 1 then 2 * (p.1 * p.2) else p.1 * p.2 := by
  obtain ⟨cop, hle⟩ := h
  have hsq := Nat.pow_le_pow_left hle 2
  have p2 (x : ℕ) : x^2 % 2 = x % 2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  have := p2 p.1; have := p2 p.2
  unfold reduced
  rw [Nat.Coprime.gcd_mul_right_cancel 2 (((Nat.coprime_self_sub_right hsq).2 (cop.pow 2 2)).coprime_mul_left.mul_left ((Nat.coprime_sub_self_right hsq).2 (cop.symm.pow 2 2)).coprime_mul_left), Nat.gcd_rec]
  split_ifs with h
  · simp [show (p.1^2 - p.2^2) % 2 = 1 by omega]
  · simp [show (p.1^2 - p.2^2) % 2 = 0 by omega]

lemma rec_ok : recurrence := by
  intro n hn
  rw [a, a, a, a, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [pair, (conv_inst _).1, red_eq (S_inv _).1]
  simp only [S, Sstep]
  ring_nf
  split_ifs <;> omega

lemma a_vals : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 24 ∧ a 3 = 40 ∧ a 4 = 63 ∧ a 5 = 1600 ∧ a 6 = 2624 ∧
    a 7 = 4161 ∧ a 8 = 105560 ∧ a 9 = 173160 := by
  simp only [a, pair, (conv_inst _).1]
  decide +kernel

open PowerSeries in
lemma gf_ok : generatingFunction := by
  rw [generatingFunction, show ∀ A : ℤ⟦X⟧, (X^9-65*X^6-65*X^3+1) * A = A - C 65 * (X^3 * A) - C 65 * (X^6 * A) + X^9 * A by intro; simp; ring,
    show (X*(X^6+24*X^5+40*X^4-2*X^3+40*X^2+24*X+1) : ℤ⟦X⟧) = X + C 24 * X^2 + C 40 * X^3 - C 2 * X^4 + C 40 * X^5 + C 24 * X^6 + X^7 by simp; ring]
  ext n
  simp only [map_add, map_sub, coeff_mk, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_C_mul]
  by_cases hn : n ≤ 9
  · interval_cases n <;> simp [a_vals]
  · have := rec_ok (n - 9) (by omega)
    rw [show n - 9 + 9 = n by omega, show n - 9 + 6 = n - 3 by omega, show n - 9 + 3 = n - 6 by omega] at this
    split_ifs <;> omega

end OMA.S_oeis_a195562

theorem OMA.solution : OMA.R_oeis_a195562_R1.H2 := OMA.S_oeis_a195562.gf_ok
