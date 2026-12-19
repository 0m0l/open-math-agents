import OMAReductions.R_oeis_a131614_R1_H1_R1
import Mathlib
/-! `3^500 ≡ 1 (mod 10^4)`, so the last four digits of `3^k` depend only on `k mod 500`; for each
listed residue the thousands digit is `8` (one kernel computation). -/
lemma OMA.A131614.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.A131614.period (P M q r : ℕ) (h : 3 ^ P % M = 1) : 3 ^ (P * q + r) % M = 3 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]

theorem OMA.solution : OMA.R_oeis_a131614_R1_H1_R1.H2 := by
  intro k _ _ hr
  have ht : 3 ^ k % 10000 = 3 ^ (k % 500) % 10000 := by
    conv_lhs => rw [← Nat.div_add_mod k 500]
    exact OMA.A131614.period 500 10000 _ _ (by decide +kernel)
  have hd := (by decide +kernel : ∀ r ∈ ([15, 26, 45, 82, 97, 102, 106, 108, 116, 150, 154, 191, 196, 203, 214, 220, 228, 241, 251, 253, 255, 299, 301, 305, 317, 330, 339, 352, 363, 372, 400, 413, 434, 457, 488, 495] : List ℕ),
    3 ^ r % 10000 / 1000 % 10 = 8) _ hr
  generalize 3 ^ k = x at ht
  generalize 3 ^ (k % 500) = y at ht hd
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, show x / 1000 % 10 = 8 by omega] at this
