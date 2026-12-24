import FormalConjectures.ErdosProblems.«367»

-- Credit: adapts the square-divisor bound and Pell recursion from Erdos367.erdos_367.variants.k_ge_three_lower (@philipsaint)

open Finset Erdos367

lemma b {m d : ℕ} (i : m ≠ 0) (h : d ^ 2 ∣ m) : d ^ 2 ≤ B 2 m := by
  have j := ne_zero_of_dvd_ne_zero i h
  have t := (Nat.factorization_le_iff_dvd j i).2 h
  refine (Nat.prod_factorization_pow_eq_self j).ge.trans ?_
  rw [B, prod_filter, Finsupp.prod_of_support_subset _ (Finsupp.support_mono t) _ (by simp)]
  refine prod_le_prod' fun p q => ?_
  have := t p
  split_ifs
  · exact Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors q) this
  · simp [show d.factorization p = 0 by simp at *; omega]

theorem OMA.solution : type_of% @Erdos367.erdos_367.parts.ii := by
  intro H
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.1 (H 3 (by decide))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hc
  let t := ⌈2 * c⌉₊ + a
  have ⟨d, u, v, hd, hv, g, e⟩ :
      ∃ d u v : ℕ, t < d ∧ t < v ∧ d ^ 2 ∣ v ∧ (u + 1) ^ 2 = 2 * v ^ 2 + 1 :=
    t.rec ⟨1, 2, 2, by simp, by simp, by simp, by simp⟩ fun _ ⟨d, u, v, hd, hv, g, e⟩ =>
      ⟨2 * d, 16 * (u + 1) ^ 2 * v ^ 2, 2 ^ 2 * v * ((u + 1) * (4 * v ^ 2 + 1)),
        by grind, by grind, mul_pow 2 d 2 ▸ (mul_dvd_mul_left _ g).mul_right _, by grind⟩
  let n := v * (6 * v + 4 * (u + 1))
  have E : (u + 1 + 2 * v) ^ 2 = n + 1 := by grind
  have F : (u + 1 + v) ^ 2 * 2 = n + 2 := by grind
  have k : t < n := by grind
  have P := Nat.mul_le_mul_right 2 (mul_le_mul' (mul_le_mul' (b k.pos.ne' (g.mul_right _))
    (b (by simp) E.dvd)) (b (by simp) (Dvd.intro _ F)))
  rw [E, mul_assoc, F] at P
  have Q := ha n (by omega)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)] at Q
  simp [prod_Ico_succ_top] at Q
  rify at P
  have htd : (t : ℝ) < d ^ 2 := by exact_mod_cast hd.trans_le (by nlinarith)
  have hct : 2 * c ≤ t := by dsimp [t]; push_cast; linarith [Nat.le_ceil (2 * c)]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 k.pos
  nlinarith
