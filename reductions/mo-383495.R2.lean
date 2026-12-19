import OMAStatements.S_mo_383495

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_383495_R2

open Polynomial

private lemma bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma degree_trinomial {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n - X - 1 : (ZMod 2)[X]).natDegree = n := by
  have hX : (X : (ZMod 2)[X]).natDegree < ((X : (ZMod 2)[X]) ^ n).natDegree := by
    simp only [natDegree_X, natDegree_X_pow]
    omega
  have hd := natDegree_sub_eq_left_of_natDegree_lt hX
  have h1 : (1 : (ZMod 2)[X]).natDegree < (X ^ n - X : (ZMod 2)[X]).natDegree := by
    rw [hd, natDegree_X_pow, natDegree_one]
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt h1, hd, natDegree_X_pow]

private lemma no_root {n : ℕ} (hn : 2 ≤ n) (a : ZMod 2) :
    ¬ (X ^ n - X - 1 : (ZMod 2)[X]).IsRoot a := by
  have hn0 : n ≠ 0 := by omega
  rcases bit_cases a with rfl | rfl <;> simp [Polynomial.IsRoot, hn0]

private lemma quartic_irreducible : Irreducible (X ^ 4 - X - 1 : (ZMod 2)[X]) := by
  have hd := degree_trinomial (n := 4) (by decide)
  have hp0 : (X ^ 4 - X - 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have hpu : ¬ IsUnit (X ^ 4 - X - 1 : (ZMod 2)[X]) := by
    intro hu
    have hz := natDegree_eq_zero_of_isUnit hu
    omega
  apply (irreducible_iff_lt_natDegree_lt hp0 hpu).2
  intro q hq hsmall hdiv
  rw [hd, Finset.mem_Ioc] at hsmall
  have hroots (a : ZMod 2) : ¬ q.IsRoot a := fun hr => no_root (n := 4) (by decide) a (hr.dvd hdiv)
  have hc : q.coeff 0 = 1 := by
    rcases bit_cases (q.coeff 0) with h | h
    · exact (hroots 0 (zero_isRoot_iff_coeff_zero_eq_zero.mpr h)).elim
    · exact h
  have hdeg : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hdeg with hdeg | hdeg
  · have hform : q = X + 1 := by
      simpa [hdeg, hc, Finset.sum_range_succ] using hq.as_sum
    apply hroots 1
    rw [hform]
    change (X + 1 : (ZMod 2)[X]).eval 1 = 0
    simp only [eval_add, eval_X, eval_one]
    decide
  · have hform : q = X ^ 2 + (1 + C (q.coeff 1) * X) := by
      simpa [hdeg, hc, Finset.sum_range_succ] using hq.as_sum
    have hb : q.coeff 1 = 1 := by
      rcases bit_cases (q.coeff 1) with h | h
      · exfalso
        apply hroots 1
        rw [hform, h]
        change (X ^ 2 + (1 + C (0 : ZMod 2) * X) : (ZMod 2)[X]).eval 1 = 0
        simp only [eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_C]
        decide
      · exact h
    have hmul : q * (X ^ 2 - X) = (X ^ 4 - X : (ZMod 2)[X]) := by
      calc
        q * (X ^ 2 - X) = (X ^ 2 + (1 + C (1 : ZMod 2) * X)) * (X ^ 2 - X) := by
          nth_rw 1 [hform]
          rw [hb]
        _ = _ := by simp only [map_one]; ring
    have hone : q ∣ (1 : (ZMod 2)[X]) := by
      have hdiff := dvd_sub (show q ∣ (X ^ 4 - X : (ZMod 2)[X]) from ⟨_, hmul.symm⟩) hdiv
      convert hdiff using 1 <;> ring
    have hlt : (1 : (ZMod 2)[X]).natDegree < q.natDegree := by simp [hdeg]
    exact one_ne_zero (eq_zero_of_dvd_of_natDegree_lt hone hlt)

/-- In degrees two through four the prime can be fixed to two. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 4 → Irreducible (X ^ n - X - 1 : (ZMod 2)[X])

/-- The remaining degrees, with the original strict prime bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

/-- The low-degree hypothesis holds: no linear factors, and in degree four
    the sole root-free monic quadratic leaves a nonzero remainder. -/
theorem low_degree : H1 := by
  intro n hn h4
  by_cases h : n ≤ 3
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [degree_trinomial hn, Finset.mem_Icc]
      omega
    · exact no_root hn
  · have he : n = 4 := by omega
    subst n
    exact quartic_irreducible

/-- Use the explicit witness two in low degrees and the remainder above degree four. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_383495.main := by
  intro hlow hhigh n hn
  by_cases h4 : n ≤ 4
  · refine ⟨2, Nat.prime_two, ?_, hlow n (by omega) h4⟩
    interval_cases n <;> decide
  · exact hhigh n (by omega)

end OMA.R_mo_383495_R2
