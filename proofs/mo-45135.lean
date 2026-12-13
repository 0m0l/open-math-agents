import OMAStatements.S_mo_45135
import Mathlib

/-! The hypothesis makes `x ↦ p.eval x` injective. For a real polynomial `P` of positive degree,
`P.leadingCoeff * P.eval x` and `P.leadingCoeff * (-1) ^ P.natDegree * P.eval (-x)` are both
arbitrarily large for suitable `x ≥ 1`. If the degree of `p` is odd, `p - X` (same degree and leading
coefficient) takes both signs, so it has a root: a fixed point. If it is even, `lc * p` exceeds
`lc * p 0 + 1` on both sides of `0`, so the intermediate value theorem gives two points with the same
value, against injectivity. -/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  have T : ∀ P : ℝ[X], 0 < P.natDegree → ∀ B : ℝ, ∃ x : ℝ, 1 ≤ x ∧
      B ≤ P.leadingCoeff * P.eval x := by
    intro P hP B
    have hP0 : P ≠ 0 := fun h => by
      rw [h, natDegree_zero] at hP
      exact lt_irrefl 0 hP
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
    have hd : 0 < (C P.leadingCoeff * P).degree := by
      rw [degree_C_mul hlc]
      exact natDegree_pos_iff_degree_pos.1 hP
    have hl : 0 ≤ (C P.leadingCoeff * P).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]
      exact mul_self_nonneg _
    have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hd hl
    obtain ⟨x, hx1, hx2⟩ :=
      ((ht.eventually_ge_atTop B).and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨x, hx2, ?_⟩
    have e : eval x (C P.leadingCoeff * P) = P.leadingCoeff * P.eval x := by
      rw [eval_mul, eval_C]
    rw [e] at hx1
    exact hx1
  have T' : ∀ P : ℝ[X], 0 < P.natDegree → ∀ B : ℝ, ∃ x : ℝ, 1 ≤ x ∧
      B ≤ P.leadingCoeff * (-1) ^ P.natDegree * P.eval (-x) := by
    intro P hP B
    have hn : (P.comp (-X)).natDegree = P.natDegree := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    have hl : (P.comp (-X)).leadingCoeff = P.leadingCoeff * (-1) ^ P.natDegree := by
      rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact one_ne_zero),
        leadingCoeff_neg, leadingCoeff_X]
    obtain ⟨x, hx1, hx2⟩ := T (P.comp (-X)) (by rw [hn]; exact hP) B
    refine ⟨x, hx1, ?_⟩
    rw [hl, eval_comp, eval_neg, eval_X] at hx2
    exact hx2
  rintro ⟨F, p, hdeg, hF, hfix⟩
  have hinj : ∀ x y, p.eval x = p.eval y → x = y := by
    intro x y h
    rw [hF x, hF y] at h
    exact F.symm.injective (add_left_cancel (F.injective h))
  have hp1 : 0 < p.natDegree := by omega
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (fun h => by
    rw [h, natDegree_zero] at hp1
    exact lt_irrefl 0 hp1)
  rcases Nat.even_or_odd p.natDegree with hev | hodd
  · obtain ⟨a, ha1, ha2⟩ := T p hp1 (p.leadingCoeff * p.eval 0 + 1)
    obtain ⟨b, hb1, hb2⟩ := T' p hp1 (p.leadingCoeff * p.eval 0 + 1)
    rw [hev.neg_one_pow, mul_one] at hb2
    have hg : Continuous (fun x => p.leadingCoeff * p.eval x) :=
      continuous_const.mul p.continuous
    obtain ⟨c, hc, hc2⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ a by linarith) hg.continuousOn
      (show p.leadingCoeff * p.eval 0 + 1 ∈
        Set.Icc (p.leadingCoeff * p.eval 0) (p.leadingCoeff * p.eval a) from ⟨by linarith, ha2⟩)
    obtain ⟨d, hd, hd2⟩ := intermediate_value_Icc' (show -b ≤ (0 : ℝ) by linarith)
      hg.continuousOn
      (show p.leadingCoeff * p.eval 0 + 1 ∈
        Set.Icc (p.leadingCoeff * p.eval 0) (p.leadingCoeff * p.eval (-b)) from
          ⟨by linarith, hb2⟩)
    have e1 : p.leadingCoeff * p.eval c = p.leadingCoeff * p.eval d := hc2.trans hd2.symm
    have hcd : c = d := hinj c d (mul_left_cancel₀ hlc e1)
    have hd0 : c ≤ 0 := by
      rw [hcd]
      exact hd.2
    have hc0 : c = 0 := le_antisymm hd0 hc.1
    have e2 : p.leadingCoeff * p.eval c = p.leadingCoeff * p.eval 0 + 1 := hc2
    rw [hc0] at e2
    linarith
  · obtain ⟨q, hq⟩ : ∃ q : ℝ[X], q = p - X := ⟨_, rfl⟩
    have hlt : (X : ℝ[X]).natDegree < p.natDegree := by
      rw [natDegree_X]
      omega
    have hqn : q.natDegree = p.natDegree := by
      rw [hq]
      exact natDegree_sub_eq_left_of_natDegree_lt hlt
    have hql : q.leadingCoeff = p.leadingCoeff := by
      rw [hq]
      exact leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)
    have hqe : ∀ x, q.eval x = p.eval x - x := by
      intro x
      rw [hq, eval_sub, eval_X]
    obtain ⟨a, -, ha2⟩ := T q (by rw [hqn]; exact hp1) 1
    obtain ⟨b, -, hb2⟩ := T' q (by rw [hqn]; exact hp1) 1
    rw [hqn, hodd.neg_one_pow, hql] at hb2
    rw [hql] at ha2
    have hg : Continuous (fun x => p.leadingCoeff * q.eval x) :=
      continuous_const.mul q.continuous
    have hneg : p.leadingCoeff * q.eval (-b) ≤ 0 := by linarith
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := a) (b := -b) hg.continuousOn
      (Set.mem_uIcc.2 (Or.inr ⟨hneg, by linarith⟩))
    have hc' : p.leadingCoeff * q.eval c = 0 := hc
    rcases mul_eq_zero.1 hc' with h | h
    · exact hlc h
    · rw [hqe c] at h
      exact hfix c (by linarith)
