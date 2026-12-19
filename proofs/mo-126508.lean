import OMAStatements.S_mo_126508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126508.main := by
  intro n hn R h1 h2 h3 h4
  have hB : ∀ v : Fin n → ℝ, Matrix.trace (OMA.S_mo_126508.Jac R v) =
      ∑ i, ∑ j, v i * v j * OMA.S_mo_126508.Ric R i j := by
    intro v
    simp only [Matrix.trace, Matrix.diag, OMA.S_mo_126508.Jac, OMA.S_mo_126508.Ric,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hsym : ∀ i j, OMA.S_mo_126508.Ric R i j = OMA.S_mo_126508.Ric R j i := by
    intro i j
    simp only [OMA.S_mo_126508.Ric]
    exact Finset.sum_congr rfl fun a _ => h3 a i a j
  have hzero : ∀ a b, R a a b b = 0 := fun a b => by have := h1 a a b b; linarith
  refine ⟨⟨fun h v => by rw [hB]; simp [h], fun h => ?_⟩, hB, fun i => rfl, ?_⟩
  · have hq : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * v j * OMA.S_mo_126508.Ric R i j = 0 :=
      fun v => (hB v).symm.trans (h v)
    have hd : ∀ i, OMA.S_mo_126508.Ric R i i = 0 := by
      intro i
      have := hq (Pi.single i 1)
      simpa [Pi.single_apply, ite_mul, Finset.sum_ite_eq'] using this
    intro i j
    by_cases hij : i = j
    · subst hij; exact hd i
    · have := hq (Pi.single i 1 + Pi.single j 1)
      simp only [Pi.add_apply, Pi.single_apply, add_mul, mul_add, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      rw [hd i, hd j, hsym j i] at this
      linarith
  · have hswap : ∀ a i, R a i a i = R i a i a := fun a i => by
      rw [h1 a i a i, h2 i a a i]; ring
    have hpt : ∀ i a, R a i a i = (if i < a then R i a i a else 0) +
        (if a < i then R a i a i else 0) := by
      intro i a
      rcases lt_trichotomy i a with h | h | h
      · simp [h, not_lt.mpr h.le, hswap a i]
      · subst h; simp [hzero]
      · simp [h, not_lt.mpr h.le]
    simp only [OMA.S_mo_126508.Ric, Finset.sum_filter]
    have hre : ∑ i : Fin n, ∑ a : Fin n, R a i a i = ∑ i : Fin n, ∑ a : Fin n,
        ((if i < a then R i a i a else 0) + (if a < i then R a i a i else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => hpt i a
    rw [hre]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i a => if a < i then R a i a i else 0)]
    ring
