import OMAStatements.S_mo_477574
import Mathlib
open OMA.S_mo_477574 ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  let M1 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b : Fin 4 => a.val / 2 = b.val / 2)
  let M2 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b : Fin 4 => a.val % 2 = b.val % 2)
  have d1 : ∀ v, graphDegree M1 v = 1 := by
    intro v
    unfold graphDegree
    have : M1.neighborSet v = {(![1, 0, 3, 2] : Fin 4 → Fin 4) v} := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, M1, SimpleGraph.fromRel_adj]
      fin_cases v <;> fin_cases w <;> decide
    rw [this]
    exact Nat.card_unique
  have d2 : ∀ v, graphDegree M2 v = 1 := by
    intro v
    unfold graphDegree
    have : M2.neighborSet v = {(![2, 3, 0, 1] : Fin 4 → Fin 4) v} := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, M2, SimpleGraph.fromRel_adj]
      fin_cases v <;> fin_cases w <;> decide
    rw [this]
    exact Nat.card_unique
  let f : Bool → SimpleGraph (Fin 4) := fun b => if b then M1 else M2
  refine ⟨(PMF.uniformOfFintype Bool).map f, ⟨M1, M2, ?_, ?_, ?_⟩, fun v => ?_⟩
  · intro h
    have := congrArg (fun G : SimpleGraph (Fin 4) => G.Adj 0 1) h
    simp [M1, M2] at this
  · rw [PMF.mem_support_map_iff]
    exact ⟨true, by simp, rfl⟩
  · rw [PMF.mem_support_map_iff]
    exact ⟨false, by simp, rfl⟩
  · have hmap : ((PMF.uniformOfFintype Bool).map f).map (graphDegree · v) = PMF.pure 1 := by
      rw [PMF.map_comp]
      have : (fun G => graphDegree G v) ∘ f = Function.const Bool 1 := by
        funext b
        cases b
        · exact d2 v
        · exact d1 v
      rw [this, PMF.map_const]
    refine ⟨hmap, ?_⟩
    rw [hmap, PMF.pure_apply, if_pos rfl, poissonMeasure_singleton]
    simp only [NNReal.coe_one, one_pow, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
    have he : Real.exp (-1) < 1/2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [Real.exp_pos (-1)]
    have hlt : ENNReal.ofReal (Real.exp (-1)) < 1/2 := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le (by simp)]
      simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      linarith
    calc ENNReal.ofReal (Real.exp (-1)) + 1/2 < 1/2 + 1/2 :=
          ENNReal.add_lt_add_right (by simp) hlt
      _ = 1 := ENNReal.add_halves 1
