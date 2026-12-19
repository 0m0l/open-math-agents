import OMAReductions.R_Erdos101_erdos_101_R29
import Mathlib

open MvPolynomial Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R29.H1 := by
  intro d A h
  obtain ⟨⟨P, hP⟩, hc, h0⟩ := (Submodule.ne_bot_iff _).1 <| (LinearMap.pi fun a : A =>
      (aeval (a.1 ·)).toLinearMap ∘ₗ (restrictTotalDegree (Fin 2) ℝ d).subtype).ker_ne_bot_of_finrank_lt <| by
    rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _),
      Nat.subtype_card ((range (d + 1)).biUnion ((univ : Finset (Fin 2)).finsuppAntidiag ·)) ?_,
      card_biUnion]
    · simp [card_finsuppAntidiag_nat_eq_multichoose, sum_add_distrib]
      nlinarith [sum_range_id_mul_two (d + 1), Nat.add_sub_cancel d 1]
    · intro x _ y _ h
      simp_all [disjoint_left]
    simp [Finsupp.sum_fintype]
  exact ⟨P, by simpa using h0, (mem_restrictTotalDegree _ _ _).1 hP, fun a ha => congr_fun hc ⟨a, ha⟩⟩
