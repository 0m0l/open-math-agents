import OMAStatements.S_mo_363469
import Mathlib
-- Credit: @pankajarm
-- Witness a = 1, b = 2: the section-ring test holds for all positive a, b,
-- while the Euler-class map from degree 0 to degree 1 is not surjective.

namespace OMA.S_mo_363469

theorem cone_conn (a b : ℕ) : IsConnected (cone a b) := by
  unfold cone
  apply isConnected_range
  fun_prop

theorem cm_all (a b : ℕ) (ha : 0 < a) (_hb : 0 < b) : sectionRingCM a b := by
  intro t p q hpq hlt
  unfold lineDim
  by_cases h1 : p = 0 ∧ 0 ≤ t
  · obtain ⟨rfl, ht⟩ := h1
    have hq : q ≠ 0 := by omega
    have hqb : ¬ (q = b ∧ t < -(b : ℤ)) := by
      rintro ⟨_, h⟩; omega
    simp [hq, hqb]
  · by_cases h2 : p = a ∧ t < -(a : ℤ)
    · obtain ⟨rfl, ht⟩ := h2
      have hq1 : ¬ (q = 0 ∧ 0 ≤ t) := by rintro ⟨_, h⟩; omega
      have hq2 : q ≠ b := by omega
      simp [hq1, hq2]
    · simp [h1, h2]

theorem not_perv : ¬ shiftedConstantPerverse 1 2 := by
  rintro ⟨h1, _⟩
  have hv : homogeneous 1 2 (0+1) (fun i j => if i = 1 ∧ j = 0 then (1:ℂ) else 0) := by
    intro i j hij
    by_cases h : i = 1 ∧ j = 0
    · omega
    · simp [h] at hij
  obtain ⟨u, _, hu⟩ := h1 0 (by norm_num) _ hv
  have e1 := congrFun (congrFun hu 1) 0
  have e2 := congrFun (congrFun hu 0) 1
  simp [eulerCup] at e1 e2
  rw [e1] at e2
  exact one_ne_zero e2

end OMA.S_mo_363469

theorem OMA.solution : type_of% @OMA.S_mo_363469.main :=
  ⟨1, 2, by norm_num, by norm_num, OMA.S_mo_363469.cone_conn 1 2,
    OMA.S_mo_363469.cm_all 1 2 (by norm_num) (by norm_num), OMA.S_mo_363469.not_perv⟩
