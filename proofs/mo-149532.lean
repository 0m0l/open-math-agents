import OMAStatements.S_mo_149532
import Mathlib.SetTheory.Cardinal.Order

theorem OMA.solution : type_of% @OMA.S_mo_149532.main := by
  classical
  intro Ω _
  let wf : WellFounded (@WellOrderingRel Ω) := WellOrderingRel.isWellOrder.wf
  let P : Set Ω → Set Ω → ℝ := fun X A =>
    if h : A.Nonempty then (if wf.min A h ∈ X then 1 else 0) else 0
  refine ⟨P, ?_, ?_⟩
  · intro A hA
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X
      simp only [P, dif_pos hA]
      split_ifs <;> simp
    · simp [P, dif_pos hA]
    · simp [P, dif_pos hA, wf.min_mem A hA]
    · simp [P, dif_pos hA]
    · intro X Y hdisj
      simp only [P, dif_pos hA, Set.mem_union]
      by_cases hx : wf.min A hA ∈ X
      · have hy : wf.min A hA ∉ Y := fun hy => Set.disjoint_left.mp hdisj hx hy
        simp [hx, hy]
      · by_cases hy : wf.min A hA ∈ Y <;> simp [hx, hy]
  · intro A B C hAB hBC hB hC
    simp only [P, dif_pos hB, dif_pos hC]
    by_cases hCB : wf.min C hC ∈ B
    · have hmin : wf.min B hB = wf.min C hC := by
        rcases trichotomous_of (@WellOrderingRel Ω) (wf.min B hB) (wf.min C hC) with hlt | heq | hgt
        · exact False.elim (wf.not_lt_min C (hBC (wf.min_mem B hB)) hlt)
        · exact heq
        · exact False.elim (wf.not_lt_min B hCB hgt)
      simp [hCB, hmin]
    · have hCA : wf.min C hC ∉ A := fun h => hCB (hAB h)
      simp [hCB, hCA]
