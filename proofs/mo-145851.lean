import OMAStatements.S_mo_145851
import Mathlib
/-- Direct field computations by grind's ring solver: explicit inverse frames for t ≠ 0, Prod extensionality for Segre, and case analysis on the sign of i. -/
theorem OMA.solution : type_of% @OMA.S_mo_145851.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t z w hzw p
    simp only [OMA.S_mo_145851.M, OMA.S_mo_145851.infinityFrame, OMA.S_mo_145851.scale,
      OMA.S_mo_145851.finiteFrame, Prod.mk.injEq]
    constructor <;> grind
  · intro t ht z w
    refine ⟨fun q => (q.1 / t, q.2 - z * (q.1 / t)), fun q => (q.2 + w * (q.1 / t), -(q.1 / t)),
      fun p => ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [OMA.S_mo_145851.finiteFrame, Prod.ext_iff]; constructor <;> grind
    · simp only [OMA.S_mo_145851.finiteFrame, Prod.ext_iff]; constructor <;> grind
    · simp only [OMA.S_mo_145851.infinityFrame, Prod.ext_iff]; constructor <;> grind
    · simp only [OMA.S_mo_145851.infinityFrame, Prod.ext_iff]; constructor <;> grind
  · intro u v r
    simp only [OMA.S_mo_145851.segre, Prod.mk.injEq, true_and]
  · intro z p
    simp only [OMA.S_mo_145851.M]; grind
  · intro a b ha hb hab i hi
    rcases lt_or_gt_of_ne hi with h | h
    · have := ha i h; exact ⟨this, (hab i) ▸ this⟩
    · have := hb i h; exact ⟨(hab i).trans this, this⟩
