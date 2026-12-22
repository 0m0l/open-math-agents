import OMAStatements.S_mo_127106
import Mathlib

open OMA.S_mo_127106 in
def OMA.abMap127106 : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then (1:ℤ) else 0))

open OMA.S_mo_127106 in
theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  have hw : w ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) :=
    Subgroup.subset_normalClosure rfl
  have key : c = w * (y * w⁻¹ * y⁻¹) := by
    simp only [c, w]; group
  have hc : OMA.abMap127106 c = 1 := by simp [OMA.abMap127106, c, x, y]
  have hw1 : OMA.abMap127106 w ≠ 1 := by
    intro h
    have h2 : OMA.abMap127106 w = Multiplicative.ofAdd (1:ℤ) := by
      rw [w, map_mul, map_pow]
      have e1 : OMA.abMap127106 x = Multiplicative.ofAdd (1:ℤ) := by simp [OMA.abMap127106, x]
      have e2 : OMA.abMap127106 y = 1 := by simp [OMA.abMap127106, y]
      rw [e1, e2, one_pow, mul_one]
    rw [h2] at h
    exact absurd (congrArg Multiplicative.toAdd h) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hconj := (Subgroup.normalClosure_normal (s := ({w} : Set (FreeGroup (Fin 2))))).conj_mem _
      (Subgroup.inv_mem _ hw) y
    have hm := Subgroup.mul_mem _ hw hconj
    have e : c = w * (y * w⁻¹ * y⁻¹) := key
    generalize hW : w = W at hm e ⊢
    rw [e]; exact hm
  · decide
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    apply hw1; rw [← hg]; simp [hc]
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    apply hw1
    have : OMA.abMap127106 w⁻¹ = 1 := by rw [← hg]; simp [hc]
    simpa using this
