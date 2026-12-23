import OMAStatements.S_mo_390751
import Mathlib

open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_390751.main := by
  intro n s inst
  refine ⟨MulAut.conj (reflection s), ?_, ?_⟩
  · intro g
    apply AffineIsometryEquiv.ext
    intro x
    change reflection s (reflection s (g ((reflection s).symm ((reflection s).symm x)))) = g x
    simp [reflection_symm]
  · intro g
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    constructor
    · intro h
      have hc (y) : reflection s (g y) = g (reflection s y) := DFunLike.congr_fun h y
      ext x
      simp only [AffineSubspace.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        apply (reflection_eq_self_iff _).mp
        simpa [(reflection_eq_self_iff y).mpr hy] using hc y
      · intro hx
        refine ⟨g.symm x, ?_, by simp⟩
        apply (reflection_eq_self_iff _).mp
        apply g.injective
        simpa [(reflection_eq_self_iff x).mpr hx] using (hc (g.symm x)).symm
    · intro h
      apply AffineIsometryEquiv.ext
      intro x
      have hm := reflection_map s g.toAffineIsometry x
      change reflection (s.map g.toAffineEquiv.toAffineMap) (g x) = g (reflection s x) at hm
      simp_all
