import OMAStatements.S_mo_257383
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257383.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B F _ _ nrd E
    dsimp only
    let G : Subgroup B := E.comap nrd
    refine ⟨fun x hx ↦ by
        change nrd x ∈ E
        rw [MonoidHom.mem_ker.mp hx]; exact E.one_mem,
      by rintro _ ⟨g, rfl⟩; exact g.2, ?_⟩
    intro x y hxy
    have hx := QuotientGroup.mk'_surjective (nrd.comp G.subtype).ker x
    have hy := QuotientGroup.mk'_surjective (nrd.comp G.subtype).ker y
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    rw [← ha, ← hb] at hxy ⊢
    change (nrd.comp G.subtype) a = (nrd.comp G.subtype) b at hxy
    apply (QuotientGroup.eq).mpr
    change (nrd.comp G.subtype) (a⁻¹ * b) = 1
    rw [map_mul, map_inv, hxy, inv_mul_cancel]
  · intro M
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro q
    refine ⟨Quaternion.normSq_nonneg, Quaternion.normSq_eq_zero,
      fun r ↦ map_mul Quaternion.normSq q r⟩
