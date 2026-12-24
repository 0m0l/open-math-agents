import OMAStatements.S_mo_338656
import Mathlib.RingTheory.Ideal.Maps

open OMA.S_mo_338656

theorem OMA.solution : type_of% @OMA.S_mo_338656.main := by
  intro G R _ _ _
  have hinv : ∀ (g : G) (r : R),
      Ideal.Quotient.mk (coinvariantIdeal G R) (g • r) =
        Ideal.Quotient.mk (coinvariantIdeal G R) r := by
    intro g r
    symm
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span ⟨g, r, rfl⟩
  refine ⟨hinv, ?_⟩
  intro S _ φ
  constructor
  · intro h
    have hker : coinvariantIdeal G R ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      rintro x ⟨g, r, rfl⟩
      change φ (r - g • r) = 0
      rw [map_sub, h, sub_self]
    refine ⟨Ideal.Quotient.lift _ φ (fun _ hx => hker hx), rfl, ?_⟩
    intro ψ hψ
    apply Ideal.Quotient.ringHom_ext
    exact hψ
  · rintro ⟨ψ, hψ, _⟩ g r
    rw [← hψ, RingHom.comp_apply, RingHom.comp_apply, hinv]
