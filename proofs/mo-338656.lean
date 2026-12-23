import OMAStatements.S_mo_338656
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.Action.Basic

open OMA.S_mo_338656

theorem OMA.solution : type_of% @OMA.S_mo_338656.main := by
  intro G R _ _ _
  have hinv : ∀ (g : G) (r : R),
      Ideal.Quotient.mk (coinvariantIdeal G R) (g • r) =
        Ideal.Quotient.mk (coinvariantIdeal G R) r := by
    intro g r
    symm
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨g, r, rfl⟩
  refine ⟨hinv, ?_⟩
  intro S _ φ
  constructor
  · intro hφ
    have hker : ∀ x ∈ coinvariantIdeal G R, φ x = 0 := by
      have hle : coinvariantIdeal G R ≤ RingHom.ker φ := by
        rw [coinvariantIdeal, Ideal.span_le]
        rintro x ⟨g, r, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hφ g r, sub_self]
      intro x hx
      exact RingHom.mem_ker.mp (hle hx)
    refine ⟨Ideal.Quotient.lift (coinvariantIdeal G R) φ hker, ?_, ?_⟩
    · ext r
      rfl
    · intro ψ hψ
      ext r
      have h1 := RingHom.congr_fun hψ r
      simpa using h1
  · rintro ⟨ψ, hψ, _⟩ g r
    rw [← hψ, RingHom.comp_apply, RingHom.comp_apply, hinv g r]
