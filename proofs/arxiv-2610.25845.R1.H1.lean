import OMAReductions.R_arxiv_2610_25845_R1
namespace Arxiv261025845Hone
theorem result (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (J : Ideal A) (hJ : J ≠ ⊥) (he : Nonempty (A ≃ₐ[R] A ⧸ J)) :
    (∃ f : A →ₐ[R] A, Function.Surjective f ∧ ¬ Function.Injective f) ∧
      IsEmpty (A ≃ₗ[A] A ⧸ J) := by
  classical
  let e := Classical.choice he
  let q : A →ₐ[R] A ⧸ J := (Ideal.Quotient.mkₐ R J)
  let f : A →ₐ[R] A := e.symm.toAlgHom.comp q
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hbad : ¬ Function.Injective q := by
    intro hi
    apply hJ
    apply le_antisymm _ bot_le
    intro x hx
    have hx0 : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have : x = 0 := hi (by simpa using hx0)
    simpa using this
  refine ⟨⟨f, e.symm.surjective.comp hq, ?_⟩, ?_⟩
  · intro hi
    apply hbad
    intro x y hxy
    apply hi
    exact congrArg e.symm hxy
  · constructor
    intro l
    apply hJ
    apply le_antisymm _ bot_le
    intro x hx
    have hxq : (Ideal.Quotient.mk J) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hsm : x • (l 1) = 0 := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, hxq, zero_mul]
    have : x = 0 := by
      apply l.injective
      simpa [← map_smul, smul_eq_mul] using hsm
    simpa using this
end Arxiv261025845Hone

-- Step arxiv-2610.25845.R1.H1
-- Credit: @charlesbreeze
theorem OMA.solution : OMA.R_arxiv_2610_25845_R1.H1 := by
  exact Arxiv261025845Hone.result
