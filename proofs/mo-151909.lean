import OMAStatements.S_mo_151909
import Mathlib.Analysis.InnerProductSpace.Dual

theorem OMA.solution : type_of% @OMA.S_mo_151909.main := by
  intro E _ _ _ H _ Ψ
  let k : H := (InnerProductSpace.toDual ℂ H).symm Ψ
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · intro f
    simpa [k] using ((InnerProductSpace.toDual ℂ H).apply_symm_apply Ψ) ▸ rfl
  · intro f
    have hrep : Ψ ⟨H.starProjection f, H.starProjection_apply_mem f⟩ =
        @inner ℂ _ _ k ⟨H.starProjection f, H.starProjection_apply_mem f⟩ := by
      simpa [k] using ((InnerProductSpace.toDual ℂ H).apply_symm_apply Ψ) ▸ rfl
    rw [hrep]
    change @inner ℂ E _ (k : E) (H.starProjection f) = @inner ℂ E _ (k : E) f
    rw [← Submodule.inner_starProjection_left_eq_right H (k : E) f,
      Submodule.starProjection_eq_self_iff.mpr k.2]
  · intro k' ⟨hk', _⟩
    apply (InnerProductSpace.toDual ℂ H).injective
    ext f
    have h1 : (InnerProductSpace.toDual ℂ H) k' f = Ψ f := (hk' f).symm
    have h2 : (InnerProductSpace.toDual ℂ H) k f = Ψ f := by
      simp [k]
    exact h1.trans h2.symm
