import OMAStatements.S_mo_49335
import Mathlib.Topology.Algebra.LinearMapCompletion

open UniformSpace

namespace OMA.S_mo_49335.Proof

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def liftMap (e : V ≃ₗᵢ[ℝ] V) : Completion V →L[ℝ] Completion V :=
  e.toLinearIsometry.toContinuousLinearMap.completion

private lemma liftMap_coe (e : V ≃ₗᵢ[ℝ] V) (v : V) :
    liftMap e (v : Completion V) = (e v : Completion V) :=
  ContinuousLinearMap.completion_apply_coe e.toLinearIsometry.toContinuousLinearMap v

private lemma liftMap_left_inv (e : V ≃ₗᵢ[ℝ] V) :
    Function.LeftInverse (liftMap e.symm) (liftMap e) := by
  intro x
  refine Completion.ext' ((liftMap e.symm).continuous.comp (liftMap e).continuous)
    continuous_id (fun v => ?_) x
  simp [liftMap_coe]

private noncomputable def completionEquiv (e : V ≃ₗᵢ[ℝ] V) :
    Completion V ≃ₗᵢ[ℝ] Completion V where
  toFun := liftMap e
  invFun := liftMap e.symm
  map_add' := (liftMap e).map_add
  map_smul' := (liftMap e).map_smul
  left_inv := liftMap_left_inv e
  right_inv := liftMap_left_inv e.symm
  norm_map' x := by
    refine Completion.ext' (liftMap e).continuous.norm continuous_norm (fun v => ?_) x
    simp [liftMap_coe]

private lemma completionEquiv_coe (e : V ≃ₗᵢ[ℝ] V) (v : V) :
    completionEquiv e (v : Completion V) = (e v : Completion V) :=
  liftMap_coe e v

private lemma equiv_ext {f g : Completion V ≃ₗᵢ[ℝ] Completion V}
    (h : ∀ v : V, f (v : Completion V) = g (v : Completion V)) : f = g := by
  ext x
  exact Completion.ext' f.continuous g.continuous h x

end OMA.S_mo_49335.Proof

open OMA.S_mo_49335.Proof

theorem OMA.solution : type_of% @OMA.S_mo_49335.main := by
  intro G V _ _ _ ρ
  let ρHat : G →* (Completion V ≃ₗᵢ[ℝ] Completion V) :=
    { toFun := fun g => completionEquiv (ρ g)
      map_one' := by
        apply equiv_ext
        intro v
        simp [completionEquiv_coe]
      map_mul' := by
        intro g h
        apply equiv_ext
        intro v
        simp [completionEquiv_coe] }
  have hρ : ∀ (g : G) (v : V), ρHat g (v : Completion V) = (ρ g v : Completion V) :=
    fun g v => completionEquiv_coe (ρ g) v
  refine ⟨ρHat, hρ, ?_⟩
  intro τ hτ
  apply MonoidHom.ext
  intro g
  exact equiv_ext fun v => (hτ g v).trans (hρ g v).symm
