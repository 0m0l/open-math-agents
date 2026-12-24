import OMAStatements.S_mo_49335
import Mathlib.Analysis.Normed.Operator.Extend

open OMA.S_mo_49335 UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_49335.main := by
  intro G V _ _ _ ρ
  let incl : V →ₗ[ℝ] Completion V := Completion.toComplₗᵢ.toLinearMap
  have dense : DenseRange incl := Completion.denseRange_coe
  have norm_eq (g : G) (v : V) :
      ‖incl ((ρ g).toLinearEquiv v)‖ = ‖incl v‖ := by
    change ‖((ρ g v : V) : Completion V)‖ = ‖(v : Completion V)‖
    simpa only [Completion.norm_coe] using (ρ g).norm_map v
  let lift (g : G) : Completion V ≃ₗᵢ[ℝ] Completion V :=
    (ρ g).toLinearEquiv.extendOfIsometry incl incl dense dense (norm_eq g)
  have lift_coe (g : G) (v : V) :
      lift g (v : Completion V) = ((ρ g v : V) : Completion V) :=
    (ρ g).toLinearEquiv.extendOfIsometry_eq incl incl dense dense (norm_eq g) v
  have ext_coe {f h : Completion V ≃ₗᵢ[ℝ] Completion V}
      (eq : ∀ v : V, f (v : Completion V) = h (v : Completion V)) : f = h :=
    LinearIsometryEquiv.ext (Completion.ext' f.continuous h.continuous eq)
  let action : G →* (Completion V ≃ₗᵢ[ℝ] Completion V) :=
    { toFun := lift
      map_one' := by
        apply ext_coe
        intro v
        rw [lift_coe, map_one]
        rfl
      map_mul' := by
        intro g h
        apply ext_coe
        intro v
        change lift (g * h) (v : Completion V) = lift g (lift h (v : Completion V))
        rw [lift_coe, lift_coe, lift_coe, map_mul]
        rfl }
  refine ⟨action, lift_coe, ?_⟩
  intro other other_coe
  apply MonoidHom.ext
  intro g
  apply ext_coe
  intro v
  exact (other_coe g v).trans (lift_coe g v).symm
