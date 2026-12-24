import OMAStatements.S_mo_61568
import Mathlib

open OMA.S_mo_61568

theorem OMA.solution : type_of% @OMA.S_mo_61568.main := by
  classical
  intro G V _ _ _ _ _ ρ hirr
  let instG := Fintype.ofFinite G
  have hs := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hirr
  have hnt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- A single functional avoiding every point in the finite orbit.
  have aux : ∃ φ : Module.Dual ℂ V, ∀ g : G, φ (ρ g v) ≠ 0 := by
    let E := fun g : G => Module.Dual.eval ℂ V (ρ g v)
    suffices ∃ φ ∈ (⊤ : Submodule ℂ (Module.Dual ℂ V)), ∀ g, E g φ ≠ 0 by
      obtain ⟨φ, _, h⟩ := this
      exact ⟨φ, h⟩
    apply Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ E
    intro g
    have hn : ρ g v ≠ 0 := by
      intro he
      apply hv
      simpa [← Module.End.mul_apply, ← map_mul] using congrArg (ρ g⁻¹) he
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
    exact ⟨ψ, Submodule.mem_top, hψ⟩
  obtain ⟨φ, hφ⟩ := aux
  let k := Fintype.card (G × Fin 3)
  have hk : 2 < k := by
    have := Fintype.card_pos (α := G)
    simp only [k, Fintype.card_prod, Fintype.card_fin]
    omega
  let e : Fin k ≃ G × Fin 3 := (Fintype.equivFin _).symm
  let w : TensorPower ℂ k V := PiTensorProduct.tprod ℂ (fun i : Fin k => ρ (e i).1 v)
  let L : TensorPower ℂ k V →ₗ[ℂ] ℂ := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap fun _ => φ)
  let A := tensorPowerAction ρ k
  have mul (g h : G) (x : TensorPower ℂ k V) : A g (A h x) = A (g * h) x := by
    unfold A tensorPowerAction
    rw [map_mul]
    exact DFunLike.congr_fun (PiTensorProduct.map_comp
      (fun _ : Fin k => ρ g) (fun _ => ρ h)).symm x
  -- Left translation permutes the factors of the scalar product.
  let P := ∏ i : Fin k, φ (ρ (e i).1 v)
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hφ _
  have val (g : G) : L (A g w) = P := by
    simp only [L, A, tensorPowerAction, w, PiTensorProduct.map_tprod,
      PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, ← Module.End.mul_apply, ← map_mul]
    let b := e.trans (((Equiv.mulLeft g).prodCongr (Equiv.refl (Fin 3))).trans e.symm)
    simpa [b, P, ← Module.End.mul_apply, ← map_mul] using
      Equiv.prod_comp b (fun i : Fin k => φ (ρ (e i).1 v))
  let u := ∑ g : G, A g w
  have hu (h : G) : A h u = u := by
    simp only [u, map_sum, mul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => A g w)
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlu : L u ≠ 0 := by
    simp only [u, map_sum, val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_ne_zero hc hp
  -- Average in the dual as well, and normalize at the fixed vector.
  let f := ∑ g : G, L.comp (A g)
  have hf : f u ≠ 0 := by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, hu, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact mul_ne_zero hc hlu
  refine ⟨k, hk, u, (f u)⁻¹ • f, by simp [hf], hu, ?_⟩
  intro g x
  change ((f u)⁻¹ • f) (A g x) = _
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  congr 1
  simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, mul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h => L (A h x))

