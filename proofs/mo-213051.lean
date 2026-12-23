import OMAStatements.S_mo_213051
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_213051.main := by
  intro k H _ _ _
  let P : Submodule k (H ⊗[k] H) :=
    Submodule.span k {z : H ⊗[k] H | ∃ a b : H,
      z = Coalgebra.comul a * (1 ⊗ₜ[k] b)}
  change P = ⊤
  let Δ : H →ₗ[k] H ⊗[k] H := Coalgebra.comul
  let ε : H →ₗ[k] k := Coalgebra.counit
  let S : H →ₗ[k] H := HopfAlgebra.antipode (R := k) (A := H)
  let μ : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H
  let assoc := TensorProduct.assoc k H H H
  let C : H ⊗[k] H →ₗ[k] (H ⊗[k] H) ⊗[k] H := Δ.rTensor H
  let G : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    TensorProduct.map (LinearMap.id : H →ₗ[k] H) μ ∘ₗ assoc.toLinearMap
  let D : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    TensorProduct.map (LinearMap.id : H →ₗ[k] H) (μ ∘ₗ S.rTensor H) ∘ₗ
      assoc.toLinearMap
  let φ : H ⊗[k] H →ₗ[k] H ⊗[k] H := G ∘ₗ C
  let ψ : H ⊗[k] H →ₗ[k] H ⊗[k] H := D ∘ₗ C
  have hG (z : H ⊗[k] H) (b : H) :
      G (z ⊗ₜ[k] b) = z * (1 ⊗ₜ[k] b) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw =>
        simp only [TensorProduct.add_tmul, map_add, hz, hw, add_mul]
    | tmul a c => simp [G, assoc, μ]
  have hD (z : H ⊗[k] H) (b : H) :
      D (z ⊗ₜ[k] b) =
        (TensorProduct.map (LinearMap.id : H →ₗ[k] H) S z) * (1 ⊗ₜ[k] b) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw =>
        simp only [TensorProduct.add_tmul, map_add, hz, hw, add_mul]
    | tmul a c => simp [D, assoc, μ]
  have hφ (a b : H) : φ (a ⊗ₜ[k] b) = Δ a * (1 ⊗ₜ[k] b) := by
    change G (C (a ⊗ₜ[k] b)) = Δ a * (1 ⊗ₜ[k] b)
    rw [show C (a ⊗ₜ[k] b) = Δ a ⊗ₜ[k] b by simp [C], hG]
  have hψ (a b : H) :
      ψ (a ⊗ₜ[k] b) =
        (TensorProduct.map (LinearMap.id : H →ₗ[k] H) S (Δ a)) * (1 ⊗ₜ[k] b) := by
    change D (C (a ⊗ₜ[k] b)) = _
    rw [show C (a ⊗ₜ[k] b) = Δ a ⊗ₜ[k] b by simp [C], hD]
  have hφmul (z : H ⊗[k] H) (w : H) :
      φ (z * (1 ⊗ₜ[k] w)) = φ z * (1 ⊗ₜ[k] w) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z u hz hu => simp [hz, hu, add_mul]
    | tmul a c => simp [hφ, mul_assoc]
  let η : H ⊗[k] H →ₗ[k] H := μ ∘ₗ S.lTensor H
  let V : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    TensorProduct.map (LinearMap.id : H →ₗ[k] H) η ∘ₗ assoc.toLinearMap
  have hV_on (z : H ⊗[k] H) (c : H) :
      V (z ⊗ₜ[k] c) = z * (1 ⊗ₜ[k] S c) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw =>
        simp only [TensorProduct.add_tmul, map_add, hz, hw, add_mul]
    | tmul a b => simp [V, assoc, η, μ]
  have hV (z : H ⊗[k] H) :
      φ (TensorProduct.map (LinearMap.id : H →ₗ[k] H) S z) =
        V (Δ.rTensor H z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp [hz, hw]
    | tmul a c => simp [hφ, hV_on]
  let L : H →ₗ[k] H := μ ∘ₗ S.lTensor H ∘ₗ Δ
  have hV_assoc (a : H) (w : H ⊗[k] H) :
      V (assoc.symm (a ⊗ₜ[k] w)) = a ⊗ₜ[k] μ (S.lTensor H w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w u hw hu =>
        simp only [TensorProduct.tmul_add, map_add, hw, hu]
    | tmul b c => simp [V, assoc, η]
  have hVsymm (z : H ⊗[k] H) :
      V (assoc.symm (Δ.lTensor H z)) =
        TensorProduct.map (LinearMap.id : H →ₗ[k] H) L z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp [hz, hw]
    | tmul a c => simp [hV_assoc, L]
  have hL : L = Algebra.linearMap k H ∘ₗ ε := by
    simpa [L, μ, S, Δ, ε] using
      (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := H))
  have hco (x : H) :
      Δ.rTensor H (Δ x) = assoc.symm (Δ.lTensor H (Δ x)) := by
    apply assoc.injective
    have hx := congrArg
      (fun f : H →ₗ[k] H ⊗[k] (H ⊗[k] H) => f x)
      (Coalgebra.coassoc (R := k) (A := H))
    simpa [Δ, assoc, LinearMap.comp_apply] using hx
  have hbase (x y : H) :
      (TensorProduct.map (LinearMap.id : H →ₗ[k] H)
        (Algebra.linearMap k H ∘ₗ ε) (Δ x)) * (1 ⊗ₜ[k] y) = x ⊗ₜ[k] y := by
    let Y : k →ₗ[k] H := (LinearMap.id : k →ₗ[k] k).smulRight y
    let Q : H ⊗[k] k →ₗ[k] H ⊗[k] H :=
      TensorProduct.map (LinearMap.id : H →ₗ[k] H) Y
    have hQ (z : H ⊗[k] H) :
        Q (ε.lTensor H z) =
          (TensorProduct.map (LinearMap.id : H →ₗ[k] H)
            (Algebra.linearMap k H ∘ₗ ε) z) * (1 ⊗ₜ[k] y) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp [hz, hw, add_mul]
      | tmul a c => simp [Q, Y, Algebra.smul_def]
    have hcu : ε.lTensor H (Δ x) = x ⊗ₜ[k] (1 : k) := by
      simpa [Δ, ε] using
        (Coalgebra.lTensor_counit_comul (R := k) (A := H) x)
    calc
      (TensorProduct.map (LinearMap.id : H →ₗ[k] H)
          (Algebra.linearMap k H ∘ₗ ε) (Δ x)) * (1 ⊗ₜ[k] y) =
          Q (ε.lTensor H (Δ x)) := (hQ (Δ x)).symm
      _ = Q (x ⊗ₜ[k] (1 : k)) := by rw [hcu]
      _ = x ⊗ₜ[k] y := by simp [Q, Y]
  have hinv (x y : H) : φ (ψ (x ⊗ₜ[k] y)) = x ⊗ₜ[k] y := by
    rw [hψ, hφmul, hV, hco, hVsymm, hL]
    exact hbase x y
  have hφ_mem (z : H ⊗[k] H) : φ z ∈ P := by
    induction z using TensorProduct.induction_on with
    | zero => simpa using P.zero_mem
    | add z w hz hw =>
        rw [map_add]
        exact P.add_mem hz hw
    | tmul a b =>
        rw [hφ]
        apply Submodule.subset_span
        exact ⟨a, b, rfl⟩
  apply top_unique
  intro z hztop
  clear hztop
  induction z using TensorProduct.induction_on with
  | zero => exact P.zero_mem
  | add z w hz hw => exact P.add_mem hz hw
  | tmul x y =>
      have hmem := hφ_mem (ψ (x ⊗ₜ[k] y))
      rw [hinv] at hmem
      exact hmem
