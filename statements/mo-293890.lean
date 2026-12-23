import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bounded adjoint of a closed Dirac / symmetric operator and essential self-adjointness

For a closed operator `D : dom -> H` on a complex Hilbert space `H`, equip `H^1 = dom`
with the graph inner product `<u, v>_{H^1} = <u, v>_H + <D u, D v>_H`, realized as the
closed graph subspace `graphSubmodule dom op` of `WithLp 2 (H × H)`. Then `J : H^1 -> H`
and `D : H^1 -> H` are bounded (norm <= 1) and unconditionally admit bounded adjoints
`J^*, D^* : H -> H^1` without assuming self-adjointness:
1. `J^*` is the two-sided inverse `(I + D^\dagger D)^{-1}`, and `D^* t` satisfies
   `t - D(D^* t) ∈ dom(D^\dagger)` with `D^\dagger(t - D(D^* t)) = D^* t` (in particular
   `D^* t = J^*(D^\dagger t)` for all `t ∈ dom(D^\dagger)`).
2. When `D` is self-adjoint, `(I + D^2) : dom(D^2) -> H` is bijective with inverse `J^*`,
   and the bounded adjoint is given by `D^* = D (D^2 + I)^{-1}`.
3. For a closed symmetric operator `D`, surjectivity of `I + D^2 : dom(D^2) -> H` is
   equivalent to self-adjointness of `D`.
4. On `l^2(N) = lp (fun _ : ℕ => ℂ) 2`, there exists a densely defined closed symmetric
   operator that is NOT self-adjoint (so `(I + D^2)^{-1}` does not exist on all of `l^2(N)`),
   yet `D : H^1 -> l^2(N)` still admits a bounded adjoint `D^* : l^2(N) -> H^1`.
-/

universe u

namespace OMA.S_mo_293890

/-- The Sobolev / graph Hilbert space `H^1 = {(u, D u) | u ∈ dom}` inside `WithLp 2 (H × H)`,
whose inner product is `<(u1, D u1), (u2, D u2)> = <u1, u2>_H + <D u1, D u2>_H`. -/
def graphSubmodule {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) : Submodule ℂ (WithLp 2 (H × H)) :=
  LinearMap.range
    ({ toFun := fun u : dom => WithLp.toLp 2 ((u : H), op u)
       map_add' := fun u v => by
         apply WithLp.ofLp_injective
         simp
       map_smul' := fun c u => by
         apply WithLp.ofLp_injective
         simp } : dom →ₗ[ℂ] WithLp 2 (H × H))

/-- The bounded inclusion `J : H^1 -> H`, `(u, D u) ↦ u`. -/
noncomputable def graphFstCLM {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) : graphSubmodule dom op →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => x.1.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      change ‖x.1.fst‖ ≤ ‖x.1‖
      have hsq : ‖x.1.fst‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖x.1.snd‖]
      nlinarith [norm_nonneg x.1.fst, norm_nonneg x.1])

/-- The bounded operator `D : H^1 -> H`, `(u, D u) ↦ D u`. -/
noncomputable def graphSndCLM {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) : graphSubmodule dom op →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => x.1.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      change ‖x.1.snd‖ ≤ ‖x.1‖
      have hsq : ‖x.1.snd‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖x.1.fst‖]
      nlinarith [norm_nonneg x.1.snd, norm_nonneg x.1])

/-- The unbounded adjoint graph relation `y ∈ dom(D^\dagger)` with `D^\dagger y = z`,
i.e. `<D u, y>_H = <u, z>_H` for all `u ∈ dom`. -/
def IsAdjointPair {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (y z : H) : Prop :=
  ∀ u : dom, inner ℂ (op u) y = inner ℂ (u : H) z

/-- Symmetry of `(dom, op)`: `<D u, v>_H = <u, D v>_H` for all `u, v ∈ dom`. -/
def IsSymmetricOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) : Prop :=
  ∀ u v : dom, inner ℂ (op u) (v : H) = inner ℂ (u : H) (op v)

/-- Self-adjointness of `(dom, op)`: symmetric and `graph(D^\dagger) ⊆ graph(D)`. -/
def IsSelfAdjointOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) : Prop :=
  IsSymmetricOp dom op ∧
    ∀ y z : H, IsAdjointPair dom op y z → ∃ hy : y ∈ dom, op ⟨y, hy⟩ = z

/-- Complete operator-theoretic answer to Question -1 and Question 0:
1. Unconditional boundedness (`‖J‖ <= 1`, `‖D‖ <= 1`) and exact formulas for `J^*` and `D^*`
   for any closed operator `D` on a complex Hilbert space `H` (without self-adjointness).
2. For any closed self-adjoint operator `D`, `(I + D^2)` is bijective with inverse `J^*`, and
   `D^* = D (D^2 + I)^{-1}` holds on all of `H` (affirming Question -1).
3. For any closed symmetric operator `D`, surjectivity of `I + D^2 : dom(D^2) -> H` is
   equivalent to self-adjointness `IsSelfAdjointOp dom op`.
4. Explicit separation on `l^2(N) = lp (fun _ : ℕ => ℂ) 2`: a densely defined closed symmetric
   operator that is not self-adjoint (so `I + D^2` is not surjective), yet `D : H^1 -> H`
   still admits a bounded adjoint `D^* : H -> H^1`. -/
theorem main :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
        (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H)))),
      let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
      let J := graphFstCLM dom op
      let D := graphSndCLM dom op
      let Jstar := ContinuousLinearMap.adjoint J
      let Dstar := ContinuousLinearMap.adjoint D
      ‖J‖ ≤ 1 ∧ ‖D‖ ≤ 1 ∧
      (∀ t : H,
        IsAdjointPair dom op (D (Jstar t)) (t - J (Jstar t)) ∧
        ∀ v : dom, IsAdjointPair dom op (op v) (t - (v : H)) → (v : H) = J (Jstar t)) ∧
      (∀ t : H, IsAdjointPair dom op (t - D (Dstar t)) (J (Dstar t))) ∧
      (∀ t z : H, IsAdjointPair dom op t z → Dstar t = Jstar z)) ∧
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
        (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H)))),
      IsSelfAdjointOp dom op →
      let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
      let J := graphFstCLM dom op
      let D := graphSndCLM dom op
      let Jstar := ContinuousLinearMap.adjoint J
      let Dstar := ContinuousLinearMap.adjoint D
      ∀ t : H,
        (∃ (v : dom) (hv : op v ∈ dom),
          (v : H) = J (Jstar t) ∧ (v : H) + op ⟨op v, hv⟩ = t ∧
          ∀ (w : dom) (hw : op w ∈ dom), (w : H) + op ⟨op w, hw⟩ = t → w = v) ∧
        J (Dstar t) = D (Jstar t)) ∧
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H),
      IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H))) →
      IsSymmetricOp dom op →
      (IsSelfAdjointOp dom op ↔
        ∀ t : H, ∃ (v : dom) (hv : op v ∈ dom), (v : H) + op ⟨op v, hv⟩ = t)) ∧
    (∃ (dom : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2))
        (op : dom →ₗ[ℂ] (lp (fun _ : ℕ => ℂ) 2))
        (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2
          ((lp (fun _ : ℕ => ℂ) 2) × (lp (fun _ : ℕ => ℂ) 2))))),
      let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
      Dense (dom : Set (lp (fun _ : ℕ => ℂ) 2)) ∧
      IsSymmetricOp dom op ∧
      ¬ IsSelfAdjointOp dom op ∧
      (∃ t : lp (fun _ : ℕ => ℂ) 2,
        ∀ (v : dom) (hv : op v ∈ dom), (v : lp (fun _ : ℕ => ℂ) 2) + op ⟨op v, hv⟩ ≠ t) ∧
      ∃ T : (lp (fun _ : ℕ => ℂ) 2) →L[ℂ] graphSubmodule dom op,
        ∀ (s : graphSubmodule dom op) (t : lp (fun _ : ℕ => ℂ) 2),
          inner ℂ (graphSndCLM dom op s) t = inner ℂ s (T t)) := by
  sorry

end OMA.S_mo_293890
