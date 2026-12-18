import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensors and Nuclear/Fredholm Operators (`mo-265130`)

We formalize the Grothendieck–Köthe theory of the canonical map
`ψ̄ : E' ⊗̂_π E → L(E)` from the completed projective tensor product to continuous/nuclear
linear operators and its relationship to the Approximation Property (AP):

1. **Algebraic Injectivity**: On any real vector space `E`, the canonical map
   `algPsi E : E* ⊗_ℝ E → End_ℝ(E)` sending `φ ⊗ x ↦ (y ↦ φ(y) • x)` is always injective
   (independent of any topology or approximation property).
2. **Grothendieck's Banach Space Theorem (AP ⇒ Injectivity of `ψ̄`)**:
   On any real Banach space `E`, every nuclear representation `t = ∑' n, φ_n ⊗ x_n`
   with `∑' n, ‖φ_n‖ * ‖x_n‖ < ∞` defines a bounded nuclear operator `nuclearOp t` and a
   continuous trace `nuclearTrace t` bounded by `∑' n, ‖φ_n‖ * ‖x_n‖`. Whenever `E` has the
   Approximation Property (`HasApproxProp E`), `ψ̄` is injective on `E' ⊗̂_π E`
   (`(∀ y, nuclearOp t y = 0) → IsProjTensorZero t ∧ nuclearTrace t = 0`).
   Contrapositively, any nonzero kernel element of `ψ̄` (in particular one with nonzero trace)
   obstructs the Approximation Property.
3. **Locally Convex Generalization (Directed Seminorms / Köthe's Framework)**:
   On any locally convex space `(E, S)` with directed seminorms satisfying `LcsHasApproxProp S`,
   every locally convex nuclear tensor `t` whose weak operator action vanishes
   (`∀ y, ∑' n, (t.phi n).toLinear y • t.vec n` is annihilated by every `α ∈ E'`, i.e.,
   `∀ α y, ∑' n, (t.phi n).toLinear y * α.toLinear (t.vec n) = 0`) vanishes under every
   projectively continuous bilinear form `B` (`IsLcsProjBilin S B`), and in particular has
   zero trace `∑' n, (t.phi n).toLinear (t.vec n) = 0`.
4. **Concrete Infinite-Dimensional Instantiation (`ℓ¹(ℕ, ℝ)`)**:
   The infinite-dimensional Banach space `lp (fun _ : ℕ => ℝ) 1` satisfies `HasApproxProp`,
   hence `ψ̄` is injective on `(ℓ¹)' ⊗̂_π ℓ¹`, and admits an explicit nonzero nuclear tensor
   with `nuclearTrace t₀ = 1` and `nuclearOp t₀ ≠ 0`.
-/

namespace OMA.S_mo_265130

open scoped TensorProduct

/-! ## Part 1: Algebraic Canonical Map `E* ⊗_ℝ E → End_ℝ(E)` -/

/-- Canonical algebraic map `ψ : E* ⊗_ℝ E → End_ℝ(E)` sending `φ ⊗ x ↦ (y ↦ φ(y) • x)`. -/
noncomputable def algPsi (E : Type) [AddCommGroup E] [Module ℝ E] :
    ((E →ₗ[ℝ] ℝ) ⊗[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E) :=
  TensorProduct.lift
    { toFun := fun φ =>
        { toFun := fun x =>
            { toFun := fun y => φ y • x
              map_add' := fun y₁ y₂ => by rw [map_add, add_smul]
              map_smul' := fun c y => by simp [smul_smul] }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => smul_add (φ y) x₁ x₂
          map_smul' := fun c x => LinearMap.ext fun y => by
            change φ y • (c • x) = c • (φ y • x)
            rw [smul_comm] }
      map_add' := fun φ₁ φ₂ => LinearMap.ext fun x => LinearMap.ext fun y => by
        change (φ₁ y + φ₂ y) • x = φ₁ y • x + φ₂ y • x
        rw [add_smul]
      map_smul' := fun c φ => LinearMap.ext fun x => LinearMap.ext fun y => by
        change (c * φ y) • x = c • (φ y • x)
        rw [mul_smul] }

/-! ## Part 2: Completed Projective Tensor Product and AP on Banach Spaces -/

/-- A nuclear representation `∑' n, φ_n ⊗ x_n` in the completed projective tensor product
`E' ⊗̂_π E` of a normed space `E`. -/
structure NuclearRep (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  phi : ℕ → (E →L[ℝ] ℝ)
  vec : ℕ → E
  summable_norm : Summable (fun n : ℕ => ‖phi n‖ * ‖vec n‖)

/-- The canonical nuclear operator `ψ̄(t)(y) = ∑' n, φ_n(y) • x_n` associated to `t : NuclearRep E`. -/
noncomputable def nuclearOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : NuclearRep E) (y : E) : E :=
  ∑' n : ℕ, t.phi n y • t.vec n

/-- The canonical trace `tr(t) = ∑' n, φ_n(x_n)` of a nuclear representation `t : NuclearRep E`. -/
noncomputable def nuclearTrace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : NuclearRep E) : ℝ :=
  ∑' n : ℕ, t.phi n (t.vec n)

/-- Vanishing of `t` in the completed projective tensor product `E' ⊗̂_π E`, characterized by
annihilation under every continuous bilinear form `B : E' × E → ℝ` (i.e., every element of
`(E' ⊗̂_π E)' ≅ B(E', E)`). -/
def IsProjTensorZero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : NuclearRep E) : Prop :=
  ∀ B : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ, (∑' n : ℕ, B (t.phi n) (t.vec n)) = 0

/-- A bounded linear operator `F : E →L[ℝ] E` has finite rank. -/
def IsFiniteRankOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E →L[ℝ] E) : Prop :=
  ∃ (m : ℕ) (α : Fin m → (E →L[ℝ] ℝ)) (u : Fin m → E),
    ∀ x : E, F x = ∑ j : Fin m, α j x • u j

/-- Grothendieck's Approximation Property (AP) on a Banach space `E` (in its equivalent
null-sequence formulation: every null sequence `x_n → 0` is uniformly approximated by a
finite-rank bounded linear operator). -/
def HasApproxProp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (x : ℕ → E), Filter.Tendsto x Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε →
      ∃ F : E →L[ℝ] E, IsFiniteRankOp F ∧ ∀ n : ℕ, ‖F (x n) - x n‖ ≤ ε

/-! ## Part 3: Locally Convex Spaces with Directed Seminorms (Köthe's Framework) -/

/-- A directed family of seminorms defining a locally convex topology on `E`. -/
structure SeminormFamily (E : Type) [AddCommGroup E] [Module ℝ E] where
  ι : Type
  nonempty : Nonempty ι
  p : ι → E → ℝ
  nonneg : ∀ i x, 0 ≤ p i x
  smul : ∀ i (c : ℝ) x, p i (c • x) = |c| * p i x
  add_le : ∀ i x y, p i (x + y) ≤ p i x + p i y
  directed : ∀ i j, ∃ k, ∀ x, p i x ≤ p k x ∧ p j x ≤ p k x

/-- Continuous linear functionals `E'` with respect to a `SeminormFamily S`. -/
structure LcsDual {E : Type} [AddCommGroup E] [Module ℝ E] (S : SeminormFamily E) where
  toLinear : E →ₗ[ℝ] ℝ
  bound : ∃ (i : S.ι) (C : ℝ), 0 ≤ C ∧ ∀ x, |toLinear x| ≤ C * S.p i x

/-- A null sequence `x_n → 0` in the locally convex topology induced by `S`. -/
def LcsNullSeq {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) (x : ℕ → E) : Prop :=
  ∀ (j : S.ι) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, S.p j (x n) ≤ ε

/-- A nuclear tensor representation `∑' n, φ_n ⊗ x_n` in a locally convex space `(E, S)`,
where `{φ_n}` is summably equicontinuous (controlled by a single seminorm `p_i`) and
`x_n → 0` in `(E, S)`. -/
structure LcsNuclearRep {E : Type} [AddCommGroup E] [Module ℝ E] (S : SeminormFamily E) where
  phi : ℕ → LcsDual S
  vec : ℕ → E
  equicont : ∃ (i : S.ι) (c : ℕ → ℝ),
    (∀ n, 0 ≤ c n) ∧ Summable c ∧ ∀ n x, |(phi n).toLinear x| ≤ c n * S.p i x
  vec_null : LcsNullSeq S vec

/-- Locally convex Approximation Property for `(E, S)`: every null sequence is uniformly
approximated in every seminorm `p_j` by a finite-rank continuous operator. -/
def LcsHasApproxProp {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) : Prop :=
  ∀ (x : ℕ → E), LcsNullSeq S x →
    ∀ (j : S.ι) (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (α : Fin m → LcsDual S) (u : Fin m → E),
        ∀ n : ℕ, S.p j ((∑ r : Fin m, (α r).toLinear (x n) • u r) - x n) ≤ ε

/-- A bilinear form `B : E' × E → ℝ` continuous for the locally convex projective tensor topology
on `(E, S)`: bilinear in both arguments and bounded on every equicontinuous disk
`{φ : |φ(y)| ≤ M · p_i(y)}` against some seminorm `p_j`. -/
def IsLcsProjBilin {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) (B : LcsDual S → E → ℝ) : Prop :=
  (∀ φ₁ φ₂ x, ∀ φ₃ : LcsDual S, φ₃.toLinear = φ₁.toLinear + φ₂.toLinear →
      B φ₃ x = B φ₁ x + B φ₂ x) ∧
  (∀ (c : ℝ) φ x, ∀ φ' : LcsDual S, φ'.toLinear = c • φ.toLinear →
      B φ' x = c * B φ x) ∧
  (∀ φ x y, B φ (x + y) = B φ x + B φ y) ∧
  (∀ φ (c : ℝ) x, B φ (c • x) = c * B φ x) ∧
  (∀ i : S.ι, ∃ (j : S.ι) (C : ℝ), 0 ≤ C ∧
    ∀ (φ : LcsDual S) (M : ℝ), 0 ≤ M →
      (∀ y, |φ.toLinear y| ≤ M * S.p i y) →
      ∀ x, |B φ x| ≤ C * M * S.p j x)

/-! ## Part 4: Main Theorem -/

/--
**Main Theorem (`mo-265130`: Tensors and Nuclear/Fredholm Operators).**

1. **Algebraic Injectivity**: For every real vector space `E`, `algPsi E : E* ⊗_ℝ E → End_ℝ(E)`
   is injective.
2. **Banach Space Norm/Trace Bounds and Grothendieck AP Theorem**: For every real Banach space `E`:
   - Every `t : NuclearRep E` satisfies `|nuclearTrace t| ≤ ∑' n, ‖t.phi n‖ * ‖t.vec n‖` and
     `∀ y, ‖nuclearOp t y‖ ≤ (∑' n, ‖t.phi n‖ * ‖t.vec n‖) * ‖y‖`.
   - If `HasApproxProp E`, then `ψ̄` is injective on `E' ⊗̂_π E`: every `t : NuclearRep E` with
     `∀ y, nuclearOp t y = 0` satisfies `IsProjTensorZero t ∧ nuclearTrace t = 0`.
   - Contrapositively, if there exists `t : NuclearRep E` with `∀ y, nuclearOp t y = 0` and
     `¬ IsProjTensorZero t` (in particular `nuclearTrace t ≠ 0`), then `¬ HasApproxProp E`.
3. **Locally Convex Generalization**: For every locally convex space `(E, S)` satisfying
   `LcsHasApproxProp S`, every locally convex nuclear tensor `t : LcsNuclearRep S` whose
   weak operator action vanishes (`∀ α y, ∑' n, (t.phi n).toLinear y * α.toLinear (t.vec n) = 0`)
   satisfies `(∑' n, B (t.phi n) (t.vec n)) = 0` for every projectively continuous bilinear form
   `B` (`IsLcsProjBilin S B`), and in particular has zero trace
   `(∑' n, (t.phi n).toLinear (t.vec n)) = 0`.
4. **Concrete Infinite-Dimensional Instantiation (`ℓ¹(ℕ, ℝ)`)**:
   On `E = lp (fun _ : ℕ => ℝ) 1`:
   - `E` is infinite-dimensional (`∀ n, ∃ v : Fin n → E, LinearIndependent ℝ v`),
   - `HasApproxProp E` holds,
   - `ψ̄` is injective on `E' ⊗̂_π E` (`∀ t, (∀ y, nuclearOp t y = 0) → IsProjTensorZero t ∧ nuclearTrace t = 0`),
   - there exists `t₀ : NuclearRep E` with `nuclearTrace t₀ = 1` and `∃ y, nuclearOp t₀ y ≠ 0`.
-/
theorem main :
    -- Part 1: Algebraic injectivity
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E], Function.Injective (algPsi E)) ∧
    -- Part 2: Banach space bounds, AP ⇒ injectivity of ψ̄, and contrapositive obstruction
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      (∀ t : NuclearRep E,
        |nuclearTrace t| ≤ (∑' n : ℕ, ‖t.phi n‖ * ‖t.vec n‖) ∧
        ∀ y : E, ‖nuclearOp t y‖ ≤ (∑' n : ℕ, ‖t.phi n‖ * ‖t.vec n‖) * ‖y‖) ∧
      (HasApproxProp E →
        ∀ t : NuclearRep E, (∀ y : E, nuclearOp t y = 0) →
          IsProjTensorZero t ∧ nuclearTrace t = 0) ∧
      ((∃ t : NuclearRep E, (∀ y : E, nuclearOp t y = 0) ∧ ¬ IsProjTensorZero t) →
        ¬ HasApproxProp E)) ∧
    -- Part 3: Locally convex space AP ⇒ injectivity of ψ̄ on nuclear tensors
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E] (S : SeminormFamily E),
      LcsHasApproxProp S →
      ∀ t : LcsNuclearRep S,
        (∀ (α : LcsDual S) (y : E),
          (∑' n : ℕ, (t.phi n).toLinear y * α.toLinear (t.vec n)) = 0) →
        (∀ B : LcsDual S → E → ℝ, IsLcsProjBilin S B →
          (∑' n : ℕ, B (t.phi n) (t.vec n)) = 0) ∧
        (∑' n : ℕ, (t.phi n).toLinear (t.vec n)) = 0) ∧
    -- Part 4: Concrete infinite-dimensional Banach instantiation on ℓ¹(ℕ, ℝ)
    ((∀ n : ℕ, ∃ v : Fin n → lp (fun _ : ℕ => ℝ) 1, LinearIndependent ℝ v) ∧
     HasApproxProp (lp (fun _ : ℕ => ℝ) 1) ∧
     (∀ t : NuclearRep (lp (fun _ : ℕ => ℝ) 1),
       (∀ y, nuclearOp t y = 0) → IsProjTensorZero t ∧ nuclearTrace t = 0) ∧
     (∃ t₀ : NuclearRep (lp (fun _ : ℕ => ℝ) 1),
       nuclearTrace t₀ = 1 ∧ ∃ y, nuclearOp t₀ y ≠ 0)) := by
  sorry

end OMA.S_mo_265130
