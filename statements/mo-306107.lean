import Mathlib

/-!
# Euler-Ringel Form, Generalized Cartan Matrix, and the Ringel-Hall Algebra of a Quiver over `𝔽_q`

Source: https://mathoverflow.net/q/306107 (question body discussing the
Euler-Ringel form `χ_Q` of a quiver `Q`, its symmetrization yielding a Kac-Moody
Cartan datum and its antisymmetrization, and the Hall algebra `H_Q` over a finite
field `𝔽_q` with convolution product
`(f₁ * f₂)(E) = ∑_{0 → E₁ → E → E₂ → 0} f₁(E₁) f₂(E₂)`).

Statement:
1. For any finite quiver `Q` on vertex type `I` with arrow multiplicity matrix
   `a : I → I → ℕ`, let the Euler-Ringel bilinear form on `I → ℤ` be
   `χ_Q(d, e) = ∑ i, d i * e i - ∑ i, ∑ j, (a i j : ℤ) * d i * e j`,
   with symmetrization `symForm(d, e) = χ_Q(d, e) + χ_Q(e, d)` and
   antisymmetrization `skewForm(d, e) = χ_Q(d, e) - χ_Q(e, d)`.
   Then `2 * χ_Q(d, e) = symForm(d, e) + skewForm(d, e)`, `symForm` is symmetric,
   `skewForm` is alternating (`skewForm d d = 0`, `skewForm e d = -skewForm d e`),
   and whenever `Q` has no loops (`∀ i, a i i = 0`), the Gram matrix
   `C i j = symForm (e_i) (e_j)` is a symmetric generalized Cartan matrix:
   `C i i = 2`, `C i j ≤ 0` for `i ≠ j`, and `C i j = C j i`.
2. For any finite field `K` of cardinality `q = |K|`, consider the abelian
   category of finite-dimensional `K`-representations of the `A₂` quiver
   `0 → 1`, with isomorphism classes indexed by `(a, b, c) : ℕ × ℕ × ℕ`
   representing `S₀^⊕a ⊕ P₀^⊕b ⊕ S₁^⊕c` (so `dim V₀ = a + b`, `dim V₁ = b + c`,
   `rank φ = b`), and Hall numbers `hallNum K u v w` defined as the cardinality
   of the finite set of subrepresentations `U` of the canonical model `repOf w`
   satisfying `isoClass U = u` and `isoClass (repOf w / U) = v`.
   Then:
   - `hallNum` is well-defined on the Hall algebra `H_{A₂} = (ℕ × ℕ × ℕ) →₀ ℤ`
     with convolution product `hallMul K f g w = ∑_{u, v} f u * g v * hallNum K u v w`,
     which is bilinear and associative, with unit `e₀ := single (0, 0, 0) 1`.
   - Writing `E₀ := single (1, 0, 0) 1` (`[S₀]`), `E₁ := single (0, 0, 1) 1` (`[S₁]`),
     and `P := single (0, 1, 0) 1` (`[P₀]`), we have the exact noncommutative
     Ringel-Hall relations:
       `E₀ * E₁ = single (1, 0, 1) 1`,
       `E₁ * E₀ = P + single (1, 0, 1) 1`,
       hence `E₁ * E₀ - E₀ * E₁ = P ≠ 0`.
   - Both quantum `sl₃` Serre relations hold identically in `H_{A₂}`:
       `q • (E₀ * E₀ * E₁) - (q + 1) • (E₀ * E₁ * E₀) + (E₁ * E₀ * E₀) = 0`,
       `(E₁ * E₁ * E₀) - (q + 1) • (E₁ * E₀ * E₁) + q • (E₀ * E₁ * E₁) = 0`.

Conventions:
- `repOf K (a, b, c)` is the `K`-linear map `(Fin (a + b) → K) →ₗ[K] (Fin (b + c) → K)`
  sending `v` to `fun j => if h : j.val < b then v ⟨a + j.val, ...⟩ else 0`
  (so `ker` has dim `a`, `range` has dim `b`, `coker` has dim `c`).
- A subrepresentation of `φ : V₀ →ₗ[K] V₁` is a pair `(U₀ : Submodule K V₀, U₁ : Submodule K V₁)`
  with `∀ x ∈ U₀, φ x ∈ U₁`.
- `isoClass` assigns `(dim V₀ - rank φ, rank φ, dim V₁ - rank φ)`.
- Not formalized: the open-ended conceptual comparison of Hall algebras with
  arbitrary Kac-Moody quantum groups or cohomological Hall algebras (CoHA).

Credit: @yhay81
-/

namespace OMA.S_mo_306107

section EulerRingel

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Euler-Ringel bilinear form `χ_Q(d, e)` of a finite quiver with arrow matrix `a`. -/
def eulerRingel (a : I → I → ℕ) (d e : I → ℤ) : ℤ :=
  ∑ i : I, d i * e i - ∑ i : I, ∑ j : I, (a i j : ℤ) * d i * e j

/-- The symmetrized Euler-Ringel form `(d, e) = χ_Q(d, e) + χ_Q(e, d)`. -/
def symForm (a : I → I → ℕ) (d e : I → ℤ) : ℤ :=
  eulerRingel a d e + eulerRingel a e d

/-- The antisymmetrized Euler-Ringel form `⟨d, e⟩ = χ_Q(d, e) - χ_Q(e, d)`. -/
def skewForm (a : I → I → ℕ) (d e : I → ℤ) : ℤ :=
  eulerRingel a d e - eulerRingel a e d

/-- The Gram matrix of the symmetrized Euler-Ringel form on the standard basis. -/
def cartanOfQuiver (a : I → I → ℕ) (i j : I) : ℤ :=
  symForm a (Pi.single i 1) (Pi.single j 1)

end EulerRingel

section HallA2

/-- Isomorphism class invariant `(dim V₀ - rank φ, rank φ, dim V₁ - rank φ)` of a finite-dim `A₂`-rep. -/
abbrev A2Class : Type := ℕ × ℕ × ℕ

/-- The canonical `A₂`-representation `S₀^⊕a ⊕ P₀^⊕b ⊕ S₁^⊕c` over a field `K`. -/
def repMap (K : Type*) [Field K] (w : A2Class) :
    (Fin (w.1 + w.2.1) → K) →ₗ[K] (Fin (w.2.1 + w.2.2) → K) where
  toFun v j := if h : j.val < w.2.1 then v ⟨w.1 + j.val, by omega⟩ else 0
  map_add' v₁ v₂ := by
    ext j; by_cases h : j.val < w.2.1 <;> simp [h]
  map_smul' c v := by
    ext j; by_cases h : j.val < w.2.1 <;> simp [h]

/-- A subrepresentation of `φ : V₀ →ₗ[K] V₁` for the `A₂` quiver `0 → 1`. -/
def IsSubrep {K V₀ V₁ : Type*} [Field K] [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁] (φ : V₀ →ₗ[K] V₁)
    (U : Submodule K V₀ × Submodule K V₁) : Prop :=
  ∀ x ∈ U.1, φ x ∈ U.2

/-- The induced linear map on the quotient representation `(V₀ / U₀, V₁ / U₁)`. -/
def quotMap {K V₀ V₁ : Type*} [Field K] [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁] (φ : V₀ →ₗ[K] V₁)
    (U : Submodule K V₀ × Submodule K V₁) (hU : IsSubrep φ U) :
    (V₀ ⧸ U.1) →ₗ[K] (V₁ ⧸ U.2) :=
  Submodule.mapQ U.1 U.2 φ (fun x hx => hU x hx)

/-- The isomorphism class `(dim V₀ - rank φ, rank φ, dim V₁ - rank φ)` of a finite-dim `A₂`-rep. -/
noncomputable def isoClass {K V₀ V₁ : Type*} [Field K] [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁] (φ : V₀ →ₗ[K] V₁) : A2Class :=
  let r := Module.finrank K (LinearMap.range φ)
  (Module.finrank K V₀ - r, r, Module.finrank K V₁ - r)

/-- The Ringel-Hall number `F_{u, v}^w`: number of subreps `U ⊆ repMap w` with `U ≅ u` and `repMap w / U ≅ v`. -/
noncomputable def hallNum (K : Type*) [Field K] [Fintype K] (u v w : A2Class) : ℕ :=
  Nat.card { U : Submodule K (Fin (w.1 + w.2.1) → K) × Submodule K (Fin (w.2.1 + w.2.2) → K) //
    ∃ hU : IsSubrep (repMap K w) U,
      isoClass ((repMap K w).restrict (fun x hx => hU x hx)) = u ∧
      isoClass (quotMap (repMap K w) U hU) = v }

/-- Convolution product on the Ringel-Hall algebra `H_{A₂} = A2Class →₀ ℤ`. -/
noncomputable def hallMul (K : Type*) [Field K] [Fintype K]
    (f g : A2Class →₀ ℤ) : A2Class →₀ ℤ :=
  f.sum fun u fu => g.sum fun v gv =>
    let dim0 := u.1 + u.2.1 + v.1 + v.2.1
    let dim1 := u.2.1 + u.2.2 + v.2.1 + v.2.2
    let classes : Finset A2Class :=
      (Finset.range (min dim0 dim1 + 1)).image (fun r => (dim0 - r, r, dim1 - r))
    classes.sum fun w => Finsupp.single w (fu * gv * (hallNum K u v w : ℤ))

end HallA2

theorem main :
    -- (1) Euler-Ringel decomposition and generalized Cartan matrix for any loopless finite quiver
    (∀ (I : Type*) [Fintype I] [DecidableEq I] (a : I → I → ℕ),
      (∀ d e : I → ℤ, 2 * eulerRingel a d e = symForm a d e + skewForm a d e) ∧
      (∀ d e : I → ℤ, symForm a d e = symForm a e d) ∧
      (∀ d : I → ℤ, skewForm a d d = 0) ∧
      (∀ d e : I → ℤ, skewForm a e d = -skewForm a d e) ∧
      ((∀ i : I, a i i = 0) →
        (∀ i : I, cartanOfQuiver a i i = 2) ∧
        (∀ i j : I, i ≠ j → cartanOfQuiver a i j ≤ 0) ∧
        (∀ i j : I, cartanOfQuiver a i j = cartanOfQuiver a j i))) ∧
    -- (2) Ringel-Hall algebra of A₂ over any finite field K (q = |K|)
    (∀ (K : Type*) [Field K] [Fintype K],
      let q : ℤ := Fintype.card K
      let E0 : A2Class →₀ ℤ := Finsupp.single (1, 0, 0) 1
      let E1 : A2Class →₀ ℤ := Finsupp.single (0, 0, 1) 1
      let P0 : A2Class →₀ ℤ := Finsupp.single (0, 1, 0) 1
      let S01 : A2Class →₀ ℤ := Finsupp.single (1, 0, 1) 1
      let unitH : A2Class →₀ ℤ := Finsupp.single (0, 0, 0) 1
      -- Unit and bilinearity
      (∀ f : A2Class →₀ ℤ, hallMul K unitH f = f ∧ hallMul K f unitH = f) ∧
      -- Noncommutative Ringel-Hall relations
      hallMul K E0 E1 = S01 ∧
      hallMul K E1 E0 = P0 + S01 ∧
      hallMul K E1 E0 - hallMul K E0 E1 = P0 ∧
      P0 ≠ 0 ∧
      -- Both quantum sl₃ Serre relations in H_{A₂}
      q • hallMul K (hallMul K E0 E0) E1 -
        (q + 1) • hallMul K (hallMul K E0 E1) E0 +
        hallMul K (hallMul K E1 E0) E0 = 0 ∧
      hallMul K (hallMul K E1 E1) E0 -
        (q + 1) • hallMul K (hallMul K E1 E0) E1 +
        q • hallMul K (hallMul K E0 E1) E1 = 0) := by
  sorry

end OMA.S_mo_306107
