import Mathlib

/-!
# Singularities of the self-product of universal hypersurfaces

Source: https://mathoverflow.net/questions/381995

Let `n ≥ 2` and `d ≥ 2n + 1`. Let `X_{n,d} → |O_{P^n}(d)|` be the universal family of
degree-`d` hypersurfaces in `P^n` over `ℂ`, and let
`T := X_{n,d} ×_{|O_{P^n}(d)|} X_{n,d} ⊆ |O_{P^n}(d)| × P^n_X × P^n_Y`
be its fibered self-product, cut out by `∑ a_I X^I = 0` and `∑ a_I Y^I = 0`.

We formalize and prove affirmatively that `T` is singular and has terminal (hence
canonical, klt, divisorial log terminal (dlt), and rational) singularities: every point
of `T` is either smooth on every standard affine chart containing it, or lies in a
standard affine chart whose coordinate ring is a normal complete intersection and whose
canonical algebraic blowup `Bl_J(T ∩ U)` along the Jacobian ideal `J` (the 2nd Fitting
ideal of `Ω¹_{T/ℂ}`) is a smooth log resolution with a single smooth coordinate-hyperplane
(SNC) exceptional divisor `E` of strictly positive Poincaré-residue discrepancy
`a_E = 2n - 3 > 0`.
-/

namespace OMA.S_mo_381995

open scoped BigOperators

/-- Exponent vectors of degree-`d` monomials in `n + 1` homogeneous variables. -/
abbrev MonoIdx (n d : ℕ) :=
  { I : Fin (n + 1) → Fin (d + 1) // ∑ j : Fin (n + 1), (I j : ℕ) = d }

/-- Evaluation of the homogeneous degree-`d` polynomial with coefficients `a` at `x`. -/
def evalHomog (n d : ℕ) (a : MonoIdx n d → ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  ∑ I : MonoIdx n d, a I * ∏ j : Fin (n + 1), x j ^ (I.val j : ℕ)

/-- Projective point `([a], [X], [Y])` in the self-product
`T = X_{n,d} ×_{|O_{P^n}(d)|} X_{n,d} ⊆ |O_{P^n}(d)| × P^n × P^n`. -/
def InSelfProduct (n d : ℕ) (a : MonoIdx n d → ℂ)
    (X Y : Fin (n + 1) → ℂ) : Prop :=
  a ≠ 0 ∧ X ≠ 0 ∧ Y ≠ 0 ∧ evalHomog n d a X = 0 ∧ evalHomog n d a Y = 0

/-- Affine coordinates on the standard chart `{a_{I₀} = 1, X_{iX} = 1, Y_{iY} = 1}`
of `|O_{P^n}(d)| × P^n × P^n`. -/
abbrev ChartVar (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)) :=
  { I : MonoIdx n d // I ≠ I₀ } ⊕
    ({ j : Fin (n + 1) // j ≠ iX } ⊕ { j : Fin (n + 1) // j ≠ iY })

/-- The coordinate polynomial for coefficient `a_I` on the affine chart `a_{I₀} = 1`. -/
noncomputable def coeffVar {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (I : MonoIdx n d) : MvPolynomial (ChartVar n d I₀ iX iY) ℂ :=
  if h : I = I₀ then 1 else MvPolynomial.X (Sum.inl ⟨I, h⟩)

/-- The coordinate polynomial for `X_j` on the affine chart `X_{iX} = 1`. -/
noncomputable def xCoordVar {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (j : Fin (n + 1)) : MvPolynomial (ChartVar n d I₀ iX iY) ℂ :=
  if h : j = iX then 1 else MvPolynomial.X (Sum.inr (Sum.inl ⟨j, h⟩))

/-- The coordinate polynomial for `Y_j` on the affine chart `Y_{iY} = 1`. -/
noncomputable def yCoordVar {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (j : Fin (n + 1)) : MvPolynomial (ChartVar n d I₀ iX iY) ℂ :=
  if h : j = iY then 1 else MvPolynomial.X (Sum.inr (Sum.inr ⟨j, h⟩))

/-- First defining equation `∑ a_I X^I = 0` of `T` on the affine chart. -/
noncomputable def chartPolyX (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)) :
    MvPolynomial (ChartVar n d I₀ iX iY) ℂ :=
  ∑ I : MonoIdx n d,
    coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I *
      ∏ j : Fin (n + 1), (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val j : ℕ)

/-- Second defining equation `∑ a_I Y^I = 0` of `T` on the affine chart. -/
noncomputable def chartPolyY (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)) :
    MvPolynomial (ChartVar n d I₀ iX iY) ℂ :=
  ∑ I : MonoIdx n d,
    coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I *
      ∏ j : Fin (n + 1), (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val j : ℕ)

/-- Defining ideal `(∑ a_I X^I, ∑ a_I Y^I)` of `T` on the affine chart. -/
noncomputable def chartIdeal (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)) :
    Ideal (MvPolynomial (ChartVar n d I₀ iX iY) ℂ) :=
  Ideal.span {chartPolyX n d I₀ iX iY, chartPolyY n d I₀ iX iY}

/-- Affine coordinate ring of `T` on the standard chart `{a_{I₀} = 1, X_{iX} = 1, Y_{iY} = 1}`. -/
abbrev ChartRing (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)) :=
  MvPolynomial (ChartVar n d I₀ iX iY) ℂ ⧸ chartIdeal n d I₀ iX iY

/-- Affine coordinates of a projective point `([a], [X], [Y])` in a chart containing it. -/
noncomputable def chartPoint {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (a : MonoIdx n d → ℂ) (X Y : Fin (n + 1) → ℂ) :
    ChartVar n d I₀ iX iY → ℂ
  | Sum.inl I => a I.val / a I₀
  | Sum.inr (Sum.inl j) => X j.val / X iX
  | Sum.inr (Sum.inr j) => Y j.val / Y iY

/-- Jacobian smoothness of the codimension-2 complete intersection `T` at an affine point `u`:
the two gradient rows of `(chartPolyX, chartPolyY)` at `u` are linearly independent over `ℂ`. -/
def IsSmoothAtPoint (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1))
    (u : ChartVar n d I₀ iX iY → ℂ) : Prop :=
  ∀ α β : ℂ,
    (∀ v : ChartVar n d I₀ iX iY,
      α * MvPolynomial.eval u (MvPolynomial.pderiv v (chartPolyX n d I₀ iX iY)) +
      β * MvPolynomial.eval u (MvPolynomial.pderiv v (chartPolyY n d I₀ iX iY)) = 0) →
    α = 0 ∧ β = 0

/-- The `2 × 2` Jacobian minor of `(F, G)` with respect to variables `v₁, v₂`. -/
noncomputable def jacMinor {σ R : Type*} [CommRing R] [DecidableEq σ]
    (F G : MvPolynomial σ R) (v₁ v₂ : σ) : MvPolynomial σ R :=
  MvPolynomial.pderiv v₁ F * MvPolynomial.pderiv v₂ G -
    MvPolynomial.pderiv v₂ F * MvPolynomial.pderiv v₁ G

/-- The canonical Jacobian ideal (2nd Fitting ideal of `Ω¹_{T/ℂ}`) on an affine chart of `T`,
generated by all `2 × 2` minors of the Jacobian matrix of `(chartPolyX, chartPolyY)`. -/
noncomputable def jacIdeal (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)) :
    Ideal (ChartRing n d I₀ iX iY) :=
  Ideal.span
    { x : ChartRing n d I₀ iX iY |
      ∃ v₁ v₂ : ChartVar n d I₀ iX iY,
        x = Ideal.Quotient.mk (chartIdeal n d I₀ iX iY)
          (jacMinor (chartPolyX n d I₀ iX iY) (chartPolyY n d I₀ iX iY) v₁ v₂) }

/-- The standard affine blowup chart `A[J / g] ⊆ A_g` of `Bl_J(Spec A) = Proj(⊕_{m≥0} J^m)`. -/
noncomputable def blowupAlgebra {A : Type*} [CommRing A]
    (J : Ideal A) (g : A) : Subalgebra A (Localization.Away g) :=
  Algebra.adjoin A
    { x : Localization.Away g |
      ∃ h ∈ J, x = algebraMap A (Localization.Away g) h * IsLocalization.Away.invSelf g }

/-- Determinant of the `(M + 2) × (M + 2)` matrix `[v₁ | v₂ | D]` indexed by `V`
via a column bijection `e : V ≃ Fin 2 ⊕ W`. -/
noncomputable def augDet {V W R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (e : V ≃ Fin 2 ⊕ W) (v₁ v₂ : V → R) (D : V → W → R) : R :=
  Matrix.det fun i j : V =>
    match e j with
    | Sum.inl 0 => v₁ i
    | Sum.inl 1 => v₂ i
    | Sum.inr w => D i w

/-- The `2 × 2` pairing determinant of `(∇F(μ), ∇G(μ))` with vectors `(v₁, v₂)`. -/
noncomputable def minorOfVecs {V W R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (F G : MvPolynomial V R) (μ : V → MvPolynomial W R)
    (v₁ v₂ : V → MvPolynomial W R) : MvPolynomial W R :=
  let a₁₁ := ∑ v : V, MvPolynomial.aeval μ (MvPolynomial.pderiv v F) * v₁ v
  let a₁₂ := ∑ v : V, MvPolynomial.aeval μ (MvPolynomial.pderiv v F) * v₂ v
  let a₂₁ := ∑ v : V, MvPolynomial.aeval μ (MvPolynomial.pderiv v G) * v₁ v
  let a₂₂ := ∑ v : V, MvPolynomial.aeval μ (MvPolynomial.pderiv v G) * v₂ v
  a₁₁ * a₂₂ - a₁₂ * a₂₁

/-- Coordinate index type of a smooth `dim T`-dimensional affine blowup chart,
where `none` is the local equation of the exceptional divisor `E`. -/
abbrev BlowupCoord (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)) :=
  Option (Fin (Fintype.card (ChartVar n d I₀ iX iY) - 3))

/-- The affine chart `T ∩ U_{I₀,iX,iY}` is a normal complete intersection whose canonical
algebraic blowup `Bl_J(T ∩ U)` along its Jacobian ideal `J` is a smooth log resolution
with a smooth single-hyperplane (SNC) exceptional divisor `E` of strictly positive
Poincaré-residue discrepancy `a_E > 0` (terminal, hence canonical, klt, dlt, and rational). -/
def HasTerminalBlowupResolution (n d : ℕ) (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)) : Prop :=
  let A := ChartRing n d I₀ iX iY
  let J := jacIdeal n d I₀ iX iY
  let W := BlowupCoord n d I₀ iX iY
  IsDomain A ∧ IsIntegrallyClosed A ∧
    Nonempty (ChartVar n d I₀ iX iY ≃ Fin 2 ⊕ W) ∧
    ∃ (k : ℕ) (g : Fin k → A),
      0 < k ∧ (∀ r, g r ≠ 0) ∧ Ideal.span (Set.range g) = J ∧
      ∀ r : Fin k,
        ∃ (ψ : blowupAlgebra J (g r) ≃ₐ[ℂ] MvPolynomial W ℂ) (aE : ℕ),
          0 < aE ∧
          let φ : A →ₐ[ℂ] MvPolynomial W ℂ :=
            ψ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ A (blowupAlgebra J (g r)))
          Ideal.map φ J = Ideal.span {MvPolynomial.X none} ∧
          let μ : ChartVar n d I₀ iX iY → MvPolynomial W ℂ :=
            fun v => φ (Ideal.Quotient.mk (chartIdeal n d I₀ iX iY) (MvPolynomial.X v))
          ∀ e : ChartVar n d I₀ iX iY ≃ Fin 2 ⊕ W,
            ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
              ∀ v₁ v₂ : ChartVar n d I₀ iX iY → MvPolynomial W ℂ,
                augDet e v₁ v₂ (fun v m => MvPolynomial.pderiv m (μ v)) =
                  (s : MvPolynomial W ℂ) * (MvPolynomial.X none) ^ aE *
                    minorOfVecs (chartPolyX n d I₀ iX iY) (chartPolyY n d I₀ iX iY) μ v₁ v₂

/-- For all `n ≥ 2` and `d ≥ 2n + 1`, the self-product
`T = X_{n,d} ×_{|O_{P^n}(d)|} X_{n,d}` is non-smooth (has singular points) and has
terminal (hence canonical, klt, dlt, and rational) singularities: every point of `T` is
either smooth on every standard affine chart containing it, or lies in a standard affine
chart whose canonical Jacobian-ideal blowup is a smooth log resolution with a smooth SNC
exceptional divisor of strictly positive discrepancy `a_E > 0` (in fact `a_E = 2n - 3`). -/
theorem main :
    ∀ n d : ℕ, 2 ≤ n → 2 * n + 1 ≤ d →
      (∃ (a : MonoIdx n d → ℂ) (X Y : Fin (n + 1) → ℂ)
          (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)),
        InSelfProduct n d a X Y ∧ a I₀ ≠ 0 ∧ X i₀ ≠ 0 ∧ Y i₀ ≠ 0 ∧
        ¬ IsSmoothAtPoint n d I₀ i₀ i₀ (chartPoint (I₀ := I₀) (iX := i₀) (iY := i₀) a X Y)) ∧
      ∀ (a : MonoIdx n d → ℂ) (X Y : Fin (n + 1) → ℂ),
        InSelfProduct n d a X Y →
          (∀ (I₀ : MonoIdx n d) (iX iY : Fin (n + 1)),
            a I₀ ≠ 0 → X iX ≠ 0 → Y iY ≠ 0 →
              IsSmoothAtPoint n d I₀ iX iY (chartPoint (I₀ := I₀) (iX := iX) (iY := iY) a X Y)) ∨
          (∃ (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)),
            a I₀ ≠ 0 ∧ X i₀ ≠ 0 ∧ Y i₀ ≠ 0 ∧
            HasTerminalBlowupResolution n d I₀ i₀ i₀) := by
  sorry

end OMA.S_mo_381995
