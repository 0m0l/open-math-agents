import Mathlib

/-!
# Higher order Pansu derivative (MathOverflow question 69029)

Source: https://mathoverflow.net/questions/69029

The question asks whether the Pansu derivative of a function `f : G → ℝ` on a Carnot group `G`
can be extended to higher order derivatives, what replaces the `k`-linear maps on `U^{⊗k}` of
the Euclidean theory, and whether there is a Taylor approximation with an error estimate.

## Reading and answer formalized here

* Carnot groups are modelled, as usual (Folland-Stein, Bonfiglioli-Lanconelli-Uguzzoni), in
  exponential coordinates: `G = ℝ^N` with a smooth group law `mul` whose identity is `0`, and
  integer weights `w i ≥ 1` (coordinate `i` belongs to the layer `V_{w i}`), such that the
  dilations `δ_r x = (r ^ w i * x i)_i` are group automorphisms for every `r > 0`.
  Every Carnot group of step `n` is isomorphic to such a model (with weights in `1, ..., n`).
  We do not impose the bracket generating (stratification) condition `[V_i, V_1] = V_{i+1}`:
  the theorem below holds for all such graded groups, so in particular for all Carnot groups.
* Answer to question 1: the role of the (symmetric) `j`-linear maps `L(U^{⊗j}, ℝ)` is played by
  the homogeneous polynomials of degree `j` on `G`, i.e. polynomial functions `P` with
  `P (δ_r x) = r ^ j * P x` (homogeneity with respect to the dilations, not to scalars).
  In the Euclidean case they are exactly the maps `x ↦ A (x, ..., x)` with `A` symmetric
  `j`-linear.
* Answer to question 2: for a function `f` of class `C^(k+1)` and a point `g` there are
  `P 0, ..., P k` (the higher Pansu derivatives of `f` at `g`), `P j` a homogeneous polynomial
  of degree `j`, such that, locally uniformly in `x`,
  `|f (g * δ_ε x) - Σ_{j ≤ k} ε ^ j * P j x| ≤ C * ε ^ (k + 1)` for `0 < ε ≤ 1`.
  They are unique (already the pointwise `o(ε ^ k)` expansion determines them),
  `P 0` is the constant `f g`, `P 1` is the Pansu derivative of `f` at `g` (a homomorphism
  `(G, mul) → (ℝ, +)`, the locally uniform limit of `(f (g * δ_ε x) - f g) / ε`), and in the
  Euclidean (abelian, step one) case `P j x = D^j f(g)(x, ..., x) / j!`, the classical Taylor
  terms.
-/

namespace OMA.S_mo_69029

open Finset

/-- The anisotropic dilation `δ_r x = (r ^ w i * x i)_i` of `ℝ^N` with weights `w`. -/
def dil {N : ℕ} (w : Fin N → ℕ) (r : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => r ^ w i * x i

/-- A graded (homogeneous) Lie group in exponential coordinates: `ℝ^N` with a smooth group law
with identity `0`, smooth inverse, and integer weights `w i ≥ 1` such that every dilation
`δ_r`, `r > 0`, is a group automorphism. Carnot groups are exactly those (up to isomorphism)
whose weight one layer generates the Lie algebra; this extra condition is not needed below. -/
structure GradedGroup (N : ℕ) where
  /-- the weight (layer index) of each coordinate -/
  w : Fin N → ℕ
  one_le_w : ∀ i, 1 ≤ w i
  /-- the group law -/
  mul : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)
  /-- the inverse -/
  inv : (Fin N → ℝ) → (Fin N → ℝ)
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  zero_mul : ∀ x, mul 0 x = x
  mul_zero : ∀ x, mul x 0 = x
  inv_mul : ∀ x, mul (inv x) x = 0
  mul_inv : ∀ x, mul x (inv x) = 0
  contDiff_mul :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (Fin N → ℝ) × (Fin N → ℝ) => mul p.1 p.2)
  contDiff_inv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) inv
  dil_mul : ∀ r : ℝ, 0 < r → ∀ x y, dil w r (mul x y) = mul (dil w r x) (dil w r y)

/-- `P` is a homogeneous polynomial of degree `j` on `G`: a polynomial function of the
(exponential) coordinates with `P (δ_r x) = r ^ j * P x` for all `r > 0`. -/
def IsHomogeneousPolynomial {N : ℕ} (G : GradedGroup N) (j : ℕ) (P : (Fin N → ℝ) → ℝ) :
    Prop :=
  (∃ p : MvPolynomial (Fin N) ℝ, ∀ x, P x = MvPolynomial.eval x p) ∧
  ∀ r : ℝ, 0 < r → ∀ x, P (dil G.w r x) = r ^ j * P x

/-- `L` is the Pansu derivative of `f` at `g` (definition from the question): `L` is a group
homomorphism `(G, mul) → (ℝ, +)` and `(f (g * δ_ε x) - f g) / ε → L x` as `ε → 0⁺`,
uniformly for `x` in every compact set. -/
def IsPansuDerivative {N : ℕ} (G : GradedGroup N) (f : (Fin N → ℝ) → ℝ) (g : Fin N → ℝ)
    (L : (Fin N → ℝ) → ℝ) : Prop :=
  (∀ x y, L (G.mul x y) = L x + L y) ∧
  ∀ K : Set (Fin N → ℝ), IsCompact K → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x ∈ K,
      |(f (G.mul g (dil G.w ε x)) - f g) / ε - L x| < η

/-- Pointwise Taylor expansion of order `k` along dilations:
`f (g * δ_ε x) = Σ_{j ≤ k} ε ^ j * Q j x + o(ε ^ k)` as `ε → 0⁺`, for every `x`. -/
def HasPointwiseExpansion {N : ℕ} (G : GradedGroup N) (f : (Fin N → ℝ) → ℝ) (g : Fin N → ℝ)
    (k : ℕ) (Q : ℕ → (Fin N → ℝ) → ℝ) : Prop :=
  ∀ x : Fin N → ℝ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    |f (G.mul g (dil G.w ε x)) - ∑ j ∈ range (k + 1), ε ^ j * Q j x| ≤ η * ε ^ k

/-- Higher order Pansu derivatives and the stratified Taylor theorem. -/
theorem main :
    ∀ (N : ℕ) (G : GradedGroup N) (k : ℕ) (f : (Fin N → ℝ) → ℝ), ContDiff ℝ (k + 1) f →
      ∀ g : Fin N → ℝ, ∃ P : ℕ → (Fin N → ℝ) → ℝ,
        -- the `j`-th derivative is a homogeneous polynomial of degree `j`
        (∀ j, IsHomogeneousPolynomial G j (P j)) ∧
        -- order zero: the value
        (∀ x, P 0 x = f g) ∧
        -- order one: the Pansu derivative
        (1 ≤ k → IsPansuDerivative G f g (P 1)) ∧
        -- Taylor theorem with error estimate, locally uniformly in `x`
        (∀ K : Set (Fin N → ℝ), IsCompact K → ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ K,
          |f (G.mul g (dil G.w ε x)) - ∑ j ∈ range (k + 1), ε ^ j * P j x| ≤
            C * ε ^ (k + 1)) ∧
        -- uniqueness: any pointwise expansion of order `k` has the same coefficients
        (∀ Q : ℕ → (Fin N → ℝ) → ℝ, HasPointwiseExpansion G f g k Q →
          ∀ j ≤ k, Q j = P j) ∧
        -- Euclidean case: the classical terms `D^j f(g)(x, ..., x) / j!`
        ((∀ i, G.w i = 1) → (∀ x y, G.mul x y = x + y) →
          ∀ j ≤ k, ∀ x, P j x = (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f g (fun _ => x)) := by
  sorry

end OMA.S_mo_69029
