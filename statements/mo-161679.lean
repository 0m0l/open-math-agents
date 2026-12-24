import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Singularities of the minimal Schubert variety in `W ρ W` for `PGL_n`

Source: https://mathoverflow.net/questions/161679

MathOverflow question 161679 asks whether, for an adjoint group `G` with extended affine Weyl
group `W_e = W ⋉ X` (where `X` is the coweight lattice and `W` is the finite Weyl group),
`ρ ∈ X` the half-sum of the positive coroots, and `w ∈ W_e` the minimal-length representative
of the double coset `W ρ W`, the corresponding Schubert variety `S_w` in the affine flag
variety of `G` is Gorenstein (noting that `S_w` is a point for `G = PGL(2)` and a projective
line for `G = PGL(3)`).

We formalize this question for the adjoint family `G = PGL_n` (`n ≥ 2`) over `ℂ`:
* `W_e(PGL_n)` is realized by affine permutations `π : ℤ → ℤ` of period `n` modulo shifts
  `i ↦ i + m * n`, with `ρ ∈ X = ℤⁿ / ℤ·(1,…,1)` represented by `(n - 1, n - 2, …, 0)`.
* The standard Iwahori subgroup `I ⊂ GL_n(ℂ⸨t⸩)` consists of matrices over `ℂ⟦t⟧` whose
  reduction mod `t` is lower-triangular and invertible.
* On each opposite Iwahori cell `Ω_y = I⁻ y I / I` (for `y` in the same connected component
  as `w`), every matrix in `I w I ∩ Ω_y` lies in the finite-dimensional reduced-echelon
  affine chart `ChartCoord n w y → ℂ`. The reduced Schubert variety `S_w ∩ Ω_y` has
  coordinate ring `ℂ[ChartCoord n w y] / schubertChartIdeal n w y`, where
  `schubertChartIdeal n w y` is the vanishing ideal of `I w I ∩ Ω_y`.
* At any `T`-fixed point `y ∈ S_w`, the local ring `𝒪_{S_w, y}` is the localization of
  `ℂ[S_w ∩ Ω_y]` at the origin maximal ideal, and `S_w` is Gorenstein at `y` iff `𝒪_{S_w, y}`
  has finite injective dimension as a module over itself.
-/

namespace OMA.S_mo_161679

open scoped BigOperators Classical

/-- An affine permutation of period `n`: a bijection `π : ℤ → ℤ` with `π (i + n) = π i + n`.
Modulo shifts `i ↦ i + m * n`, these form the extended affine Weyl group `W_e(PGL_n)`. -/
def IsAffinePerm (n : ℕ) (π : ℤ → ℤ) : Prop :=
  Function.Bijective π ∧ ∀ i : ℤ, π (i + n) = π i + n

/-- The finite Weyl group `W ≅ S_n` inside `W_e(PGL_n)`: affine permutations preserving
`{0, …, n - 1}`. -/
def IsFiniteWeyl (n : ℕ) (σ : ℤ → ℤ) : Prop :=
  IsAffinePerm n σ ∧ ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ σ i ∧ σ i < n

/-- Translation `t_ρ` by the half-sum of positive coroots `ρ ∈ X` of `PGL_n`, represented in
`X = ℤⁿ / ℤ·(1,…,1)` by `(n - 1, n - 2, …, 0)`. -/
def rhoTranslation (n : ℕ) (i : ℤ) : ℤ :=
  i + ((n : ℤ) - 1 - i % (n : ℤ)) * (n : ℤ)

/-- Affine permutations representing elements of the double coset `W ρ W` in `W_e(PGL_n)`. -/
def InDoubleCosetWRhoW (n : ℕ) (w : ℤ → ℤ) : Prop :=
  ∃ (σ₁ σ₂ : ℤ → ℤ) (m : ℤ),
    IsFiniteWeyl n σ₁ ∧ IsFiniteWeyl n σ₂ ∧
    ∀ i : ℤ, w i = σ₁ (rhoTranslation n (σ₂ i)) + m * (n : ℤ)

/-- Coxeter length of an affine permutation `w` of period `n`: the number of affine inversions
`(i, j)` with `0 ≤ i < n`, `i < j`, and `w j < w i`. -/
noncomputable def affineLength (n : ℕ) (w : ℤ → ℤ) : ℕ :=
  Set.ncard {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.1 < n ∧ p.1 < p.2 ∧ w p.2 < w p.1}

/-- `w` is a minimal-length representative of the double coset `W ρ W` in `W_e(PGL_n)`. -/
def IsMinimalInWRhoW (n : ℕ) (w : ℤ → ℤ) : Prop :=
  InDoubleCosetWRhoW n w ∧
  ∀ u : ℤ → ℤ, InDoubleCosetWRhoW n u → affineLength n w ≤ affineLength n u

/-- The standard Iwahori subgroup `I ⊂ GL_n(ℂ⸨t⸩)`: matrices over `ℂ⟦t⟧` whose constant term
is lower-triangular and invertible. -/
def InIwahori {n : ℕ} (M : Matrix (Fin n) (Fin n) (LaurentSeries ℂ)) : Prop :=
  (∀ i j : Fin n, ∀ d : ℤ, d < 0 → (M i j).coeff d = 0) ∧
  (∀ i j : Fin n, i < j → (M i j).coeff 0 = 0) ∧
  (∀ i : Fin n, (M i i).coeff 0 ≠ 0)

/-- The monomial matrix in `GL_n(ℂ⸨t⸩)` of an affine permutation `w : ℤ → ℤ`, mapping
`e_j ↦ t^(w j / n) e_{w j % n}`. -/
noncomputable def permMatrix (n : ℕ) (w : ℤ → ℤ) : Matrix (Fin n) (Fin n) (LaurentSeries ℂ) :=
  Matrix.of fun i j =>
    if (i : ℤ) = w (j : ℤ) % (n : ℤ) then HahnSeries.single (w (j : ℤ) / (n : ℤ)) 1 else 0

/-- Membership of `g ∈ GL_n(ℂ⸨t⸩)` in the `PGL_n`-Iwahori double coset of `w`:
`g = c • (uL * permMatrix n w * uR)` for some nonzero `c ∈ ℂ⸨t⸩` and `uL, uR ∈ I`. -/
def InPGLIwahoriOrbit (n : ℕ) (w : ℤ → ℤ)
    (g : Matrix (Fin n) (Fin n) (LaurentSeries ℂ)) : Prop :=
  ∃ (c : LaurentSeries ℂ) (uL uR : Matrix (Fin n) (Fin n) (LaurentSeries ℂ)),
    c ≠ 0 ∧ InIwahori uL ∧ InIwahori uR ∧ g = c • (uL * permMatrix n w * uR)

/-- Lower row bound `min_{b ≥ j} w b` for column `j` of any matrix in `I w I`. -/
def lowerBound (n : ℕ) (w : ℤ → ℤ) (j : Fin n) : ℤ :=
  (List.finRange n).foldl
    (fun acc b => min acc (if j ≤ b then w (b : ℤ) else w (b : ℤ) + (n : ℤ)))
    (w (j : ℤ))

/-- Coordinates of the opposite Iwahori cell `Ω_y = I⁻ y I / I` within the finite-dimensional
lattice-chain stratum containing `I w I / I`. -/
def ChartCoord (n : ℕ) (w y : ℤ → ℤ) : Type :=
  { p : ℤ × Fin n //
    (lowerBound n w p.2 ≤ p.1 ∧ p.1 < y (p.2 : ℤ)) ∧
    ∃ b : ℤ, b < (p.2 : ℤ) ∧ y b = p.1 }

/-- The unique reduced-echelon matrix in `GL_n(ℂ⸨t⸩)` for coordinates `z : ChartCoord n w y → ℂ`
in the opposite Iwahori cell `Ω_y`. -/
noncomputable def echelonMatrix (n : ℕ) (w y : ℤ → ℤ)
    (z : ChartCoord n w y → ℂ) : Matrix (Fin n) (Fin n) (LaurentSeries ℂ) :=
  permMatrix n y +
  Matrix.of fun (i j : Fin n) =>
    ∑ r ∈ Finset.Ico (lowerBound n w j) (y (j : ℤ)),
      if h : (lowerBound n w j ≤ r ∧ r < y (j : ℤ)) ∧ ∃ b : ℤ, b < (j : ℤ) ∧ y b = r then
        if (i : ℤ) = r % (n : ℤ) then
          HahnSeries.single (r / (n : ℤ)) (z ⟨(r, j), h⟩)
        else 0
      else 0

/-- The vanishing ideal of the open Iwahori orbit `I w I / I` in the opposite-cell affine
chart `Ω_y`, defining the reduced affine Schubert variety `S_w ∩ Ω_y`. -/
noncomputable def schubertChartIdeal (n : ℕ) (w y : ℤ → ℤ) :
    Ideal (MvPolynomial (ChartCoord n w y) ℂ) :=
  ⨅ z : { z : ChartCoord n w y → ℂ // InPGLIwahoriOrbit n w (echelonMatrix n w y z) },
    RingHom.ker (MvPolynomial.eval z.1)

/-- Coordinate ring `ℂ[S_w ∩ Ω_y]` of the reduced Schubert variety `S_w` on `Ω_y`. -/
abbrev SchubertChartRing (n : ℕ) (w y : ℤ → ℤ) : Type :=
  MvPolynomial (ChartCoord n w y) ℂ ⧸ schubertChartIdeal n w y

/-- Evaluation at the `T`-fixed point `y` (origin `z = 0`) on `ℂ[S_w ∩ Ω_y]`. -/
noncomputable def evalOrigin {n : ℕ} {w y : ℤ → ℤ}
    (hy : schubertChartIdeal n w y ≤
      RingHom.ker (MvPolynomial.eval (0 : ChartCoord n w y → ℂ))) :
    SchubertChartRing n w y →+* ℂ :=
  Ideal.Quotient.lift (schubertChartIdeal n w y)
    (MvPolynomial.eval (0 : ChartCoord n w y → ℂ))
    (fun _ hf => hy hf)

/-- The local ring `𝒪_{S_w, y}` of `S_w` at a `T`-fixed point `y ∈ S_w` (localization of
`ℂ[S_w ∩ Ω_y]` at the origin maximal ideal `{f | f(0) = 0}`). -/
abbrev SchubertLocalRing {n : ℕ} {w y : ℤ → ℤ}
    (hy : schubertChartIdeal n w y ≤
      RingHom.ker (MvPolynomial.eval (0 : ChartCoord n w y → ℂ))) : Type :=
  Localization ((nonZeroDivisors ℂ).comap (evalOrigin hy).toMonoidHom)

/-- A Noetherian local ring `A` is Gorenstein if it has finite injective dimension as a module
over itself. -/
def IsGorensteinLocalRing (A : Type) [CommRing A] : Prop :=
  ∃ d : ℕ, CategoryTheory.HasInjectiveDimensionLE (ModuleCat.of A A) d

/-- Is the Schubert variety `S_w` for `G = PGL_n` (`n ≥ 2`) over `ℂ` Gorenstein at every
`T`-fixed point `y ∈ S_w`? -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∀ w : ℤ → ℤ, IsMinimalInWRhoW n w →
        ∀ y : ℤ → ℤ, IsAffinePerm n y →
          (∑ j : Fin n, y (j : ℤ) = ∑ j : Fin n, w (j : ℤ)) →
          ∀ hy : schubertChartIdeal n w y ≤
            RingHom.ker (MvPolynomial.eval (0 : ChartCoord n w y → ℂ)),
            IsGorensteinLocalRing (SchubertLocalRing hy) := by
  sorry

end OMA.S_mo_161679
