import Mathlib

/-!
Source: https://mathoverflow.net/questions/417425

In the principal component of the classical-to-adelic comparison, the map from
the integral SL quotient to the totally positive integral GL quotient modulo
the full real center is surjective. To describe its fibers, lift each totally
positive unit u to an integral matrix of determinant u. Two SL representatives
coincide on the GL side exactly when one is obtained from the other by this
lift, an integral determinant-one matrix, and archimedean scalars whose
inverse n-th powers are the images of u.

The map is injective exactly when every tuple of real n-th roots of a totally
positive unit comes from a single integral unit. With at least two real places,
the independent signs in the full center obstruct injectivity in even degree.
For n > 2 the square of a fundamental unit gives a totally positive unit
that is not an n-th power, so the map also fails to be injective. These
statements apply to the principal component regardless of narrow class number.
The relations below express equality of cosets on representatives. The matrix
dimension is written as d + 1.
-/

namespace OMA.S_mo_417425

open NumberField
open scoped MatrixGroups NumberField

abbrev RealPlace (K : Type) [Field K] :=
  {w : InfinitePlace K // w.IsReal}

abbrev Arch (K : Type) [Field K] (d : ℕ) :=
  RealPlace K → GL (Fin (d + 1)) ℝ

noncomputable def realInt {K : Type} [Field K] (w : RealPlace K) : 𝓞 K →+* ℝ :=
  (InfinitePlace.embedding_of_isReal w.2).comp (algebraMap (𝓞 K) K)

noncomputable def realUnit {K : Type} [Field K] (w : RealPlace K) : (𝓞 K)ˣ →* ℝˣ :=
  Units.map (realInt w)

noncomputable def embed {K : Type} [Field K] {d : ℕ} (g : GL (Fin (d + 1)) (𝓞 K)) :
    Arch K d :=
  fun w => Matrix.GeneralLinearGroup.map (realInt w) g

def scalar {K : Type} [Field K] {d : ℕ} (t : RealPlace K → ℝˣ) : Arch K d :=
  fun w => Matrix.GeneralLinearGroup.scalar (Fin (d + 1)) (t w)

def positive {K : Type} [Field K] (u : (𝓞 K)ˣ) : Prop :=
  ∀ w : RealPlace K, 0 < (realUnit w u : ℝ)

def archPositive {K : Type} [Field K] {d : ℕ} (x : Arch K d) : Prop :=
  ∀ w, 0 < (Matrix.GeneralLinearGroup.det (x w) : ℝ)

def special {K : Type} [Field K] {d : ℕ} (x : Arch K d) : Prop :=
  ∀ w, Matrix.GeneralLinearGroup.det (x w) = 1

def sameSL {K : Type} [Field K] {d : ℕ} (x y : Arch K d) : Prop :=
  ∃ g : GL (Fin (d + 1)) (𝓞 K), Matrix.GeneralLinearGroup.det g = 1 ∧ y = embed g * x

def sameGL {K : Type} [Field K] {d : ℕ} (x y : Arch K d) : Prop :=
  ∃ (g : GL (Fin (d + 1)) (𝓞 K)) (t : RealPlace K → ℝˣ),
    positive (Matrix.GeneralLinearGroup.det g) ∧ y = scalar t * embed g * x

noncomputable def detLift {K : Type} [Field K] (d : ℕ) (u : (𝓞 K)ˣ) :
    GL (Fin (d + 1)) (𝓞 K) :=
  (Matrix.GeneralLinearGroup.det_surjective u).choose

def Roots {K : Type} [Field K] (d : ℕ) (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ) : Prop :=
  ∀ w, t w ^ (d + 1) = realUnit w u

theorem main : ∀ (K : Type) [Field K] [NumberField K] (d : ℕ),
    (∀ y : Arch K d, archPositive y → ∃ x : Arch K d, special x ∧ sameGL y x) ∧
    (∀ x y : Arch K d, special x → special y →
      (sameGL x y ↔ ∃ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ),
        positive u ∧ Roots d u t ∧ sameSL (scalar t⁻¹ * embed (detLift d u) * x) y)) ∧
    (Nonempty (RealPlace K) →
      ((∀ x y : Arch K d, special x → special y → sameGL x y → sameSL x y) ↔
       (∀ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ), positive u → Roots d u t →
        ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v))) ∧
    (Nontrivial (RealPlace K) → Even (d + 1) →
      ∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y) ∧
    (Nontrivial (RealPlace K) → 2 < d + 1 →
      (∃ u : (𝓞 K)ˣ, positive u ∧ ∀ v : (𝓞 K)ˣ, v ^ (d + 1) ≠ u) ∧
      (∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y)) := by
  sorry

end OMA.S_mo_417425
