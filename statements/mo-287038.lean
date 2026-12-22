import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Hyperplane sections of generalized Severi–Brauer varieties over ℝ

Source: https://mathoverflow.net/questions/287038
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We ask for a hyperplane-section example in the case where both central
simple algebras are matrix algebras over the real division quaternions
and both reduced dimensions are at least two. After base change to ℂ
these varieties are an orthogonal Grassmannian and a Grassmannian.
In the Plücker model the real descent data are induced by the
antilinear map (z,w) ↦ (−conj w, conj z) on each quaternionic pair.
-/

namespace OMA.S_mo_287038

open Matrix
open scoped BigOperators

abbrev Rows (m : ℕ) := Fin m × Bool
abbrev Coordinates (m k : ℕ) := Fin k ↪ Rows m
abbrev Vector (m k : ℕ) := Coordinates m k → ℂ

noncomputable def minors {m k : ℕ} (X : Matrix (Rows m) (Fin k) ℂ) : Vector m k :=
  fun i => (X.submatrix i id).det

/-- Nonzero Plücker vectors representing the points of the Grassmannian. -/
def grass (m k : ℕ) : Set (Vector m k) :=
  {z | z ≠ 0 ∧ ∃ X : Matrix (Rows m) (Fin k) ℂ, minors X = z}

/-- Isotropic subspaces for the symmetric form with identity Gram matrix. -/
def orthogonalGrass (m k : ℕ) : Set (Vector m k) :=
  {z | z ≠ 0 ∧ ∃ X : Matrix (Rows m) (Fin k) ℂ, Xᵀ * X = 0 ∧ minors X = z}

def swapRows (m : ℕ) : Rows m ≃ Rows m :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.swap false true)

/-- The semilinear action of quaternionic conjugate descent on minors. -/
noncomputable def descend {m k : ℕ} (z : Vector m k) : Vector m k :=
  fun j =>
    (∏ i : Fin k, if (j i).2 then (1 : ℂ) else -1) *
      star (z (j.trans (swapRows m).toEmbedding))

def SamePoint {ι : Type} (x y : ι → ℂ) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ x = a • y

/-- A projective morphism given locally by homogeneous coordinates of
the same degree on principal Zariski opens. -/
def IsRegular {ι κ : Type} (A : Set (ι → ℂ)) (f : A → (κ → ℂ)) : Prop :=
  ∀ x : A, ∃ (d e : ℕ) (Q : MvPolynomial ι ℂ) (P : κ → MvPolynomial ι ℂ),
    Q.IsHomogeneous e ∧ (∀ j, (P j).IsHomogeneous d) ∧ MvPolynomial.eval x.val Q ≠ 0 ∧
    ∀ y : A, MvPolynomial.eval y.val Q ≠ 0 →
      SamePoint (f y) (fun j => MvPolynomial.eval y.val (P j))

/-- Isomorphism of the projective varieties compatible with the real
descent action on projective points. -/
def HasRealIsomorphism {m k n l : ℕ} (A : Set (Vector m k)) (B : Set (Vector n l)) : Prop :=
  ∃ (f : A → B) (g : B → A),
    IsRegular A (fun x => (f x).val) ∧ IsRegular B (fun y => (g y).val) ∧
    (∀ x : A, SamePoint (g (f x)).val x.val) ∧
    (∀ y : B, SamePoint (f (g y)).val y.val) ∧
    ∀ x y : A, SamePoint y.val (descend x.val) →
      SamePoint (f y).val (descend (f x).val)

theorem main :
    ∃ (m k n l : ℕ) (L : Vector n l →ₗ[ℂ] ℂ),
      2 ≤ k ∧ k ≤ m ∧ 2 ≤ l ∧ l + 2 ≤ 2 * n ∧
      (∀ z : Vector n l, L (descend z) = 0 ↔ L z = 0) ∧
      (∃ z ∈ grass n l, L z ≠ 0) ∧
      HasRealIsomorphism (orthogonalGrass m k) {z ∈ grass n l | L z = 0} := by
  sorry

end OMA.S_mo_287038
