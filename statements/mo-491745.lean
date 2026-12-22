import Mathlib

/-!
# How fast can we solve SVP using an SVPγ subroutine?

Source: https://mathoverflow.net/questions/491745
Question by Péter Fazekas (CC BY-SA). Credit: @sturdy4days

We give a nonadaptive reduction with (p^n−1)/(p−1) distinct queries of the
original rank n for any prime p satisfying γ(n)² < p²−⌊p²/4⌋. In particular
γ(n) < √3 permits 2^n−1 queries. The factor at a given rank is denoted by γ.

As in the SVP definition in the question, n independent vectors in ℝ^d require
n ≤ d. Their matrix is the injective linear map b from real coefficient space
to the Euclidean target. We allow any real inner product space as target.
The input lattice consists of the images of the integer coefficient vectors.

Each query restricts the coefficients modulo p to one projective line. The
displayed transform gives an explicit basis change onto that sublattice.
Select a shortest element from the finite nonempty candidate list obtained
from the oracle responses. Every such choice solves the original exact problem.
-/

namespace OMA.S_mo_491745

noncomputable section
open Finset
open scoped Classical

def vec {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : (Fin n → ℝ) →ₗ[ℝ] E) (x : Fin n → ℤ) : E := b (fun i => (x i : ℝ))

def residue {n : ℕ} (p : ℕ) (x : Fin n → ℤ) : Fin n → ZMod p := fun j => (x j : ZMod p)

def query {n p : ℕ} (d : Fin n → ZMod p) : Set (Fin n → ℤ) :=
  {x | ∃ c : ZMod p, residue p x = c • d}

/-- In coefficient coordinates the columns are v in position i and p eⱼ elsewhere. -/
def transform {n : ℕ} (p : ℕ) (i : Fin n) (v x : Fin n → ℤ) : Fin n → ℤ :=
  fun j => x i * v j + if j = i then 0 else (p:ℤ)*x j

/-- The returned vector is expressed in the original lattice coordinates.
The approximation guarantee compares to every nonzero member of the query. -/
def Answers {n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : (Fin n → ℝ) →ₗ[ℝ] E) (γ : ℝ) (D : Finset (Fin n → ZMod p))
    (R : (Fin n → ZMod p) → Fin n → ℤ) : Prop :=
  ∀ d ∈ D, R d ∈ query d ∧ R d ≠ 0 ∧
    ∀ x ∈ query d, x ≠ 0 → ‖vec b (R d)‖ ≤ γ * ‖vec b x‖

/-- Try the coordinatewise integer quotients of each response by 1 through p−1.
All nonzero results give valid lattice vectors, even when division has a remainder. -/
def candidates {n p : ℕ} (D : Finset (Fin n → ZMod p))
    (R : (Fin n → ZMod p) → Fin n → ℤ) : Finset (Fin n → ℤ) :=
  ((D ×ˢ Ico 1 p).image (fun e i => R e.1 i / (e.2 : ℤ))).erase 0

theorem main : ∀ (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (γ : ℝ) (hγ : 1 ≤ γ)
    (hg : γ^2 + ((p^2/4:ℕ):ℝ) < (p:ℝ)^2),
    ∃ D : Finset (Fin n → ZMod p),
      D.card = (p^n-1)/(p-1) ∧ Set.InjOn query (D : Set (Fin n → ZMod p)) ∧
      (∀ d ∈ D, d ≠ 0 ∧ ∃ (i : Fin n) (v : Fin n → ℤ), v i = 1 ∧
        Function.Injective (transform p i v) ∧ Set.range (transform p i v) = query d) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (b : (Fin n → ℝ) →ₗ[ℝ] E), Function.Injective b →
        (∃ R, Answers b γ D R) ∧
        ∀ R, Answers b γ D R →
          (candidates D R).Nonempty ∧ (candidates D R).card ≤ D.card * (p-1) ∧
          ∀ w ∈ candidates D R, (∀ u ∈ candidates D R, ‖vec b w‖ ≤ ‖vec b u‖) →
            w ≠ 0 ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ‖vec b w‖ ≤ ‖vec b x‖ := by
  sorry

end
end OMA.S_mo_491745
