import Mathlib

/-!
# The maximum number of lattice points in a bounded polytope

Source: https://mathoverflow.net/questions/297084

An integer coefficient bound H fixes the convention for the input size.
The function exactMax gives a finite calculation using integer arithmetic.
It enumerates m by n matrices of height at most H. A matrix receives score
zero if it has a nonzero recession vector inside the specified finite cube.
For every remaining matrix the score counts the lattice points for the
constant right-hand side H inside a second explicit cube. The maximum is
zero when no admissible system has a lattice point.

For entries of absolute value at most 2^d the upper bound is singly
exponential in d for fixed n, independently of m. The lower family has N
dimensions, 2N inequalities, height at most 2H and at least H^(N(N+1)/2)
lattice points. In particular allowing dimension to grow freely changes
the answer.
-/

namespace OMA.S_mo_297084
open Finset

def points {n : ℕ} {ι : Type*} (A : ι → Fin n → ℤ) (b : ι → ℤ) : Set (Fin n → ℤ) :=
  {x | ∀ r, ∑ i, A r i * x i ≤ b r}

def realPoints {n : ℕ} {ι : Type*} (A : ι → Fin n → ℤ) (b : ι → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ r, ∑ i, (A r i : ℝ) * x i ≤ b r}

def interval (R : ℕ) : Finset ℤ :=
  (range (2*R+1)).image (fun i : ℕ => (i:ℤ)-R)

def cube (n R : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => interval R)

def directions {m n : ℕ} (A : Fin m → Fin n → ℤ) (R : ℕ) : Finset (Fin n → ℤ) :=
    (cube n R).filter fun v => v ≠ 0 ∧ ∀ r, ∑ i, A r i*v i ≤ 0

def score {m n : ℕ} (H : ℕ) (A : Fin m → Fin n → ℤ) : ℕ :=
  if directions A ((4*(n*H+1))^n) = ∅ then
    ((cube n ((H+1)*(n*H+2)^n)).filter fun x => ∀ r, ∑ i, A r i*x i ≤ (H:ℤ)).card
  else 0

def exactMax (m n H : ℕ) : ℕ :=
  (Fintype.piFinset (fun _ : Fin m => cube n H)).sup (score H)

theorem main :
    (∀ (m n H : ℕ) (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ),
      (∀ r i, |A r i| ≤ H) → (∀ r, |b r| ≤ H) →
      (∃ R : ℝ, ∀ x ∈ realPoints A b, ∀ j, |x j| ≤ R) →
      (points A b).ncard ≤ exactMax m n H) ∧
    (∀ m n H : ℕ, 0 < exactMax m n H →
      ∃ A : Fin m → Fin n → ℤ, (∀ r i, |A r i| ≤ H) ∧
      (∃ R : ℝ, ∀ x ∈ realPoints A (fun _ => (H:ℤ)), ∀ j, |x j| ≤ R) ∧
      (points A (fun _ => (H:ℤ))).ncard = exactMax m n H) ∧
    (∀ m n d : ℕ, exactMax m n (2^d) ≤ (5*(n+2)^n)^n*2^(d*(n+1)*n)) ∧
    (∀ n H : ℕ, 0 < H →
      ∃ (A : Bool × Fin (n+1) → Fin (n+1) → ℤ) (b : Bool × Fin (n+1) → ℤ),
        (∀ r i, |A r i| ≤ 2*(H:ℤ)) ∧ (∀ r, |b r| ≤ 2*(H:ℤ)) ∧
        (∃ R : ℝ, ∀ x ∈ realPoints A b, ∀ j, |x j| ≤ R) ∧
        ∏ i : Fin (n+1), H^(i.val+1) ≤ (points A b).ncard) := by
  sorry

end OMA.S_mo_297084
