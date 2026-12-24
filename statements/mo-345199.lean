import Mathlib

/-!
Use the graded free resolution model for local cohomology. A Noetherian
homogeneous ring is a graded quotient of S = A[X₁,...,Xᵣ], A = R₀.
Restriction to S preserves finiteness and the irrelevant Čech complex,
and S itself is allowed. Thus we quantify over S and finitely presented
graded modules, encoded by homogeneous columns of relations.

For H^i take j = r-i. Resolve the module through F_{j+1}, and take
homology at F_j after tensoring with the inverse monomial module E.
This is the standard Tor description: the Čech complex of S is flat
and has cohomology only in degree r, where it is E. In particular
H^r is computed directly from any presentation, with no injectivity
condition on its relation map. Degrees i > r give zero.
-/
namespace OMA.S_mo_345199
namespace GrLC
noncomputable section
abbrev Idx (r m : ℕ) := Fin m × (Fin r → ℕ)
abbrev Free (A : Type) [Zero A] (r m : ℕ) := Idx r m →₀ A
structure Data (A : Type) (r : ℕ) where
  rank : ℕ → ℕ
  deg : ∀ k, Fin (rank k) → ℤ
  col : ∀ k, Fin (rank (k+1)) → List (A × Idx r (rank k))
  homogeneous : ∀ k l t, t ∈ col k l →
    deg k t.2.1 + (∑ i, (t.2.2 i : ℤ)) = deg (k+1) l

variable {A : Type} [CommRing A] {r : ℕ} (D : Data A r)

/-- Ordinary polynomial differential on the monomial basis. -/
def ordinary (k : ℕ) : Free A r (D.rank (k+1)) →ₗ[A] Free A r (D.rank k) :=
  Finsupp.linearCombination A fun b =>
    ((D.col k b.1).map fun t => Finsupp.single (t.2.1, t.2.2 + b.2) t.1).sum

open Classical in
/-- Exponent a denotes the inverse monomial with powers -(aᵢ+1). -/
def inverseCol (k : ℕ) (b : Idx r (D.rank (k+1))) : Free A r (D.rank k) :=
  ((D.col k b.1).map fun t =>
    if t.2.2 ≤ b.2 then Finsupp.single (t.2.1, b.2 - t.2.2) t.1 else 0).sum

def differential (k : ℕ) := Finsupp.linearCombination A (inverseCol D k)

def cycles : (j : ℕ) → Submodule A (Free A r (D.rank j))
  | 0 => ⊤
  | k+1 => LinearMap.ker (differential D k)

def slice (j : ℕ) (n : ℤ) : Submodule A (Free A r (D.rank j)) :=
  Submodule.span A {x | ∃ b : Idx r (D.rank j),
    D.deg j b.1 - r - (∑ i, (b.2 i : ℤ)) = n ∧ x = Finsupp.single b 1}

def component (j : ℕ) (n : ℤ) :=
  (slice D j n ⊓ cycles D j).map (LinearMap.range (differential D j)).mkQ

def primes (j : ℕ) (n : ℤ) := associatedPrimes A (component D j n)

def increasing (P : ℤ → Set (Ideal A)) : Prop :=
  ∃ N : ℤ, ∀ n ≤ N, P n ⊆ P (n-1)

def stable (P : ℤ → Set (Ideal A)) : Prop :=
  ∃ N : ℤ, ∀ n ≤ N, P n = P (n-1)
end
end GrLC

open GrLC in
theorem main : ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A)
    (r i j : ℕ) (D : Data A r), i + j = r ∧
    (∀ k < j, LinearMap.range (ordinary D (k+1)) = LinearMap.ker (ordinary D k)) ∧
    increasing (primes D j) ∧ ¬ stable (primes D j) := by sorry
end OMA.S_mo_345199
