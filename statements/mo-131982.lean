import Mathlib.Init
/-!
For ℙ¹ stratified by infinity and the affine line, use the standard
two-stratum gluing description of exodromy. The open stratum is
contractible. Its local system with value B restricts to the constant
system on the punctured disk at infinity, whose link is the circle.
Thus the attaching data for the closed stalk A are a map from A
to the cochains of that link with coefficients in B. We compute this
complex naturally, at chain level, for any coefficient complex.

Use vertices 0,…,n and edges i→i+1 with last edge n→0. Work in the
total graded vector space of B. Edge labels have internal degree one
less than vertex labels. D denotes the internal differential. The
explicit projection, inclusion and homotopy below split the polygon
cochains onto B ⊕ B[−1], differential (D,−D). Hence the dg quiver
has two vertices (closed and open), and two arrows closed→open of
degrees 0 and −1 with zero differential. The last equivalence spells
out the two arrow equations. This is a dg presentation, not the
ordinary quiver of the perverse heart.
-/
namespace OMA.S_mo_131982
open Lean.Grind
variable {K : Type} [IntModule K]

def total (a : Nat → K) : Nat → K
  | 0 => 0
  | i+1 => total a i + a i

def edge (n : Nat) (a : Nat → K) (i : Nat) :=
  if i=n then a 0-a n else a (i+1) - a i

def dEdge (D : K → K) (n : Nat) (a b : Nat → K) (i : Nat) :=
  edge n a i - D (b i)

def incl (n : Nat) (c : K) (i : Nat) := if i=n then c else 0

theorem main : ∀ {K : Type} [IntModule K] (D : K → K),
    D 0 = 0 → (∀ x y, D (x+y) = D x + D y) → (∀ x, D (D x) = 0) →
    ∀ (n : Nat) (a b : Nat → K),
    (∀ i, dEdge D n (fun j => D (a j)) (dEdge D n a b) i = 0) ∧
    (∀ c : K, total (incl n c) (n+1) = c) ∧
    total (dEdge D n a b) (n+1) = -D (total b (n+1)) ∧
    (∀ x c i, dEdge D n (fun _ => x) (incl n c) i = incl n (-D c) i) ∧
    (∀ i, i ≤ n →
      D (total b i) + total (dEdge D n a b) i = a i-a 0 ∧
      edge n (total b) i = b i - incl n (total b (n+1)) i) ∧
    (∀ (A : Type) (d : A → A) (f g : A → K),
      (∀ x, (D (f x),-D (g x)) = (f (d x),g (d x))) ↔
       (∀ x, D (f x) = f (d x)) ∧ (∀ x, D (g x) + g (d x) = 0)) := by
  sorry
end OMA.S_mo_131982
