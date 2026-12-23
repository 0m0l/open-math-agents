import Mathlib.Init

/-!
MO 162182. An infinite family in all dimensions with possibly
nonconstant coefficients. Take a smooth projective curve C and
X = C × P^r, with η the class of L ⊠ O(1), L very ample on C.
Take any lisse integral F pulled back from C. In particular in odd
characteristic one can use a connected étale double cover C' → C and
the elliptic scheme obtained by descending C' × E by the deck involution
combined with inversion. Its Tate monodromy includes -1, so it is
nonconstant. For example take C' of genus ≥ 3 with free involution.

We work in the integral projective bundle presentation
H^*(C,F)[h]/(h^(r+1)), with twists understood. By cohomological
dimension two the only odd base degree is 1. Thus the entire odd part
is a truncated polynomial with coefficients V = H¹(C,F) modulo torsion.
The base summand of η kills all odd coefficients (target base degree 3),
and h acts by truncated shift. We compute the full iteration and the
inverse between the two homogeneous slices. No division, rank or
torsion-freeness condition on V is needed.
-/

namespace OMA.S_mo_162182

def slice {V : Type} (z : V) (r k : Nat) :=
  {f : Nat → V // ∀ i, i ≠ k ∨ r < i → f i = z}

def mulH {V : Type} (z : V) (r : Nat) (f : Nat → V) (i : Nat) :=
  if 0 < i ∧ i ≤ r then f (i-1) else z

def power {V : Type} (z : V) (r : Nat) (f : Nat → V) : Nat → Nat → V
  | 0 => f
  | n+1 => mulH z r (power z r f n)

theorem main : ∀ {V : Type} (z : V) (r : Nat),
    (∀ f : Nat → V, (∀ i, r < i → f i = z) → ∀ n i,
      power z r f n i = if n ≤ i ∧ i ≤ r then f (i-n) else z) ∧
    (∃ L : slice z r 0 → slice z r r, ∃ I : slice z r r → slice z r 0,
      (∀ f, (L f).val = power z r f.val r) ∧
      (∀ g, (I g).val 0 = g.val r) ∧
      (∀ f, I (L f) = f) ∧ (∀ g, L (I g) = g)) := by
  sorry

end OMA.S_mo_162182
