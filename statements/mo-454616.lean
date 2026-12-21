import Mathlib.Init

/-!
Example for K(G_m,2): take a smooth projective complex K3 surface.
Forget a flat gerbe to the underlying gerbe. Algebraically the latter
class lies in H²_et(X,G_m), which is torsion for regular integral X
(by injection into the Brauer group of the function field). But there
are analytic flat gerbes whose underlying analytic gerbes have infinite
order. Hence comparison fails already on components over the point.

Here K=H²(X,ℂ), V=H²(X,O)≅ℂ, B=H²(X,O*), D=H²(X,ℂ* constant);
C and A index analytic and algebraic flat gerbes. A locally constant
ℂ* cocycle is flat by giving it zero connection and curving forms.
Use the two exponential sequences and the natural square linking them.
The projection K→V is onto by Hodge decomposition, and the image of
H²(X,2πiℤ) in V can be enumerated since integral cohomology is
finitely generated. Multiplication by n+1 on V is injective.
The proof avoids the division hull of this image and constructs
the required nonalgebraizable analytic flat class. No failure of
comparison or existence of a nontorsion gerbe is assumed.
-/
namespace OMA.S_mo_454616


theorem main :
    ∀ (K V B D C A : Type) (p : K → V) (lattice : Nat → V)
      (mul : Nat → V → V) (pow : Nat → B → B) (unit : B)
      (exp : V → B) (cexp : K → D) (includeD : D → B)
      (flat : D → C) (forget : C → B) (compare : A → C),
    (∀ e : Nat → Nat → V, ∃ v, ∀ i j, v ≠ e i j) →
    (∀ v, ∃ k, p k = v) →
    (∀ n x y, mul n x = mul n y → x = y) →
    (∀ n v, pow n (exp v) = exp (mul n v)) →
    (∀ v, exp v = unit → ∃ j, v = lattice j) →
    (∀ k, includeD (cexp k) = exp (p k)) →
    (∀ d, forget (flat d) = includeD d) →
    (∀ a, ∃ n, pow n (forget (compare a)) = unit) →
    ∃ d, (∀ n, pow n (forget (flat d)) ≠ unit) ∧ ∀ a, compare a ≠ flat d := by
  sorry

end OMA.S_mo_454616
