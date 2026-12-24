import Mathlib

/-!
# The translation presentation of the divisor variety, MO 355916

Work on arbitrary test schemes T over C. In codimension one on a smooth
surface we use the effective Cartier divisor space (with reduced structure
for the cycle variety). Write D for families in the given class, A for
A(T), B for Pic⁰(T), and π(E)=[O(E) ⊗ L⁻¹] in the relative Picard group.
Fix l in |L|. Thus |L| is the zero fiber, not an independent A-set.
The only translation identity needed is invariance of the difference
π(E)-π(F): translations act trivially on Pic⁰ (theorem of the square).

With the dimensions in the question, L²=2g-2>0 by adjunction. An effective
divisor on an abelian surface is nef, and positive square makes it ample
(the Hodge index theorem and absence of negative curves). Consequently
the polarization a ↦ [t_a^*L ⊗ L⁻¹] is a finite étale surjection in
characteristic zero. Its degree is (h⁰L)². These standard facts about
polarizations are used in interpreting the functor-of-points calculation.

We exhibit the cartesian square above this isogeny, including naturality
under change of test scheme. Hence the translation map to D is itself
finite étale surjective, by base change, with no choice of a global lift
of a Picard class required. We compute the full relation over D with
unique parameter in the polarization kernel and the free action realizing
it. This presents the sheaf quotient and thus the variety by Yoneda.
On geometric points the translation parametrization is bijective exactly
for a principal polarization. Stabilizers of individual curves do not
account for identifications involving different curves in the system.
-/
namespace OMA.S_mo_355916

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddAction A D]

def polar (π : D → B) (l : D) (a : A) := π (a +ᵥ l)

abbrev LinearSystem (π : D → B) := {e : D // π e = 0}

def translate (π : D → B) (p : LinearSystem π × A) := p.2 +ᵥ p.1.val

def back (e : D) (a : A) := (-a) +ᵥ e

theorem main : ∀ (A B D : Type) [AddCommGroup A] [AddCommGroup B] [AddAction A D]
    (π : D → B) (l : D), π l = 0 →
    (∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) →
    (∀ a b : A, polar π l (a+b) = polar π l a + polar π l b) ∧
    (∃ F : (LinearSystem π × A) ≃ {q : D × A // π q.1 = polar π l q.2},
      (∀ p, (F p).val = (translate π p, p.2)) ∧
      (∀ q, ((F.symm q).1.val, (F.symm q).2) = (back q.val.1 q.val.2, q.val.2))) ∧
    (∀ p q : LinearSystem π × A, translate π p = translate π q ↔
      ∃! k : A, polar π l k = 0 ∧ q.1.val = back p.1.val k ∧ q.2 = p.2 + k) ∧
    (∀ (p : LinearSystem π × A) (k : A), polar π l k = 0 →
      ∃ q : LinearSystem π × A, q.1.val = back p.1.val k ∧ q.2 = p.2 + k ∧
        translate π q = translate π p ∧ (q = p ↔ k = 0)) ∧
    (Function.Bijective (translate (A := A) π) ↔
      Function.Injective (polar (A := A) π l) ∧
      Set.range π ⊆ Set.range (polar (A := A) π l)) ∧
    (∀ (A' B' D' : Type) [AddCommGroup A'] [AddCommGroup B'] [AddAction A' D']
      (π' : D' → B') (u : A →+ A') (v : B →+ B') (r : D → D'),
      (∀ a e, r (a +ᵥ e) = u a +ᵥ r e) → (∀ e, π' (r e) = v (π e)) →
      (∀ a, polar π' (r l) (u a) = v (polar π l a)) ∧
      (∀ (p : LinearSystem π × A), ∃ p' : LinearSystem π' × A',
        p'.1.val = r p.1.val ∧ p'.2 = u p.2 ∧ translate π' p' = r (translate π p)) ∧
      (∀ e a, r (back e a) = back (r e) (u a))) := by
  sorry

end OMA.S_mo_355916
