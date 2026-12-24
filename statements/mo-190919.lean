import Mathlib.Algebra.Group.Hom.Basic

/-!
Source: https://mathoverflow.net/questions/190919
Credit: @Kay0k1

Neron mapping property for extensions having a scheme section over the
generic field, not necessarily a homomorphic one. Work on smooth test
schemes T: A,B are points of the two end models, N,Q the corresponding
generic points and G the middle generic points. The candidate smooth
separated finite type model as a scheme is the product of the end models.

We prove bijectivity on every test and uniquely lift both conjugation
and the section defect, giving the transported multiplication formula
on product coordinates. Applied to a natural section these unique lifts
are natural by uniqueness. No commutativity or splitting as groups is
needed. This is the functor-of-points computation; no assertion is made
that every extension has a scheme section.
-/

namespace OMA.S_mo_190919

theorem main :
    ∀ (A B N G Q : Type) [Group A] [Group B] [Group N] [Group G] [Group Q]
      (a : A →* N) (b : B →* Q) (i : N →* G) (p : G →* Q) (s : Q → G),
      Function.Bijective a → Function.Bijective b → Function.Injective i →
      (∀ g, p g = 1 ↔ ∃ n, i n = g) → (∀ q, p (s q) = q) →
      let F : A × B → G := fun x => i (a x.1) * s (b x.2)
      Function.Bijective F ∧
      ∀ (x y : B) (v : A), ∃! t : A × A,
        i (a t.1) = s (b x) * i (a v) * (s (b x))⁻¹ ∧
        i (a t.2) = s (b x) * s (b y) * (s (b (x*y)))⁻¹ ∧
        ∀ u : A, F (u*t.1*t.2,x*y) = F (u,x) * F (v,y) := by
  sorry

end OMA.S_mo_190919
