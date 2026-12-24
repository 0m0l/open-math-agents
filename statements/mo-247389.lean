import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.HopkinsLevitzki

/-!
MathOverflow 247389. The functorial dictionary at a point.

Use a Noetherian local k-algebra R, for example the local ring at a
k-point of a finite type k-scheme. The nth infinitesimal neighbourhood
has coordinate algebra Jₙ = R / m^(n+1). A pointed A-point is a k-algebra
map R → A carrying m into the maximal ideal of A. For the standard test
algebra A = k[t]/(t^(n+1)), this is precisely a centred n-jet of a curve:
the images of local functions are their truncated expansions along the
curve. At n = 1 these are the tangent vectors. Allowing every local
Artinian test algebra also probes simultaneous nilpotent directions.

The theorem proves representability at each bounded order, naturality
in the test algebra and compatibility with truncations. As every local
Artinian test algebra is bounded, the tower of Artinian Jₙ pro-represents
the pointed functor. This motivates asking for such a tower for abstract
deformation functors even in the absence of a moduli space. It does not
assert that all deformation functors have one.
-/
namespace OMA.S_mo_247389

open IsLocalRing

abbrev thick (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) :=
  (maximalIdeal R) ^ (n + 1)

theorem main : ∀ (k R : Type) [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R],
    (∀ n, IsArtinianRing (R ⧸ thick R n) ∧ IsLocalRing (R ⧸ thick R n)) ∧
    (∀ (A : Type) [CommRing A] [IsLocalRing A] [IsArtinianRing A],
      ∃ n, thick A n = ⊥) ∧
    (∀ (A : Type) [CommRing A] [Algebra k A] [IsLocalRing A] (n : ℕ),
      thick A n = ⊥ → ∀ f : R →ₐ[k] A,
        Ideal.map f (maximalIdeal R) ≤ maximalIdeal A ↔
          ∃! g : (R ⧸ thick R n) →ₐ[k] A,
            g.comp (Ideal.Quotient.mkₐ k (thick R n)) = f) ∧
    (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        (u : A →ₐ[k] B) (n m : ℕ) (h : n ≤ m)
        (g : (R ⧸ thick R n) →ₐ[k] A),
      ((u.comp g).comp (Ideal.Quotient.factorₐ k
        (show thick R m ≤ thick R n from Ideal.pow_le_pow_right (Nat.succ_le_succ h)))).comp
        (Ideal.Quotient.mkₐ k (thick R m)) =
      u.comp (g.comp (Ideal.Quotient.mkₐ k (thick R n)))) := by
  sorry

end OMA.S_mo_247389
