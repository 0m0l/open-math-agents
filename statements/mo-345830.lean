import Mathlib.Init

/-!
The stated linear system does not have that target, for any m.
Write Θ for the Abel image on J and π for the cyclic quotient.
The finite kernel is listed by K, including zero. Equality of
translates of Θ implies equality of their line bundles; injectivity
of the polarization map for the principal polarization then forces the
translating point to vanish. Thus distinct translates cannot represent
the same generic point. Over ℂ the generic degree on Θ is the size
of its stabilizer (the finitely many proper intersections can be
discarded). This is used below as the usual finite-quotient degree rule.

D is the numerical divisor group of J. Compute the square by
the norm identity π*π_*Θ = sum of the translates and projection
formula. Translation preserves numerical class, Θ²=2 by adjunction.
O(C) is ample by the finite pullback criterion, so surface Riemann–Roch
and vanishing compute its sections, adjunction its arithmetic genus.
For order two this is only a pencil; the proposed plane stratification
does not exist. In particular the final embedding question with
the indicated complete system and indicated projective dimension
has a negative answer. We do not ask about another polarization.
-/
namespace OMA.S_mo_345830


theorem main :
    ∀ (G D Pic : Type) [DecidableEq G] (K : List G) (o : G)
      (tr : G → D) (same : G → Prop) [DecidablePred same]
      (pol : G → Pic) (z : D) (add : D → D → D) (pair : D → Int)
      (degree : Nat) (square genus sections : Int),
    o ∈ K → K.Nodup → same o →
    (∀ g, same g → pol g = pol o) →
    (∀ x y, pol x = pol y → x = y) →
    degree = (K.filter (fun g => decide (same g))).length →
    pair z = 0 → (∀ x y, pair (add x y) = pair x + pair y) →
    (∀ g, tr g = tr o) → pair (tr o) = 2 →
    (degree = 1 → square = pair ((K.map tr).foldr add z)) →
    2*sections = square → 2*genus - 2 = square →
    degree = 1 ∧ square = 2*(K.length:Int) ∧ sections = (K.length:Int) ∧
    genus = (K.length:Int)+1 ∧ sections-1 < 2*(K.length:Int)-1 := by
  sorry

end OMA.S_mo_345830
