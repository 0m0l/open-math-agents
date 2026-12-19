import Mathlib

/-!
# The splitting coefficient for a conic

Johannes Krah and Charles Vial, *On proper splinters in positive
characteristic*, the conic coefficient identity in the proof of
Proposition 11.4.
https://arxiv.org/abs/2309.02511

For a Frobenius exponent a = p^e, multiply the two sections used in the
conic case. The coefficient of (XYZ)^(a − 1) is one for both conic
equations XY − Z² and XY, selected by the Boolean smoothConic.
-/

namespace OMA.S_arxiv_2309_02511

open MvPolynomial

noncomputable def xyDegree (m : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 m + Finsupp.single 1 m

noncomputable def conic {k : Type*} [CommRing k] (c : k) : MvPolynomial (Fin 3) k :=
  monomial (xyDegree 1) 1 - monomial (Finsupp.single 2 2) c

theorem main : ∀ {k : Type*} [Field k] (p e d : ℕ) [Fact p.Prime] [CharP k p]
    (_ : 2 ≤ p ^ e) (_ : 2 ≤ d) (_ : d - 2 ≤ p ^ e - 1) (smoothConic : Bool),
    let c : k := if smoothConic then 1 else 0
    let a := p ^ e
    coeff (xyDegree (a - 1) + Finsupp.single 2 (a - 1))
      ((X 2 ^ (d - 2) * conic c) *
        (X 2 ^ (a - 1 - (d - 2)) * conic c ^ (a - 2))) = 1 := by
  sorry

end OMA.S_arxiv_2309_02511
