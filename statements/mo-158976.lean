import Mathlib

/-!
# A smooth toric Fano with reductive automorphism group violating Yau's inequality

Source: https://mathoverflow.net/questions/158976
Credit: @kent234535

The witness is the split projective bundle
`ℙ_{ℙ⁶ × ℙ¹}(𝒪 ⊕ 𝒪(6,-1))` over the complex numbers. We state the claim
in the standard toric fan and intersection-ring presentation of this witness.

There are eleven primitive rays, in blocks of seven, two, and two. The fan's
maximal cones omit one ray per block. With the two fiber rays denoted positive
and negative, the linear relations are sum(wide rays) = 6 * positive and
sum(narrow rays) = -positive, and the fiber rays are opposite. Choosing one
ray as the omission in each block gives a lattice basis for the cone. This
is the complete smooth projective-bundle fan, obtained by lifting the rays
of the product fan and including both half-lines of the fiber. The function
`CharacterValues` tests exactly the image of the dual lattice on these rays.
`AnticanonicalAmple` is strict convexity of the anticanonical support function.
`Reductive` is symmetry of the set of Demazure roots, the reductivity criterion
for the automorphism group (Nill, *Complete toric varieties with reductive
automorphism group*, Proposition 2.2 and Corollary 2.3).

In the Chow ring, x and y are the two base hyperplane classes and z is the
relative tangent class. The relations are x^7 = y^2 = 0 and z^2 = (6x-y)^2,
with integral of x^6*y*z equal to 2. The exact sequences of the projective
bundle give c1 = 7x+2y+z and c2 = 21x^2+14xy+(7x+2y)z. The recurrence computes
the four coefficients of the part of c1^k that may contribute to the top
intersection numbers, in the order x^k, x^(k-1)*y, x^(k-1)*z, x^(k-2)*y*z.
-/

namespace OMA.S_mo_158976

abbrev Ray := (Fin 7 ⊕ Fin 2) ⊕ Bool

def wide (i : Fin 7) : Ray := .inl (.inl i)
def narrow (j : Fin 2) : Ray := .inl (.inr j)
def fiber (b : Bool) : Ray := .inr b

def CharacterValues (u : Ray → ℤ) : Prop :=
  (∑ i, u (wide i)) = 6 * u (fiber true) ∧
  (∑ j, u (narrow j)) = -u (fiber true) ∧
  u (fiber false) = -u (fiber true)

def AnticanonicalAmple : Prop :=
  ∀ (i : Fin 7) (j : Fin 2) (b : Bool), ∃ u : Ray → ℤ, CharacterValues u ∧
    0 ≤ u (wide i) ∧ 0 ≤ u (narrow j) ∧ 0 ≤ u (fiber b) ∧
    ∀ a, a ≠ wide i → a ≠ narrow j → a ≠ fiber b → u a = -1

def IsRoot (u : Ray → ℤ) : Prop :=
  CharacterValues u ∧ ∃ a, u a = -1 ∧ ∀ b, b ≠ a → 0 ≤ u b

def Reductive : Prop := ∀ u : Ray → ℤ, IsRoot u → IsRoot (fun a => -u a)

def coeff : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | k+1 =>
    let (a, b, c, d) := coeff k
    (7*a+36*c, 2*a+7*b-12*c+36*d, a+7*c, b+2*c+7*d)

def firstChernNumber : ℤ := 2 * (coeff 8).2.2.2

def mixedChernNumber : ℤ :=
  let (a, b, c, d) := coeff 6
  2 * (21*d+14*c+7*b+2*a)

theorem main : AnticanonicalAmple ∧ Reductive ∧
    18 * mixedChernNumber < 8 * firstChernNumber := by
  sorry

end OMA.S_mo_158976
