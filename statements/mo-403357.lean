import Mathlib

/-!
# Second dual of a ternary C*-ring

MathOverflow question by Math Lover.
https://mathoverflow.net/questions/403357
-/

namespace OMA.S_mo_403357

universe u

abbrev Bidual (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  StrongDual ℂ (StrongDual ℂ X)

/-- The axioms for the ternary product on the underlying complex Banach space. -/
structure IsTernaryCStarProduct {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (t : X → X → X → X) : Prop where
  add_first : ∀ a a' b c, t (a + a') b c = t a b c + t a' b c
  smul_first : ∀ (r : ℂ) a b c, t (r • a) b c = r • t a b c
  add_middle : ∀ a b b' c, t a (b + b') c = t a b c + t a b' c
  smul_middle : ∀ (r : ℂ) a b c, t a (r • b) c = star r • t a b c
  add_third : ∀ a b c c', t a b (c + c') = t a b c + t a b c'
  smul_third : ∀ (r : ℂ) a b c, t a b (r • c) = r • t a b c
  assoc_middle : ∀ a b c d e, t (t a b c) d e = t a (t d c b) e
  assoc_third : ∀ a b c d e, t (t a b c) d e = t a b (t c d e)
  norm_cube : ∀ a, ‖t a a a‖ = ‖a‖ ^ 3
  norm_bound : ∀ a b c, ‖t a b c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖

/--
Math Lover asks whether the second dual of every ternary C*-ring is again a
ternary C*-ring. https://mathoverflow.net/questions/403357

The opening sentence specifies a complex Banach space, outer linearity, middle
conjugate linearity, and the two norm axioms. Its associative ternary product
uses associativity of the second kind, as in equation (2.1) of Landesman and
Russo. In particular the inner middle product takes d, c, b in that order.

In the question asking whether the second dual is again a ternary C*-ring,
second dual means the iterated continuous complex dual with its operator norm
and its automatic Banach space structure. We read again as asking for a product
extending the given product along the canonical evaluation embedding, as in
the Arens extension used to prove Theorem 2 of Landesman and Russo.
https://doi.org/10.4153/CMB-1983-038-x

Not stated here: the request for references and the follow-up comment about the
associated C*-algebra, which are outside the bidual existence claim.

Controls run in Python. On seven complex scalars, including zero and nonreal
values, the three associativity expressions agreed for both products
±a * conj(b) * c. Both norm checks used squared absolute values. On all
five-tuples of 2 by 2 matrix units, the three expressions agreed for a * bᴴ * c.
The tuple (E₁₁, E₁₁, E₁₁, E₂₁, E₂₁) gives E₁₁, while the unreversed
middle product gives zero.
-/
theorem main :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    ∀ t : X → X → X → X, IsTernaryCStarProduct t →
    let j := NormedSpace.inclusionInDoubleDual ℂ X
    ∃ T : Bidual X → Bidual X → Bidual X → Bidual X,
      IsTernaryCStarProduct T ∧ ∀ a b c, T (j a) (j b) (j c) = j (t a b c) := by
  sorry

end OMA.S_mo_403357
