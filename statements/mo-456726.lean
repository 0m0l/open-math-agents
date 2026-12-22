import Mathlib.Init

/-!
Yes, take a simple complex abelian fivefold A (for example a very
general principally polarized one). Embed by a very ample system and
fix a smooth integral complete intersection curve X. Work over a
countable field k of definition. Intersect four hyperplanes with all
4N coefficients algebraically independent over k, N the dimension of
the space of linear forms. By Bertini this gives a smooth integral
curve Y. We show addition is injective on points and tangent spaces,
hence a closed immersion by properness in characteristic zero.

The inputs spell out transcendence degree arithmetic: r(L) is trdeg
of points L over k, t(L) that of the entire coefficient tuple over
k(L), bounded by the sum of the four separate trdegs u_i(L).
Points cost at most five, points on X at most one; group operations
are defined over k. A form satisfying two independent linear equations
over k(L) costs at most N−2 (solve for two coefficients).
The two elementary rank tests are the very ample separation of two
distinct points and of a first jet. In the latter case the direction
is the translate of the tangent line of X at x, defined over k(x,y).
van i means the i-th form vanishes, jet i that its directional
derivative vanishes there. These tests apply separately to each form,
not to the sum morphism. No avoidance of secants or tangents is assumed.
-/
namespace OMA.S_mo_456726


theorem main :
    ∀ (A : Type) (X : A → Prop) (add : A → A → A)
      (van : Fin 4 → A → Prop) (jet : Fin 4 → A → A → Prop)
      (N : Nat) (r t : List A → Nat) (u : List A → Fin 4 → Nat),
    (∀ x x' y, add x y = add x' y → x = x') →
    r [] = 0 → (∀ x L, r (x::L) ≤ r L + 5) →
    (∀ x L, X x → r (x::L) ≤ r L + 1) →
    (∀ x x' y y', add x y = add x' y' → r [y',y,x,x'] ≤ r [y,x,x']) →
    (∀ L, 4*N ≤ r L + t L) →
    (∀ L, t L ≤ u L 0 + u L 1 + u L 2 + u L 3) →
    (∀ L i y y', y ∈ L → y' ∈ L → y ≠ y' →
      van i y → van i y' → u L i + 2 ≤ N) →
    (∀ L i x y, x ∈ L → y ∈ L → X x →
      van i y → jet i x y → u L i + 2 ≤ N) →
    let Y := fun y => ∀ i, van i y
    (∀ x x' y y', X x → X x' → Y y → Y y' →
      add x y = add x' y' → x = x' ∧ y = y') ∧
    ∀ x y, X x → Y y → ¬ (∀ i, jet i x y) := by
  sorry

end OMA.S_mo_456726
