import Mathlib

/-!
# Covering a subset by finitely many proper subgroup cosets vs omitting a finite-index coset

Source: https://mathoverflow.net/questions/413925 (question body, comment `[1]` by @SashaP,
and OP's reply comment `[0]` stating the equivalent finite-index coset reformulation)
Credit: @yhay81

Claim: In a finitely generated infinite abelian group `G` (such as `A(K)` for an abelian variety
`A` over a number field `K` with `#A(K) = ∞`), for any subset `S ⊆ G`, the following are
equivalent:
1. There exist `n : ℕ`, proper subgroups `H_1, ..., H_n ⊊ G` (not required to be distinct), and
   points `x_1, ..., x_n ∈ G` such that `S ⊆ ⋃ i, (x_i + H_i) ≠ G`.
2. There exist a single proper finite-index subgroup `K ⊊ G` and a point `y ∈ G` such that the
   coset `y + K` is disjoint from `S` (i.e., `y + K ⊆ G \ S`).
Moreover, when (2) holds, one may take all subgroups in (1) equal to the same finite-index
subgroup `K` (taking the `[G : K] - 1` cosets distinct from `y + K`, as noted in the comments).

Conventions:
- `G` is a type with `[AddCommGroup G] [AddGroup.FG G] [Infinite G]`.
- A coset of `H : AddSubgroup G` at `x : G` is `{g : G | g - x ∈ H}`.
- Finite index is `K.index ≠ 0`, and properness is `K ≠ ⊤`.
- Part 1 states the equivalence `(1) ↔ (2)`. Part 2 states that (2) yields a cover of `S` by
  `K.index - 1` distinct cosets of `K` itself whose union avoids `y + K`.

Not stated here: the arithmetic-geometric problem of whether `S = f(X(K))` satisfies (1)/(2)
for a possibly ramified covering `f : X → A` of an abelian variety with `f(X(K)) ≠ A(K)`.
-/

namespace OMA.S_mo_413925

/-- The additive coset `x + H` of a subgroup `H` in an additive group `G`. -/
def addCoset {G : Type*} [AddCommGroup G] (x : G) (H : AddSubgroup G) : Set G :=
  {g : G | g - x ∈ H}

theorem main :
    ∀ (G : Type*) [AddCommGroup G] [AddGroup.FG G] [Infinite G] (S : Set G),
      ((∃ (n : ℕ) (H : Fin n → AddSubgroup G) (x : Fin n → G),
          (∀ i, H i ≠ ⊤) ∧
          S ⊆ ⋃ i, addCoset (x i) (H i) ∧
          (⋃ i, addCoset (x i) (H i)) ≠ Set.univ) ↔
        (∃ (K : AddSubgroup G) (y : G),
          K ≠ ⊤ ∧ K.index ≠ 0 ∧ addCoset y K ⊆ Sᶜ)) ∧
      (∀ (K : AddSubgroup G) (y : G),
        K ≠ ⊤ → K.index ≠ 0 → addCoset y K ⊆ Sᶜ →
        ∃ (x : Fin (K.index - 1) → G),
          S ⊆ ⋃ i, addCoset (x i) K ∧
          (⋃ i, addCoset (x i) K) ≠ Set.univ ∧
          ∀ i, addCoset y K ∩ addCoset (x i) K = ∅) := by
  sorry

end OMA.S_mo_413925
