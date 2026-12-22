import Mathlib

/-!
# Mittag-Leffler type exactness for inverse systems over arbitrary directed sets
Source: https://mathoverflow.net/questions/262432

The asker has a projective system `{X_a}` indexed by a set that is not sequential, such that the
groups `[S, E ∧ X_a+]` are all finite, and asks for a Mittag-Leffler type argument giving
`[S, E ∧ X+] = lim_a [S, E ∧ X_a+]` (that is, no `lim^1` obstruction) for a general directed index
set. The algebraic content is that the inverse limit over any directed poset is exact on
inverse systems of finite abelian groups. We prove exactly this: for a directed index preorder `I`
and an inverse system (transition maps `B j → B i` for `i ≤ j`) of short exact sequences
`0 → A i → B i → C i → 0` of abelian groups with every `B i` finite, the sequence of inverse limits
`0 → lim A → lim B → lim C → 0` is exact (injectivity at `lim A` is immediate from levelwise
injectivity, the middle and the surjectivity onto `lim C` are the two assertions below).
-/

namespace OMA.S_mo_262432

theorem main : ∀ (I : Type) [Preorder I] [IsDirected I (· ≤ ·)]
    (A B C : I → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Finite (B i)]
    (fA : ∀ i j, i ≤ j → (A j →+ A i)) (fB : ∀ i j, i ≤ j → (B j →+ B i))
    (fC : ∀ i j, i ≤ j → (C j →+ C i))
    (hAid : ∀ i (h : i ≤ i), fA i i h = AddMonoidHom.id _)
    (hBid : ∀ i (h : i ≤ i), fB i i h = AddMonoidHom.id _)
    (hCid : ∀ i (h : i ≤ i), fC i i h = AddMonoidHom.id _)
    (hAcomp : ∀ i j k (h1 : i ≤ j) (h2 : j ≤ k),
      (fA i j h1).comp (fA j k h2) = fA i k (h1.trans h2))
    (hBcomp : ∀ i j k (h1 : i ≤ j) (h2 : j ≤ k),
      (fB i j h1).comp (fB j k h2) = fB i k (h1.trans h2))
    (hCcomp : ∀ i j k (h1 : i ≤ j) (h2 : j ≤ k),
      (fC i j h1).comp (fC j k h2) = fC i k (h1.trans h2))
    (ι : ∀ i, A i →+ B i) (π : ∀ i, B i →+ C i)
    (hι : ∀ i j (h : i ≤ j), (ι i).comp (fA i j h) = (fB i j h).comp (ι j))
    (hπ : ∀ i j (h : i ≤ j), (π i).comp (fB i j h) = (fC i j h).comp (π j))
    (hinj : ∀ i, Function.Injective (ι i))
    (hsurj : ∀ i, Function.Surjective (π i))
    (hexact : ∀ i (b : B i), π i b = 0 ↔ ∃ a, ι i a = b),
    (∀ c : ∀ i, C i, (∀ i j (h : i ≤ j), fC i j h (c j) = c i) →
      ∃ b : ∀ i, B i, (∀ i j (h : i ≤ j), fB i j h (b j) = b i) ∧ ∀ i, π i (b i) = c i) ∧
    (∀ b : ∀ i, B i, (∀ i j (h : i ≤ j), fB i j h (b j) = b i) → (∀ i, π i (b i) = 0) →
      ∃ a : ∀ i, A i, (∀ i j (h : i ≤ j), fA i j h (a j) = a i) ∧ ∀ i, ι i (a i) = b i) := by
  sorry

end OMA.S_mo_262432
