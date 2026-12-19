import Mathlib

/-!
# On the existence of Graph Monomorphism

Source: https://mathoverflow.net/questions/145391
Credit: @marcusbuffett

A graph homomorphism can be lifted through a second homomorphism
by assigning each source vertex a finite list of vertices over its
image. When the candidate lists for adjacent vertices are joined by
all possible edges, Hall's inequalities are necessary and sufficient
for an injective lift. This gives the matching criterion for
lifting into a blow-up with prescribed candidate vertices.
-/

namespace OMA.S_mo_145391

theorem main :
    ∀ (V W X : Type*) [Finite V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph X)
      (f : G →g K) (π : H →g K) (choices : V → Finset W),
    (∀ v, ∀ w ∈ choices v, π w = f v) →
    (∀ u v, G.Adj u v → ∀ a ∈ choices u, ∀ b ∈ choices v, H.Adj a b) →
    ((∀ s : Finset V, s.card ≤ (s.biUnion choices).card) ↔
      ∃ g : G →g H, Function.Injective g ∧ (∀ v, g v ∈ choices v) ∧
        (∀ v, π (g v) = f v)) := by
  sorry

end OMA.S_mo_145391
