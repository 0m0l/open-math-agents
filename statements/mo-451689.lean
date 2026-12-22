import Mathlib

/-!
# Two elementary facts behind connected fibers and surjectivity on π₁

Source: https://mathoverflow.net/questions/451689, two comments on the question (scores 5 and
2). The question asks whether a surjective proper map
f : X → Y of connected complex varieties with connected fibers has image of finite index on
π₁. The comments reduce it to two elementary facts, which are stated here:
(A) "if f : X → Y is a closed map of topological spaces with Y connected and every fiber
connected then X is connected" (for f continuous and surjective, as in the question);
(B) "G → H is surjective if and only if every transitive H-set is also transitive when viewed
as a G-set".

Conventions: in (A), connected means ConnectedSpace and a connected fiber means
IsConnected (f ⁻¹' {y}) (in particular nonempty). In (B), G and H are groups, φ : G →* H, an
H-set is a type Ω with MulAction H Ω, transitive means every x can be moved to every y, and Ω
is viewed as a G-set through φ (g acts as φ g).

Credit: @yhay81

Not stated: the question itself, the covering-space criterion for surjectivity on π₁ quoted in
the first comment, and the Galois correspondence for covering spaces.
-/

namespace OMA.S_mo_451689

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y), Continuous f →
      Function.Surjective f → IsClosedMap f → ConnectedSpace Y →
      (∀ y : Y, IsConnected (f ⁻¹' {y})) → ConnectedSpace X) ∧
    (∀ (G H : Type) [Group G] [Group H] (φ : G →* H),
      Function.Surjective φ ↔
        ∀ (Ω : Type) [MulAction H Ω], (∀ x y : Ω, ∃ h : H, h • x = y) →
          ∀ x y : Ω, ∃ g : G, φ g • x = y) := by
  sorry

end OMA.S_mo_451689
