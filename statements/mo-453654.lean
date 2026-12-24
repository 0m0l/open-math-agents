import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# An obstruction to Hilbert homology, independent of the choice of cells

Source: https://mathoverflow.net/questions/453654 (0x11111)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

Interpret a homology theory in the ordinary functorial sense, with
Hilbert spaces and bounded linear maps. There is a no-go result before
even asking about the boundary operators. In EVERY degree all parallel
maps have the same effect. Thus on nonempty spaces a functor is naturally
isomorphic to its value on a point (the unique map there is inverted by
any section). Even the two inclusions of a point in a two-point space
are indistinguishable. This contradicts ordinary nonzero coefficients
with finite additivity.

The first assertion isolates exactly the local obstruction. It only
needs countably many disjoint copies of a space, arbitrary reindexing
and the ability to choose between two maps independently per component.
This also applies to submanifold categories closed under those operations.
The second assertion implements the argument in TopCat. Completeness,
homotopy invariance, infinite additivity and any restriction on the
dimension of cells are unnecessary. This rules out the usual functorial
theory even allowing infinite cells. It leaves room for restricted
morphisms, extra geometric data, or nonbounded maps, as in variants of
L² homology.
-/

open CategoryTheory
noncomputable section
namespace OMA.S_mo_453654
universe u v w

def Reindex {𝕜 : Type w} [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x : ℕ → E) :=
  ∀ r : ℕ → ℕ, ∃ T : E →L[𝕜] E, ∀ n, T (x n) = x (r n)

def ChooseTwo {𝕜 : Type w} [RCLike 𝕜] {E F : Type v} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    (x : ℕ → E) (a b : F) :=
  ∀ s : ℕ → Bool, ∃ T : E →L[𝕜] F, ∀ n, T (x n) = if s n then a else b

theorem main :
    (∀ (𝕜 : Type w) [RCLike 𝕜] (E F : Type v) [NormedAddCommGroup E]
      [NormedAddCommGroup F] [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
      (x : ℕ → E) (a b : F), Reindex (𝕜 := 𝕜) x → ChooseTwo (𝕜 := 𝕜) x a b → a = b) ∧
    (∀ (𝕜 : Type w) [RCLike 𝕜] (H : TopCat.{u} → Type v)
      [∀ X, NormedAddCommGroup (H X)] [∀ X, InnerProductSpace 𝕜 (H X)]
      (D : ∀ {X Y : TopCat.{u}}, (X ⟶ Y) → H X →L[𝕜] H Y),
      (∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), D (f ≫ g) = (D g).comp (D f)) →
      ∀ {X Y : TopCat.{u}} (f g : X ⟶ Y), D f = D g) := by
  sorry

end OMA.S_mo_453654
