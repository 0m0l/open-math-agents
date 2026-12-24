import OMAStatements.S_mo_318788

/-!
Credit: @bigdegenenergy

The low-dimensional branch asks for a homeomorphism, without the Kähler or
canonical-bundle hypotheses. The higher-dimensional branch asks only for
Betti number equality, with all the geometric hypotheses retained.
-/

namespace OMA.R_mo_318788_R1

open OMA.S_mo_318788
open AlgebraicTopology CategoryTheory

/-- In complex dimension at most one, fill in the omitted points. -/
def H1 : Prop :=
  ∀ {n m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X n m) (g : Charts Y n l),
    n ≤ 1 → ComplexAtlas e → ComplexAtlas g → Bimeromorphic e g →
    Nonempty (X ≃ₜ Y)

/-- The remaining question in complex dimensions two and higher. -/
def H2 : Prop :=
  ∀ {n m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X n m) (g : Charts Y n l),
    2 ≤ n → ComplexAtlas e → ComplexAtlas g →
    (∃ w, Kahler e w) → (∃ w, Kahler g w) →
    TorsionCanonical e → TorsionCanonical g → Bimeromorphic e g →
    ∀ k : ℕ, betti X k = betti Y k

section Combination

private theorem betti_eq_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (k : ℕ) : betti X k = betti Y k := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
  exact (H.mapIso (TopCat.isoOfHomeo h)).toLinearEquiv.finrank_eq

end Combination

theorem main : H1 → H2 → type_of% @OMA.S_mo_318788.main := by
  intro h1 h2 n m X tX Y tY l sX sY cX cY e g he hg we wg ce cg b k
  by_cases hn : n ≤ 1
  · obtain ⟨h⟩ := h1 e g hn he hg b
    exact betti_eq_of_homeomorph h k
  · exact h2 e g (by omega) he hg we wg ce cg b k

end OMA.R_mo_318788_R1
