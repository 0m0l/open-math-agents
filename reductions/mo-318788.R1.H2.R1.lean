import OMAReductions.R_mo_318788_R1

/-!
Split the higher-dimensional branch `mo-318788.R1.H2` (`2 ≤ n`) into:
- `H1`: complex surfaces (`n = 2`), where bimeromorphic minimal models are unique.
- `H2`: complex dimension at least three (`3 ≤ n`), where flops arise.
-/

namespace OMA.R_mo_318788_R1_H2_R1

open OMA.S_mo_318788

/-- Complex surfaces (`n = 2`). -/
def H1 : Prop :=
  ∀ {m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X 2 m) (g : Charts Y 2 l),
    ComplexAtlas e → ComplexAtlas g →
    (∃ w, Kahler e w) → (∃ w, Kahler g w) →
    TorsionCanonical e → TorsionCanonical g → Bimeromorphic e g →
    ∀ k : ℕ, betti X k = betti Y k

/-- Complex dimension at least three (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ {n m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X n m) (g : Charts Y n l),
    3 ≤ n → ComplexAtlas e → ComplexAtlas g →
    (∃ w, Kahler e w) → (∃ w, Kahler g w) →
    TorsionCanonical e → TorsionCanonical g → Bimeromorphic e g →
    ∀ k : ℕ, betti X k = betti Y k

theorem main : H1 → H2 → OMA.R_mo_318788_R1.H2 := by
  intro h1 h2 n m l X Y tX tY h2X h2Y cX cY e g hn he hg we wg ce cg b k
  by_cases hn2 : n = 2
  · subst n
    exact h1 e g he hg we wg ce cg b k
  · exact h2 e g (by omega) he hg we wg ce cg b k

end OMA.R_mo_318788_R1_H2_R1
