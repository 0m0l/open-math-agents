import OMAReductions.R_mo_231303_R1

/-!
Split `mo-231303.R1.H2` into:
- `H1`: dimension at most two (`n ≤ 2`).
- `H2`: dimension at least three (`3 ≤ n`).
-/

namespace OMA.R_mo_231303_R1_H2_R1

open OMA.S_mo_231303

/-- Curves and surfaces (`n ≤ 2`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] (A : Atlas n X), n ≤ 2 → IsAtlas A → NefAnticanonical A →
    (¬ ∃ e : ℕ, 0 < e ∧ ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      Anti A e i j x = 1) →
    (∃ m : ℕ, 0 < m ∧ ∃ s, SectionOf A (Anti A m) s ∧ ∃ x, s x x ≠ 0) ∧
    (∃ m : ℕ, 0 < m ∧ ∃ (B : Atlas n X) (L : Transition X) (h : X → X → ℂ),
      IsAtlas B ∧ Compatible A B ∧ Compatible B A ∧ Ample B L ∧
      SectionOf B L h ∧ (∃ x, h x x ≠ 0) ∧ EffectiveOn B m h)

/-- Dimension at least three (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] (A : Atlas n X), 3 ≤ n → IsAtlas A → NefAnticanonical A →
    (¬ ∃ e : ℕ, 0 < e ∧ ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      Anti A e i j x = 1) →
    (∃ m : ℕ, 0 < m ∧ ∃ s, SectionOf A (Anti A m) s ∧ ∃ x, s x x ≠ 0) ∧
    (∃ m : ℕ, 0 < m ∧ ∃ (B : Atlas n X) (L : Transition X) (h : X → X → ℂ),
      IsAtlas B ∧ Compatible A B ∧ Compatible B A ∧ Ample B L ∧
      SectionOf B L h ∧ (∃ x, h x x ≠ 0) ∧ EffectiveOn B m h)

theorem main : H1 → H2 → OMA.R_mo_231303_R1.H2 := by
  intro h1 h2 n X _ _ _ _ A hA hnef hne
  by_cases hn2 : n ≤ 2
  · exact h1 n X A hn2 hA hnef hne
  · exact h2 n X A (by omega) hA hnef hne

end OMA.R_mo_231303_R1_H2_R1
