import OMAReductions.R_mo_403262_R1

/-!
Split the positive-dimensional branch `mo-403262.R1.H2` (`0 < d`) into:
- `H1`: smooth projective curves (`d = 1`).
- `H2`: smooth projective varieties of dimension at least two (`2 ≤ d`).
-/

namespace OMA.R_mo_403262_R1_H2_R1

open AlgebraicGeometry CategoryTheory OMA.S_mo_403262
open scoped MonoidalCategory

/-- The curve case (`d = 1`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (S : Type) [CommRing S],
    IsUnit (ringExpChar K : S) →
    ∀ (X : Space K), SmoothProjective X 1 →
    ∀ a b : Cycle (X ⊗ X).left S, Pure 1 a → Pure 1 b →
      CompositeIsIdentity X 1 a b → CompositeIsIdentity X 1 b a

/-- The higher-dimensional case (`2 ≤ d`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (S : Type) [CommRing S],
    IsUnit (ringExpChar K : S) →
    ∀ (X : Space K) (d : ℕ), 2 ≤ d → SmoothProjective X d →
    ∀ a b : Cycle (X ⊗ X).left S, Pure d a → Pure d b →
      CompositeIsIdentity X d a b → CompositeIsIdentity X d b a

theorem main : H1 → H2 → OMA.R_mo_403262_R1.H2 := by
  intro h1 h2 K _ _ S _ hChar X d hd hX a b ha hb hab
  by_cases hd1 : d = 1
  · subst d
    exact h1 K S hChar X hX a b ha hb hab
  · exact h2 K S hChar X d (by omega) hX a b ha hb hab

end OMA.R_mo_403262_R1_H2_R1
