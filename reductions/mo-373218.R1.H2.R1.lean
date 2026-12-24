import OMAReductions.R_mo_373218_R1

/-!
Split `mo-373218.R1.H2` into:
- `H1`: Fano curves (`n = 1`) lacking an affine chart covering the complement of a point.
- `H2`: dimensions other than one (`n ≠ 1`).
-/

namespace OMA.R_mo_373218_R1_H2_R1

open OMA.S_mo_373218 (Atlas Fano SmoothMap)

/-- Dimension one (`n = 1`) without a full affine chart on both atlases. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A B : Atlas 1 X),
    Fano A → Fano B →
    ¬ ((∃ i p : X, (A i).source = ({p} : Set X)ᶜ ∧ (A i).target = Set.univ) ∧
       (∃ j q : X, (B j).source = ({q} : Set X)ᶜ ∧ (B j).target = Set.univ)) →
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm

/-- Dimensions other than one (`n ≠ 1`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A B : Atlas n X),
    n ≠ 1 → Fano A → Fano B →
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm

theorem main : H1 → H2 → OMA.R_mo_373218_R1.H2 := by
  intro h1 h2 n X _ _ _ _ A B hA hB hnot
  by_cases hn1 : n = 1
  · subst n
    apply h1 X A B hA hB
    intro hc
    exact hnot ⟨rfl, hc⟩
  · exact h2 n X A B hn1 hA hB

end OMA.R_mo_373218_R1_H2_R1
