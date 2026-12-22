import OMAStatements.S_mo_280366

open OMA.S_mo_280366
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280366.main) := by
  intro h
  let T : ℕ ≃ᵐ ℕ := MeasurableEquiv.refl ℕ
  have hT : Ergodic T (Measure.dirac 0) := by
    constructor
    · change MeasurePreserving (id : ℕ → ℕ) _ _
      exact MeasurePreserving.id _
    · constructor
      intro s hs hi
      simp only [ae_dirac_eq] 
      exact?
  obtain ⟨k, X, hX, hs, ν, φ, hν, hmp, hc, hsurj, hf, heq, hm⟩ :=
    h ℕ (Measure.dirac 0) T hT
  have hK : IsCompact X := hX.isCompact
  let : CompactSpace X := isCompact_iff_compactSpace.mp hK
  have hu : IsCompact (Set.univ : Set ℕ) := by
    rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
    exact isCompact_univ.image hc
  have hfin : (Set.univ : Set ℕ).Finite := hu.finite (by exact?)
  exact Set.infinite_univ hfin
