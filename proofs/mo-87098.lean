import OMAStatements.S_mo_87098

open OMA.S_mo_87098
open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_87098.main := by
  intro Ω _ μ _ X hm hlaw hc
  have hn (n : ℕ) : ∀ᵐ ω ∂μ, X ω ((n : ℝ) + 1) ≠ 0 := by
    have ht : 0 < (n : ℝ) + 1 := by positivity
    have h := hlaw _ ht
    have hz : limitingLaw ({0} : Set ℝ) = 0 := by simp [limitingLaw]
    rw [ae_iff]
    have ha := congrArg (fun m : Measure ℝ => m ({0} : Set ℝ)) h
    rw [Measure.map_apply (hm _ ht) (measurableSet_singleton 0), hz] at ha
    simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using ha
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, X ω ((n : ℝ) + 1) ≠ 0 :=
    ae_all_iff.mpr hn
  have he : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hc, hall] with ω hcompact hnonzero
    obtain ⟨B, hB⟩ := hcompact.2.bddAbove
    obtain ⟨n, hnB⟩ := exists_nat_gt B
    have hs : (n : ℝ) + 1 ∈ tsupport (X ω) :=
      subset_tsupport _ (hnonzero n)
    have hb := hB hs
    linarith
  exact he.exists.elim fun _ h => h
