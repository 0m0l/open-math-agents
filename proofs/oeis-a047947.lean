import OMAStatements.S_oeis_a047947

open OMA.S_oeis_a047947 Finset

namespace AdmissibleWidths

lemma finite_widths (n : ℕ) : (widthsWithMaximum n).Finite := by
  classical
  let d := (n + 1).factorial
  let offsets := (range (n + 1)).image (fun i => i * d)
  have hd : 0 < d := Nat.factorial_pos _
  have hc : offsets.card = n + 1 := by
    rw [show offsets = _ from rfl, card_image_of_injective]
    · simp
    · exact fun i j h => Nat.eq_of_mul_eq_mul_right hd h
  have hadm : IsAdmissible offsets := by
    intro p hp
    by_cases h : p ≤ n + 1
    · refine ⟨1, hp.one_lt, ?_⟩
      intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      have hdiv : p ∣ i * d := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) i
      simp [Nat.mod_eq_zero_of_dvd hdiv]
    · let residues := offsets.image (fun a => a % p)
      have small : residues.card < p := (card_image_le.trans_eq hc).trans_lt (by omega)
      obtain ⟨r, hr, hmiss⟩ : ∃ r ∈ range p, r ∉ residues := by
        by_contra! hall
        have := card_le_card (show range p ⊆ residues from hall)
        simp at this
        omega
      exact ⟨r, mem_range.mp hr, fun a ha heq => hmiss (heq ▸ mem_image_of_mem _ ha)⟩
  apply (Set.finite_le_nat (n * d)).subset
  intro k hk
  change k ≤ n * d
  obtain ⟨_, heq⟩ := hk
  by_contra! hlarge
  have hsub : offsets ⊆ range k := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr ((Nat.mul_le_mul_right d (Nat.le_of_lt_succ (mem_range.mp hi))).trans_lt hlarge)
  have hzero : 0 ∈ offsets := mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have hwidth : offsets.card ≤ widthMaximum k :=
    Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hsub, hzero, hadm⟩)
  omega

end AdmissibleWidths

theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  classical
  refine ⟨fun n => (AdmissibleWidths.finite_widths n.val).toFinset.card,
    fun n => ⟨_, rfl⟩, ?_⟩
  intro a ha
  funext n
  exact (ha n).choose_spec
