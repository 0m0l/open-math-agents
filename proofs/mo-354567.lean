import OMAStatements.S_mo_354567

open OMA.S_mo_354567

namespace OMA.P_mo_354567

lemma le_atTop (U : Ultrafilter ℕ) (hU : ∀ s : Finset ℕ, (s : Set ℕ) ∉ (U : Filter ℕ)) :
    (U : Filter ℕ) ≤ Filter.atTop := by
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  obtain ⟨N, hN⟩ := hs
  have h1 : ((Finset.range N : Finset ℕ) : Set ℕ)ᶜ ∈ (U : Filter ℕ) :=
    Ultrafilter.compl_mem_iff_notMem.mpr (hU _)
  refine Filter.mem_of_superset h1 ?_
  intro n hn
  apply hN
  simp only [Set.mem_compl_iff, Finset.coe_range, Set.mem_Iio, not_lt] at hn
  exact hn

end OMA.P_mo_354567

theorem OMA.solution : type_of% @OMA.S_mo_354567.main := by
  intro U hU
  have hle := OMA.P_mo_354567.le_atTop U hU
  constructor
  · apply csInf_le_csInf'
    · exact ⟨_, Set.univ, fun g => ⟨g, Set.mem_univ _, Filter.EventuallyLE.refl _ _⟩, rfl⟩
    · rintro c ⟨F, hF, rfl⟩
      refine ⟨F, ?_, rfl⟩
      intro g
      obtain ⟨f, hf, hgf⟩ := hF (fun n => g n + 1)
      refine ⟨f, hf, ?_⟩
      intro hfg
      have h2 : f ≤ᶠ[(U : Filter ℕ)] g := hle hfg
      have h3 : ∀ᶠ n in (U : Filter ℕ), False := by
        filter_upwards [h2, hgf] with n h2n hgn
        omega
      exact (Filter.eventually_false_iff_eq_bot.mp h3 ▸ U.neBot).ne rfl
  · apply csInf_le_csInf'
    · exact ⟨_, Set.univ, fun g => ⟨g, Set.mem_univ _, Filter.EventuallyLE.refl _ _⟩, rfl⟩
    · rintro c ⟨F, hF, rfl⟩
      refine ⟨F, ?_, rfl⟩
      intro g
      obtain ⟨f, hf, hgf⟩ := hF g
      exact ⟨f, hf, hle hgf⟩
