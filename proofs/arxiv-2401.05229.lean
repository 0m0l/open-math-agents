import OMAStatements.S_arxiv_2401_05229
import Mathlib

open OMA.S_arxiv_2401_05229

theorem P2401.der_le (G : Type) [Group G] (n : ℕ) :
    derivedSeries G n ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono ih le_top

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := by
  intro π _ O _ hex
  obtain ⟨j, hj⟩ := hex
  have hn1 : (⊤ : Subgroup (OAb π O)).lowerCentralSeries (max j 1) = ⊥ :=
    le_bot_iff.mp (hj ▸ Subgroup.lowerCentralSeries_antitone _ (le_max_left j 1))
  have hmem : nilClass (OAb π O) ∈
      {j : ℕ | 1 ≤ j ∧ (⊤ : Subgroup (OAb π O)).lowerCentralSeries j = ⊥} :=
    Nat.sInf_mem ⟨max j 1, le_max_right _ _, hn1⟩
  obtain ⟨hn, hbot⟩ := hmem
  constructor
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    have hmap : ((⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O))).map
        (QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1)) =
        (⊤ : Subgroup (OAb π O)).lowerCentralSeries (nilClass (OAb π O)) := by
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have hker : (⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O)) ≤ O := by
      intro x hx
      have h1 : QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1) x ∈
          (⊤ : Subgroup (OAb π O)).lowerCentralSeries (nilClass (OAb π O)) :=
        hmap ▸ Subgroup.mem_map_of_mem _ hx
      rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
      exact h1.1
    rw [Subgroup.lowerCentralSeries_succ]
    exact inf_le_right.trans (Subgroup.commutator_mono hker le_rfl)
  · exact Nat.sInf_le ⟨hn, le_bot_iff.mp (hbot ▸ P2401.der_le _ _)⟩
