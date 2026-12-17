import OMAStatements.S_arxiv_2401_05229
import Mathlib
open OMA.S_arxiv_2401_05229

private lemma der_le (G : Type) [Group G] (i : ℕ) : derivedSeries G i ≤ (⊤ : Subgroup G).lowerCentralSeries i := by
  induction i with
  | zero => exact le_top
  | succ i ih => exact Subgroup.commutator_mono ih le_top

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := by
  intro P _ O _ h
  let G := OAb P O
  obtain ⟨j,hj⟩ := h
  have hne : Set.Nonempty {i : ℕ | 1 ≤ i ∧ (⊤ : Subgroup G).lowerCentralSeries i = ⊥} := by
    refine ⟨j+1, by omega, ?_⟩
    change ⁅(⊤ : Subgroup G).lowerCentralSeries j, ⊤⁆ = ⊥
    rw [show (⊤ : Subgroup G).lowerCentralSeries j = ⊥ from hj]
    simp
  let n := nilClass G
  have hn : 1 ≤ n ∧ (⊤ : Subgroup G).lowerCentralSeries n = ⊥ := Nat.sInf_mem hne
  constructor
  · apply Nat.sInf_le
    refine ⟨by omega, le_trans inf_le_right (Subgroup.commutator_mono ?_ le_rfl)⟩
    let K := O ⊓ (⊤ : Subgroup P).lowerCentralSeries 1
    let f := QuotientGroup.mk' K
    have hm : ((⊤ : Subgroup P).lowerCentralSeries n).map f = ⊥ := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K)]
      exact hn.2
    have hk := Subgroup.map_le_iff_le_comap.mp hm.le
    exact le_trans hk (show (⊥ : Subgroup G).comap f ≤ O by rw [MonoidHom.comap_bot, show f.ker = K from QuotientGroup.ker_mk' K]; exact inf_le_left)
  · apply Nat.sInf_le
    exact ⟨hn.1, le_antisymm ((der_le G n).trans hn.2.le) bot_le⟩
