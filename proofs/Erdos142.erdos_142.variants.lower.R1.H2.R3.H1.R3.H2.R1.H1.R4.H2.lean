import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4

/-! Test proof of the sparse-progression packing bound. -/

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4_H2

open scoped Classical

private lemma od_r_le {k n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k n := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k n
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4.H2
  intro m S hS hP
  classical
  set P := (Finset.range ((3 ^ m) + 1) ×ˢ Finset.Icc 1 (3 ^ m)).filter
    (fun p => ∀ i : ℕ, i < 4 → p.1 + i * p.2 ∈ S) with hPdef
  have hc1 : S.card ≤ (S \ P.image Prod.fst).card + (P.image Prod.fst).card := by
    first
    | exact Finset.card_le_card_sdiff_add_card
    | (rw [Finset.card_sdiff_add_card]; exact Finset.card_le_card Finset.subset_union_left)
  have hc2 : (P.image Prod.fst).card ≤ P.card := Finset.card_image_le
  have hfree : (((S \ P.image Prod.fst : Finset ℕ)) : Set ℕ).IsAPOfLengthFree (4 : ℕ∞) := by
    intro t ht hap
    exfalso
    obtain ⟨a, d, hc, heq⟩ := hap
    have hmem : ∀ n : ℕ, n < 4 → a + n • d ∈ t := by
      intro n hn
      rw [heq]
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    have hd : d ≠ 0 := by
      rintro rfl
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, smul_zero, add_zero]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by norm_num, rfl⟩
      rw [ht1] at hc
      change Set.encard _ = _ at hc
      rw [Set.encard_singleton] at hc
      have : (1 : ℕ) = 4 := by exact_mod_cast hc
      omega
    have hall : ∀ n : ℕ, n < 4 → a + n * d ∈ S \ P.image Prod.fst := by
      intro n hn
      have := ht (hmem n hn)
      rw [smul_eq_mul] at this
      exact Finset.mem_coe.mp this
    have m0 := Finset.mem_sdiff.mp (hall 0 (by norm_num))
    have m1 := Finset.mem_sdiff.mp (hall 1 (by norm_num))
    simp only [zero_mul, add_zero, one_mul] at m0 m1
    apply m0.2
    refine Finset.mem_image.mpr ⟨(a, d), ?_, rfl⟩
    have ha := Finset.mem_Icc.mp (hS m0.1)
    have ha2 := Finset.mem_Icc.mp (hS m1.1)
    simp only [hPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨⟨by omega, ⟨by omega, by omega⟩⟩, fun i hi => (Finset.mem_sdiff.mp (hall i hi)).1⟩
  have hr := od_r_le (Finset.sdiff_subset.trans hS) hfree
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = Erdos142.r 4 (3 ^ m) := ⟨_, rfl⟩
  rw [← hR] at hr ⊢
  omega

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4.H2 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4_H2.leaf
