import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2
import Mathlib

theorem block_not_sub (S : Finset ℕ) (hfree : (S : Set ℕ).IsAPOfLengthFree 4) (k : ℕ) :
    ¬ (Finset.Icc (4 * k + 1) (4 * k + 4) ⊆ S) := by
  intro hsub
  have h4 := hfree ((Finset.Icc (4 * k + 1) (4 * k + 4) : Finset ℕ) : Set ℕ)
    (by exact_mod_cast hsub) ⟨4 * k + 1, 1, ?_, ?_⟩
  · norm_num at h4
  · simp [ENat.card_eq_coe_natCard, Set.ncard_eq_toFinset_card']
  · ext x
    simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x - (4 * k + 1), ?_, ?_⟩
      · have : x - (4 * k + 1) < 4 := by omega
        exact_mod_cast this
      · simp; omega
    · rintro ⟨n, hn, rfl⟩
      have : n < 4 := by exact_mod_cast hn
      simp; omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H2 := by
  intro N S hsub hfree
  classical
  have key : ∀ a ∈ S.image (fun x => (x - 1) / 4),
      (S.filter (fun x => (x - 1) / 4 = a)).card ≤ 3 := by
    intro a _
    by_contra hlt
    have hsubset : S.filter (fun x => (x - 1) / 4 = a) ⊆ Finset.Icc (4 * a + 1) (4 * a + 4) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have := hx.2
      have := Finset.mem_Icc.mp (hsub hx.1)
      rw [Finset.mem_Icc]; omega
    have hcard : (Finset.Icc (4 * a + 1) (4 * a + 4)).card = 4 := by simp
    have heq := Finset.eq_of_subset_of_card_le hsubset (by rw [hcard]; omega)
    apply block_not_sub S hfree a
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_filter.mp hx).1
  have h1 := Finset.card_le_mul_card_image S 3 key
  have h2 : (S.image (fun x => (x - 1) / 4)).card ≤ (N + 3) / 4 := by
    have : S.image (fun x => (x - 1) / 4) ⊆ Finset.range ((N + 3) / 4) := by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      have := Finset.mem_Icc.mp (hsub hx)
      rw [Finset.mem_range]; omega
    simpa using Finset.card_le_card this
  have h3 : 4 * ((N + 3) / 4) ≤ N + 3 := Nat.mul_div_le _ _
  nlinarith
