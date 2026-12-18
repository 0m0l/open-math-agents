import OMAStatements.S_arxiv_1904_00702
import Mathlib

open Polynomial

theorem OMA.X1904.card_deriv (G : ℂ[X]) (h0 : G.coeff 0 ≠ 0) :
    (derivative G).support.card < G.support.card := by
  have hsub : (derivative G).support ⊆ ((G.support).erase 0).image (fun m => m - 1) := by
    intro m hm
    rw [mem_support_iff, coeff_derivative] at hm
    rw [Finset.mem_image]
    exact ⟨m + 1, Finset.mem_erase.2 ⟨by omega, mem_support_iff.2 (left_ne_zero_of_mul hm)⟩,
      by omega⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ < _ := Finset.card_erase_lt_of_mem (mem_support_iff.2 h0)

theorem OMA.X1904.card_mul (G : ℂ[X]) (n : ℕ) : G.support.card ≤ (X ^ n * G).support.card := by
  apply Finset.card_le_card_of_injOn (fun m => m + n)
  · intro a ha
    simp only [Finset.mem_coe, mem_support_iff] at ha ⊢
    rw [coeff_X_pow_mul]; exact ha
  · intro a _ b _ h
    simp only at h; omega

theorem OMA.X1904.key : ∀ k (F : ℂ[X]) (z : ℂ), F ≠ 0 → z ≠ 0 → F.support.card ≤ k →
    F.rootMultiplicity z ≤ k - 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro F z hF hz hk
  obtain ⟨G, hFG, hG⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF 0
  simp only [map_zero, sub_zero] at hFG hG
  rw [X_dvd_iff] at hG
  have hG0 : G ≠ 0 := by rintro rfl; simp at hG
  have hcard : G.support.card ≤ k := by
    refine le_trans ?_ hk
    rw [hFG]; exact OMA.X1904.card_mul G _
  have hmult : F.rootMultiplicity z = G.rootMultiplicity z := by
    rw [hFG, rootMultiplicity_mul (hFG ▸ hF), rootMultiplicity_eq_zero (by simp [hz]), zero_add]
  rw [hmult]
  by_cases hr : G.IsRoot z
  · have hd : derivative G ≠ 0 := by
      intro hd
      rw [derivative_eq_zero] at hd
      rw [eq_C_of_natDegree_eq_zero hd] at hr
      simp [IsRoot] at hr
      exact hG hr
    have h1 := derivative_rootMultiplicity_of_root hr
    have hlt := OMA.X1904.card_deriv G hG
    have h2 := ih _ (lt_of_lt_of_le hlt hcard) (derivative G) z hd hz le_rfl
    have h3 : 0 < G.rootMultiplicity z := (rootMultiplicity_pos hG0).2 hr
    have h4 : 0 < (derivative G).support.card := Finset.card_pos.2 (support_nonempty.2 hd)
    omega
  · rw [rootMultiplicity_eq_zero hr]; omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := by
  intro F z hF hz _
  exact OMA.X1904.key _ F z hF hz le_rfl
