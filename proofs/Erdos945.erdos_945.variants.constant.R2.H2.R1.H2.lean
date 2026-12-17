import OMAReductions.R_Erdos945_erdos_945_variants_constant_R2_H2_R1

-- Step Erdos945.erdos_945.variants.constant.R2.H2.R1.H2
-- Credit: @ryanchard
-- Finite Roth at density 1/16 on a translated interval, from Mathlib's roth_3ap_theorem_nat.

open Finset

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1.H2 := by
  refine ⟨cornersTheoremBound ((1 / 16 : ℝ) / 3), ?_⟩
  intro n k hk s hs hcard
  set A : Finset ℕ := s.image (fun x => x - (n + 1)) with hA
  have hmem : ∀ x ∈ s, n + 1 ≤ x ∧ x ≤ n + 16 * k := by
    intro x hx
    have := hs hx
    rw [Finset.mem_Ioc] at this
    omega
  have hinj : Set.InjOn (fun x => x - (n + 1)) (s : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hmem x hx
    have h2 := hmem y hy
    simp only at hxy
    omega
  have hAcard : A.card = s.card := card_image_of_injOn hinj
  have hAsub : A ⊆ range (16 * k) := by
    intro y hy
    rw [hA, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := hmem x hx
    rw [mem_range]
    omega
  have hG : cornersTheoremBound ((1 / 16 : ℝ) / 3) ≤ 16 * k := by omega
  have hAε : (1 / 16 : ℝ) * ((16 * k : ℕ) : ℝ) ≤ (A.card : ℝ) := by
    rw [hAcard]
    have : (k : ℝ) ≤ s.card := by exact_mod_cast hcard.le
    push_cast
    linarith
  have hnot := roth_3ap_theorem_nat (1 / 16 : ℝ) (by norm_num) hG A hAsub hAε
  rw [ThreeAPFree] at hnot
  push_neg at hnot
  obtain ⟨a, ha, b, hb, c, hc, habc, hab⟩ := hnot
  rw [mem_coe, hA, mem_image] at ha hb hc
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  have h1 := hmem a' ha'
  have h2 := hmem b' hb'
  have h3 := hmem c' hc'
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a', b' - a', by omega, ha', ?_, ?_⟩
    · have : a' + (b' - a') = b' := by omega
      rw [this]; exact hb'
    · have : a' + 2 * (b' - a') = c' := by omega
      rw [this]; exact hc'
  · refine ⟨c', b' - c', by omega, hc', ?_, ?_⟩
    · have : c' + (b' - c') = b' := by omega
      rw [this]; exact hb'
    · have : c' + 2 * (b' - c') = a' := by omega
      rw [this]; exact ha'
