import OMAReductions.R_Erdos101_erdos_101_R22_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R4.H2 := by
  intro P L₄ hx h4
  have hA : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ∀ l1 ∈ L₄, ∀ l2 ∈ L₄,
        u.2 = l1.1 * u.1 + l1.2 → v.2 = l1.1 * v.1 + l1.2 →
        u.2 = l2.1 * u.1 + l2.2 → v.2 = l2.1 * v.1 + l2.2 → l1 = l2 := by
    intro u hu v hv huv l1 _ l2 _ h1 h2 h3 h4'
    have hne : u.1 - v.1 ≠ 0 := sub_ne_zero.2 (hx u hu v hv huv)
    have ha : l1.1 = l2.1 := by
      apply mul_right_cancel₀ hne
      linarith
    have hb : l1.2 = l2.2 := by
      rw [ha] at h1; linarith
    exact Prod.ext ha hb
  refine ⟨hA, fun u hu => ?_⟩
  set F := L₄.filter (fun l => u.2 = l.1 * u.1 + l.2) with hF
  set A : ℝ × ℝ → Finset (ℝ × ℝ) := fun l => (P.filter (fun w => w.2 = l.1 * w.1 + l.2)).erase u
    with hAdef
  have hcard : ∀ l ∈ F, (A l).card = 3 := by
    intro l hl
    rw [Finset.mem_filter] at hl
    have hmem : u ∈ P.filter (fun w => w.2 = l.1 * w.1 + l.2) := Finset.mem_filter.2 ⟨hu, hl.2⟩
    rw [hAdef]
    simp only
    rw [Finset.card_erase_of_mem hmem, h4 l hl.1]
  have hdisj : ∀ l ∈ F, ∀ l' ∈ F, l ≠ l' → Disjoint (A l) (A l') := by
    intro l hl l' hl' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [hAdef, Finset.mem_erase, Finset.mem_filter] at hv hv'
    rw [Finset.mem_filter] at hl hl'
    exact hne (hA u hu v hv.2.1 (Ne.symm hv.1) l hl.1 l' hl'.1 hl.2 hv.2.2 hl'.2 hv'.2.2)
  have hsub : F.biUnion A ⊆ P.erase u := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨l, _, hv⟩ := hv
    simp only [hAdef, Finset.mem_erase, Finset.mem_filter] at hv
    exact Finset.mem_erase.2 ⟨hv.1, hv.2.1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hu] at h1
  linarith
