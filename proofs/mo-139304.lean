import OMAStatements.S_mo_139304
import Mathlib

/-!
The matching graph has Cheeger constant 0 (a matched pair has no outgoing edge), and the complete
graph on 2m vertices has Cheeger constant m/(2m-1): a set of k vertices with k ≤ m has ratio
(2m-k)/(2m-1) ≥ m/(2m-1), with equality for k = m. The two averages then follow by algebra.
-/

open OMA.S_mo_139304 in
theorem OMA.solution : type_of% @OMA.S_mo_139304.main := by
  intro m hm _ _ _ c
  have hcard : (Finset.univ : Finset (V m)).card = 2 * m := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  have hbdd : ∀ g : V m → Finset (V m), BddBelow {x : ℝ | ∃ s, 0 < vol g s ∧
      2 * vol g s ≤ vol g Finset.univ ∧ x = (cut g s : ℝ) / vol g s} := by
    intro g
    refine ⟨0, ?_⟩
    rintro x ⟨s, -, -, rfl⟩
    positivity
  have hM : h (matching m) = 0 := by
    have hvol : ∀ s, vol (matching m) s = s.card := by
      intro s
      simp [vol, matching]
    let i0 : Fin m := ⟨0, by omega⟩
    have hne : ((i0, false) : V m) ≠ (i0, true) := by simp
    have hpair := Finset.card_pair hne
    have hcut : cut (matching m) {(i0, false), (i0, true)} = 0 := by
      unfold cut
      apply Finset.sum_eq_zero
      intro v hv
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, matching,
        Finset.singleton_subset_iff]
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
    have hmem : (0 : ℝ) ∈ {x : ℝ | ∃ s, 0 < vol (matching m) s ∧
        2 * vol (matching m) s ≤ vol (matching m) Finset.univ ∧
        x = (cut (matching m) s : ℝ) / vol (matching m) s} := by
      refine ⟨{(i0, false), (i0, true)}, ?_, ?_, ?_⟩
      · rw [hvol]
        omega
      · simp only [hvol, hcard]
        omega
      · rw [hcut]
        simp
    unfold h
    refine le_antisymm (csInf_le (hbdd _) hmem) (le_csInf ⟨0, hmem⟩ ?_)
    rintro x ⟨s, -, -, rfl⟩
    positivity
  have hpos : 0 < 2 * m - 1 := by omega
  have hB : 1 ≤ 2 * m := by omega
  have hposR : (0 : ℝ) < 2 * m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcc : ∀ v : V m, (complete m v).card = 2 * m - 1 := by
    intro v
    rw [complete, Finset.card_erase_of_mem (Finset.mem_univ v), hcard]
  have hvolC : ∀ s : Finset (V m), vol (complete m) s = s.card * (2 * m - 1) := by
    intro s
    unfold vol
    rw [Finset.sum_congr rfl (fun v _ => hcc v), Finset.sum_const, smul_eq_mul]
  have hcutC : ∀ s : Finset (V m), cut (complete m) s = s.card * (2 * m - s.card) := by
    intro s
    unfold cut
    have key : ∀ v ∈ s, (complete m v \ s).card = 2 * m - s.card := by
      intro v hv
      have hsd : complete m v \ s = Finset.univ \ s := by
        ext x
        rw [Finset.mem_sdiff, Finset.mem_sdiff, complete, Finset.mem_erase]
        exact ⟨fun hx => ⟨Finset.mem_univ x, hx.2⟩,
          fun hx => ⟨⟨fun hxv => hx.2 (by rw [hxv]; exact hv), Finset.mem_univ x⟩, hx.2⟩⟩
      rw [hsd, Finset.card_sdiff_of_subset (Finset.subset_univ s), hcard]
    rw [Finset.sum_congr rfl key, Finset.sum_const, smul_eq_mul]
  have hC : h (complete m) = (m : ℝ) / (2 * m - 1) := by
    let s1 : Finset (V m) := Finset.univ.image (fun i : Fin m => (i, true))
    have hs1 : s1.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.ext_iff.mp hab).1),
        Finset.card_univ, Fintype.card_fin]
    have hmem : (m : ℝ) / (2 * m - 1) ∈ {x : ℝ | ∃ s, 0 < vol (complete m) s ∧
        2 * vol (complete m) s ≤ vol (complete m) Finset.univ ∧
        x = (cut (complete m) s : ℝ) / vol (complete m) s} := by
      refine ⟨s1, ?_, ?_, ?_⟩
      · rw [hvolC, hs1]
        exact Nat.mul_pos (by omega) hpos
      · rw [hvolC, hvolC, hs1, hcard, mul_assoc]
      · rw [hcutC, hvolC, hs1, show 2 * m - m = m by omega]
        push_cast [Nat.cast_sub hB]
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        rw [div_eq_div_iff hposR.ne' (mul_pos hm0 hposR).ne']
        ring
    unfold h
    refine le_antisymm (csInf_le (hbdd _) hmem) (le_csInf ⟨_, hmem⟩ ?_)
    rintro x ⟨s, h1, h2, rfl⟩
    rw [hvolC] at h1 h2
    rw [hvolC, hcard] at h2
    rw [hcutC, hvolC]
    have hk0 : 0 < s.card := Nat.pos_of_ne_zero fun hk => by
      rw [hk, zero_mul] at h1
      exact lt_irrefl 0 h1
    have hkm : s.card ≤ m := by
      rw [← mul_assoc] at h2
      have := le_of_mul_le_mul_right h2 hpos
      omega
    have hk2 : s.card ≤ 2 * m := by omega
    push_cast [Nat.cast_sub hB, Nat.cast_sub hk2]
    have hk0R : (0 : ℝ) < s.card := by exact_mod_cast hk0
    have hkmR : (s.card : ℝ) ≤ m := by exact_mod_cast hkm
    rw [div_le_div_iff₀ hposR (mul_pos hk0R hposR)]
    nlinarith [mul_nonneg (mul_nonneg hk0R.le hposR.le) (sub_nonneg.mpr hkmR)]
  refine ⟨?_, ?_⟩
  · simp only [avg, hM, hC, c]
    ring
  · simp only [avg, hM, hC, c]
    ring
