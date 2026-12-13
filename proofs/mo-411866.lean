import OMAStatements.S_mo_411866
import Mathlib

open OMA.S_mo_411866 in
theorem M411866pos (p : ℕ × ℕ) : 0 < weight p := by
  unfold weight
  have h1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := lt_max_of_lt_left h1
  positivity

open OMA.S_mo_411866 in
theorem M411866le (p : ℕ × ℕ) :
    weight p ≤ 1 / ((p.1 : ℝ) + 1) ^ 2 * (1 / ((p.2 : ℝ) + 1) ^ 2) ∧
    weight p ≤ 1 / ((p.1 : ℝ) + 1) ∧ weight p ≤ 1 / ((p.2 : ℝ) + 1) := by
  unfold weight
  have h1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.1; linarith
  have h2 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2; linarith
  set a := (p.1 : ℝ) + 1
  set b := (p.2 : ℝ) + 1
  have hm1 : a ≤ max a b := le_max_left _ _
  have hm2 : b ≤ max a b := le_max_right _ _
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hab : 0 < a ^ 2 * b ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le hab
    nlinarith
  · have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have hmx : 1 ≤ max a b := le_trans h1 hm1
    have e1 : a ^ 2 ≤ a ^ 2 * b ^ 2 := le_mul_of_one_le_right (by positivity) hb2
    have e2 : a ^ 2 * b ^ 2 ≤ a ^ 2 * b ^ 2 * max a b := le_mul_of_one_le_right hab.le hmx
    apply one_div_le_one_div_of_le ha
    linarith
  · have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hb2 : b ≤ b ^ 2 := by nlinarith
    have hmx : 1 ≤ max a b := le_trans h1 hm1
    have e1 : b ^ 2 ≤ a ^ 2 * b ^ 2 := le_mul_of_one_le_left (by positivity) ha2
    have e2 : a ^ 2 * b ^ 2 ≤ a ^ 2 * b ^ 2 * max a b := le_mul_of_one_le_right hab.le hmx
    apply one_div_le_one_div_of_le hb
    linarith

open OMA.S_mo_411866 in
theorem M411866sum : Summable weight := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hg := Summable.mul_of_nonneg hs hs (fun n => by positivity) (fun n => by positivity)
  exact Summable.of_nonneg_of_le (fun p => (M411866pos p).le) (fun p => (M411866le p).1) hg

open OMA.S_mo_411866 in
theorem OMA.solution : type_of% @OMA.S_mo_411866.main := by
  have hw := M411866sum
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hb : ∀ p, ‖a p * weight p‖ ≤ weight p := by
      intro p
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (M411866pos p)]
      have := ha p
      have := M411866pos p
      nlinarith
    have hsa : Summable (fun p => a p * weight p) := Summable.of_norm_bounded hw hb
    have hna : Summable (fun p => ‖a p * weight p‖) :=
      Summable.of_nonneg_of_le (fun p => norm_nonneg _) hb hw
    refine ⟨hsa, fun U => ?_⟩
    unfold tail
    simp only [one_mul]
    rw [← Real.norm_eq_abs]
    exact le_trans (norm_tsum_le_tsum_norm (hna.subtype _))
      (Summable.tsum_le_tsum (fun p => hb p.1) (hna.subtype _) (hw.subtype _))
  · intro U c hc hU V hV
    unfold tail
    simp only [one_mul]
    have eU := hw.sum_add_tsum_subtype_compl U
    have eV := hw.sum_add_tsum_subtype_compl V
    have hsum : ∑ x ∈ V, weight x ≤ ∑ x ∈ U, weight x := by
      rw [← Finset.sum_inter_add_sum_sdiff V U, ← Finset.sum_inter_add_sum_sdiff U V,
        Finset.inter_comm V U]
      have h1 : ∑ x ∈ V \ U, weight x ≤ (V \ U).card • c := by
        apply Finset.sum_le_card_nsmul
        intro x hx
        have hxU : x ∉ U := (Finset.mem_sdiff.1 hx).2
        rw [hU] at hxU
        exact (lt_of_not_ge hxU).le
      have h2 : (U \ V).card • c ≤ ∑ x ∈ U \ V, weight x := by
        apply Finset.card_nsmul_le_sum
        intro x hx
        exact (hU x).1 (Finset.mem_sdiff.1 hx).1
      have hcard : (V \ U).card ≤ (U \ V).card := by
        have a1 := Finset.card_sdiff_add_card_inter V U
        have a2 := Finset.card_sdiff_add_card_inter U V
        rw [Finset.inter_comm U V] at a2
        omega
      have h3 : (V \ U).card • c ≤ (U \ V).card • c := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
      linarith
    linarith
  · intro c hc
    classical
    set N := ⌈1 / c⌉₊ + 1
    refine ⟨(Finset.range N ×ˢ Finset.range N).filter (fun p => c ≤ weight p), fun p => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, ?_⟩, h⟩
      · have h1 := le_trans h (M411866le p).2.1
        have hp : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hp] at h1
        have h2 : (p.1 : ℝ) + 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
        have h3 : (p.1 : ℝ) + 1 ≤ ⌈1 / c⌉₊ := le_trans h2 (Nat.le_ceil _)
        have h4 : p.1 + 1 ≤ ⌈1 / c⌉₊ := by exact_mod_cast h3
        omega
      · have h1 := le_trans h (M411866le p).2.2
        have hp : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hp] at h1
        have h2 : (p.2 : ℝ) + 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
        have h3 : (p.2 : ℝ) + 1 ≤ ⌈1 / c⌉₊ := le_trans h2 (Nat.le_ceil _)
        have h4 : p.2 + 1 ≤ ⌈1 / c⌉₊ := by exact_mod_cast h3
        omega
