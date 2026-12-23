import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H2_R1
import Mathlib

/-!
# Erdos417.erdos_417.parts.ii.R1.H2.R1.H1

Bridge: for real `x ≥ 1` with `n = ⌊x⌋₊`, `D x` is the image of `[1, n]`, and `V x \ W x` lies in
the finite exceptional set at `n` (values `φ m` with `m ≤ 2n` have `m ≤ 2x`). The ratio is then at
most `1 / (m + 1)` eventually.
-/

open Nat Set Filter
open scoped Topology Classical in
theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H1 := by
  intro h D W V
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN1, hN⟩ := h (m + 1) (by omega)
  refine ⟨N, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := le_trans (by positivity) hx
  have hnN : N ≤ ⌊x⌋₊ := Nat.le_floor hx
  have key := hN ⌊x⌋₊ hnN
  have hD : D x = ↑((Finset.Icc 1 ⌊x⌋₊).image totient) := by
    ext k
    simp only [D, Set.mem_image, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨a, ⟨h1, Nat.le_floor h2⟩, rfl⟩
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨a, ⟨h1, (Nat.le_floor_iff hx0).mp h2⟩, rfl⟩
  have hsub : V x \ W x ⊆ ↑(((Finset.range (⌊x⌋₊ + 1)).filter (fun k => k ∈ range totient)) \
      ((Finset.Icc 1 (2 * ⌊x⌋₊)).image totient)) := by
    intro k hk
    obtain ⟨⟨hr, hkx⟩, hn'⟩ := hk
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hkx), hr⟩, ?_⟩
    rintro ⟨a, ha, rfl⟩
    rw [Finset.mem_Icc] at ha
    apply hn'
    refine ⟨hkx, a, ⟨ha.1, ?_⟩, rfl⟩
    have e1 : (a : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast ha.2
    have e2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    linarith
  have hc1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc1
  rw [hD, Set.ncard_coe_finset]
  generalize ((Finset.range (⌊x⌋₊ + 1)).filter (fun k => k ∈ range totient) \
      (Finset.Icc 1 (2 * ⌊x⌋₊)).image totient).card = A at hc1 key
  have hpos : 0 < ((Finset.Icc 1 ⌊x⌋₊).image totient).card := by
    apply Finset.card_pos.mpr
    exact ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩⟩
  generalize ((Finset.Icc 1 ⌊x⌋₊).image totient).card = C at hpos key
  generalize (V x \ W x).ncard = B at hc1
  have hk' : ((m : ℝ) + 1) * A ≤ C := by exact_mod_cast key
  have hεm : 1 < ε * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith
  have hC : (0 : ℝ) < C := by exact_mod_cast hpos
  have hB : (B : ℝ) ≤ A := by exact_mod_cast hc1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hC]
  rcases Nat.eq_zero_or_pos A with hA | hA
  · subst hA
    simp only [Nat.cast_zero] at hB
    nlinarith
  · have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    nlinarith
