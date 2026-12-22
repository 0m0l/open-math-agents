import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1
import Mathlib

/-!
# Erdos417.erdos_417.parts.ii.R1.H3.R1.H1

Bridge: at integer points `x = n` the real sets `D x`, `W x` and the window `x / 2 < k` are exactly
the finite sets of the hypothesis, so the ratio is at least `1 / M` at arbitrarily large `x`.
-/

open Nat Set Filter
open scoped Topology Classical in
theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1 := by
  intro h D W
  obtain ⟨M, hM1, hM⟩ := h
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM1
  refine ⟨1 / (M : ℝ), by positivity, ?_⟩
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨n, hn, hn1, hc⟩ := hM ⌈a⌉₊
  refine ⟨n, le_trans (Nat.le_ceil a) (by exact_mod_cast hn), ?_⟩
  have memD : ∀ y : ℕ, ∀ k, k ∈ D (y : ℝ) ↔ k ∈ (Finset.Icc 1 y).image totient := by
    intro y k
    simp only [D, Set.mem_image, Set.mem_setOf_eq, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨b, ⟨h1, h2⟩, h3⟩
      exact ⟨b, ⟨h1, by exact_mod_cast h2⟩, h3⟩
    · rintro ⟨b, ⟨h1, h2⟩, h3⟩
      exact ⟨b, ⟨h1, by exact_mod_cast h2⟩, h3⟩
  have e2 : (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have hset : ((W (n : ℝ) \ D n) ∩ {k : ℕ | (n : ℝ) / 2 < k}) =
      ↑((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)) := by
    ext k
    have m1 := memD n k
    have m2 := memD (2 * n) k
    rw [← e2] at m2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, ← m1, ← m2]
    show ((((k : ℝ) ≤ n ∧ k ∈ D (2 * (n : ℝ))) ∧ k ∉ D n) ∧ (n : ℝ) / 2 < k) ↔ _
    constructor
    · rintro ⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩
      refine ⟨⟨hk2, hk3⟩, ?_, by exact_mod_cast hk1⟩
      have : (n : ℝ) < 2 * k := by linarith
      exact_mod_cast this
    · rintro ⟨⟨hk2, hk3⟩, hk4, hk1⟩
      refine ⟨⟨⟨by exact_mod_cast hk1, hk2⟩, hk3⟩, ?_⟩
      have : (n : ℝ) < 2 * k := by exact_mod_cast hk4
      linarith
  have hD : D (n : ℝ) = ↑((Finset.Icc 1 n).image totient) := by
    ext k
    rw [Finset.mem_coe, memD]
  rw [hset, hD, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hpos : 0 < ((Finset.Icc 1 n).image totient).card := by
    apply Finset.card_pos.mpr
    exact ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩, by simp⟩⟩
  generalize ((Finset.Icc 1 n).image totient).card = C at hpos hc
  generalize ((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)).card = E at hc
  have hC : (0 : ℝ) < C := by exact_mod_cast hpos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hc' : (C : ℝ) ≤ M * E := by exact_mod_cast hc
  rw [div_le_div_iff₀ hM0 hC]
  linarith
