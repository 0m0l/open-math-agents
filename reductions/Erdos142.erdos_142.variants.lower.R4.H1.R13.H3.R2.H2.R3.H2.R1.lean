import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3
import Mathlib

/-!
# Split prime-cyclic saving (`k ≥ 3`) into Kelley–Meka (`k = 3`) and `k ≥ 4` super-polylogarithmic saving

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3.H2` (saving beyond one
logarithm for `k`-AP-free subsets of `ZMod p`, `k ≥ 3`) to:
1. `H1`: Kelley–Meka integer logarithmic saving `r 3 N ≤ N / (log N) ^ (1 + 1)` eventually.
2. `H2`: Super-polylogarithmic integer extremal saving `r k N ≤ N * exp (-c * (log (log N)) ^ A)`
   (`1 < A`, `0 < c`) for every `k ≥ 4`.

In `main`, we lift any `k`-AP-free subset `E ⊆ ZMod p` via `z ↦ z.val + 1` into `Finset.Icc 1 p`
without wraparound to establish `E.card ≤ r k p`, handle `k = 3` directly from `H1` (`C = 1`,
`δ = 1`), and handle `k ≥ 4` by combining `H2` with super-polylogarithmic dominance
`exp (-c * (log (log p)) ^ A) ≤ 1 / (log p) ^ (1 + 1)`.
-/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3_H2_R1

open Erdos142 Filter Real Finset

/-- Kelley–Meka logarithmic saving for `3`-AP-free subsets: `r 3 N ≤ N / (log N) ^ (1 + 1)` eventually. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r 3 N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) + 1)

/-- Super-polylogarithmic density saving for `k`-AP-free subsets (`k ≥ 4`, exponent `A > 1`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

lemma lift_zmod_apFree {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p) {E : Finset (ZMod p)}
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    let S := E.image (fun z : ZMod p => z.val + 1)
    S ⊆ Finset.Icc 1 p ∧ S.card = E.card ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  have : NeZero p := ⟨hp.ne'⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ZMod.val_lt z⟩
  · refine Finset.card_image_of_injective E ?_
    intro x y hxy
    exact ZMod.val_injective p (Nat.succ.inj hxy)
  · rintro ⟨a, d, hd, hmem⟩
    have h0 : a ∈ E.image (fun z : ZMod p => z.val + 1) := by
      simpa using hmem 0 (by omega)
    have h1 : a + d ∈ E.image (fun z : ZMod p => z.val + 1) := by
      simpa using hmem 1 (by omega)
    obtain ⟨z0, _, hz0⟩ := Finset.mem_image.mp h0
    obtain ⟨z1, _, hz1⟩ := Finset.mem_image.mp h1
    have hz0lt : z0.val < p := ZMod.val_lt z0
    have hz1lt : z1.val < p := ZMod.val_lt z1
    have hdp : d < p := by omega
    have hdne : (d : ZMod p) ≠ 0 := by
      intro hdz
      have hval := congrArg ZMod.val hdz
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hval
      omega
    refine hfree ⟨(a : ZMod p) - 1, (d : ZMod p), hdne, fun i hi => ?_⟩
    obtain ⟨zi, hziE, hzieq⟩ := Finset.mem_image.mp (hmem i hi)
    have hcast : (zi : ZMod p) + 1 = (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      have hc := congrArg (fun n : ℕ => (n : ZMod p)) hzieq
      simpa [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] using hc
    have hzieq' : zi = ((a : ZMod p) - 1) + (i : ZMod p) * (d : ZMod p) := by
      calc zi = ((zi : ZMod p) + 1) - 1 := by ring
        _ = ((a : ZMod p) + (i : ZMod p) * (d : ZMod p)) - 1 := by rw [hcast]
        _ = ((a : ZMod p) - 1) + (i : ZMod p) * (d : ZMod p) := by ring
    rwa [← hzieq']

lemma zmod_card_le_r {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p) {E : Finset (ZMod p)}
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Erdos142.r k p := by
  obtain ⟨hSsub, hScard, hSno⟩ := lift_zmod_apFree hk hp hfree
  set S := E.image (fun z : ZMod p => z.val + 1)
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra h
      have he : d = 0 := by omega
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hSno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim
  rw [← hScard]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hSsub, hSfree, rfl⟩
  refine ⟨p, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma exp_superpoly_le_inv_log_sq {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ p : ℕ in Filter.atTop,
      Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤
        1 / Real.log (p : ℝ) ^ ((1 : ℝ) + 1) := by
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hpow : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hA)).comp hll
  filter_upwards [hlog.eventually_ge_atTop 2, hll.eventually_ge_atTop 1,
    hpow.eventually_ge_atTop (2 / c)] with p hlp2 ht1 hpc
  have hlp_pos : 0 < Real.log (p : ℝ) := by linarith
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht_pos : 0 < t := by linarith
  have hmul : 2 ≤ c * t ^ (A - 1) := by
    have := mul_le_mul_of_nonneg_left hpc hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hsplit : t ^ A = t ^ (A - 1) * t := by
    rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
  have h2t : 2 * t ≤ c * t ^ A := by
    calc 2 * t ≤ (c * t ^ (A - 1)) * t := mul_le_mul_of_nonneg_right hmul ht_pos.le
      _ = c * t ^ A := by rw [hsplit]; ring
  rw [Real.rpow_def_of_pos hlp_pos, one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  change -c * t ^ A ≤ -(t * (1 + 1))
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3.H2 := by
  intro h3 hge4 k hk
  rcases eq_or_lt_of_le hk with rfl | hk4
  · refine ⟨1, 1, one_pos, one_pos, ?_⟩
    filter_upwards [h3] with p hp3 hpPrime E hEfree
    have hcard : (E.card : ℝ) ≤ (Erdos142.r 3 p : ℝ) := by
      exact_mod_cast zmod_card_le_r (by omega) hpPrime.pos hEfree
    simpa [one_mul] using hcard.trans hp3
  · obtain ⟨A, c, hA, hc, hN⟩ := hge4 k (by omega)
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    filter_upwards [hN, exp_superpoly_le_inv_log_sq hA hc] with p hpN hexp hpPrime E hEfree
    have hcard : (E.card : ℝ) ≤ (Erdos142.r k p : ℝ) := by
      exact_mod_cast zmod_card_le_r (by omega) hpPrime.pos hEfree
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    calc (E.card : ℝ)
        ≤ (Erdos142.r k p : ℝ) := hcard
      _ ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := hpN
      _ ≤ (p : ℝ) * (1 / Real.log (p : ℝ) ^ ((1 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hexp hp_nn
      _ = 1 * (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3_H2_R1
