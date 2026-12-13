/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mradon1337 (upstream commit 7e6e2b8d285c18298797797407ae6e9345c1f4c3).
Proof from @bufoproover (PR #195952, commit 6c16acebeb9a62d8b94169a709e0e9276dd9f0ac).
Source: https://github.com/bufoproover/open-math-agents/blob/6c16acebeb9a62d8b94169a709e0e9276dd9f0ac/proofs/mo-298750.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_298750

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace OMA.Mo298750

def mesh : ℕ → ℕ
  | 0 => 2
  | n + 1 => mesh n ^ (n + 2)

lemma mesh_lower (n : ℕ) : n + 2 ≤ mesh n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h : mesh n ^ 2 ≤ mesh n ^ (n + 2) := pow_le_pow_right₀ (by omega) (by omega)
    have h' : mesh n + 1 ≤ mesh n ^ 2 := by nlinarith
    simp only [mesh]
    omega

noncomputable abbrev step (n : ℕ) : ℝ := (mesh n : ℝ)⁻¹

lemma mesh_pos (n : ℕ) : 0 < (mesh n : ℝ) := by
  exact_mod_cast (show 0 < mesh n by have := mesh_lower n; omega)

lemma mesh_cast_succ (n : ℕ) : (mesh (n + 1) : ℝ) = (mesh n : ℝ) ^ (n + 2) := by
  simp [mesh]

lemma step_pos (n : ℕ) : 0 < step n := inv_pos.mpr (mesh_pos n)

lemma step_two (n : ℕ) : 2 * step n ≤ 1 := by
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (mesh_pos n)).2
  rw [one_mul]
  exact_mod_cast (show 2 ≤ mesh n by have := mesh_lower n; omega)

lemma step_pow_bound (n : ℕ) : 2 * step (n + 1) ≤ step n ^ (n + 1) := by
  have h : step (n + 1) = step n ^ (n + 2) := by
    simp only [step, mesh_cast_succ, inv_pow]
  rw [h, pow_succ' _ (n + 1), ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (step_two n)

lemma step_le_one (n : ℕ) : step n ≤ 1 := by
  linarith [step_two n, step_pos n]

lemma step_half (n : ℕ) : 2 * step (n + 1) ≤ step n := by
  refine (step_pow_bound n).trans ?_
  simpa only [pow_one] using
    (pow_le_pow_of_le_one (step_pos n).le (step_le_one n) (show 1 ≤ n + 1 by omega))

def cell (n j : ℕ) : Set ℝ :=
  Icc ((j : ℝ) * step n) ((j : ℝ) * step n + 2 * step (n + 1))

def cover (B n : ℕ) : Set ℝ := ⋃ j : Fin (B * mesh n + 1), cell n j

def piece (i : ℕ × ℕ) : Set ℝ :=
  Ici ((i.1 : ℝ) + 1 + (i.2 : ℝ) / ((i.1 : ℝ) + 1)) ∩
    ⋂ n : ℕ, cover (i.1 + 3 + i.2 * (i.1 + 1)) (Nat.pair i.2 n)

lemma cover_closed (B n : ℕ) : IsClosed (cover B n) :=
  isClosed_iUnion_of_finite fun _ => isClosed_Icc

lemma piece_closed (i : ℕ × ℕ) : IsClosed (piece i) :=
  isClosed_Ici.inter (isClosed_iInter fun _ => cover_closed _ _)

lemma piece_locallyFinite : LocallyFinite piece := by
  intro x
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt x
  refine ⟨Iio (M : ℝ), Iio_mem_nhds hM, ?_⟩
  apply ((finite_Iic M).prod (finite_Iic (M * (M + 1)))).subset
  rintro ⟨m, k⟩ ⟨y, hy, hyM⟩
  have h : (m : ℝ) + 1 + (k : ℝ) / ((m : ℝ) + 1) ≤ y := hy.1
  have hy' : y < (M : ℝ) := hyM
  have hm : (m : ℝ) ≤ M := by
    have : 0 ≤ (k : ℝ) / ((m : ℝ) + 1) := by positivity
    linarith
  have hk : (k : ℝ) ≤ (M : ℝ) * ((M : ℝ) + 1) := by
    have h' : (k : ℝ) / ((m : ℝ) + 1) ≤ (M : ℝ) := by
      have : 0 ≤ (m : ℝ) := by positivity
      linarith
    exact ((div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mp h').trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hk⟩

lemma cell_ediam (n j : ℕ) : Metric.ediam (cell n j) = ENNReal.ofReal (2 * step (n + 1)) := by
  rw [cell, Real.ediam_Icc, add_sub_cancel_left]

lemma cell_sum_bound (B n : ℕ) (s : ℝ) (hs : 0 < s) (hn : 2 ≤ ((n + 1 : ℕ) : ℝ) * s) :
    (∑ j : Fin (B * mesh n + 1), Metric.ediam (cell n j) ^ s) ≤
      ENNReal.ofReal (((B : ℝ) + 1) * step n) := by
  have hr : (2 * step (n + 1)) ^ s ≤ step n ^ (2 : ℕ) := by
    calc
      _ ≤ (step n ^ (n + 1)) ^ s :=
        Real.rpow_le_rpow (by positivity) (step_pow_bound n) hs.le
      _ = step n ^ (((n + 1 : ℕ) : ℝ) * s) := by
        rw [Real.rpow_mul (step_pos n).le, Real.rpow_natCast]
      _ ≤ step n ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (step_pos n) (step_le_one n) hn
      _ = _ := Real.rpow_two _
  simp only [cell_ediam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
  have hcast : ((B * mesh n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((B : ℝ) * mesh n + 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      (ENNReal.ofReal_natCast (B * mesh n + 1)).symm
  rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((B : ℝ) * mesh n + 1) * step n ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ (((B : ℝ) + 1) * mesh n) * step n ^ (2 : ℕ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : (1 : ℝ) ≤ mesh n := by
        exact_mod_cast (show 1 ≤ mesh n by have := mesh_lower n; omega)
      linarith
    _ = _ := by
      simp only [step]
      field_simp [(mesh_pos n).ne']

lemma piece_null (i : ℕ × ℕ) (s : ℝ) (hs : 0 < s) : Measure.hausdorffMeasure s (piece i) = 0 := by
  let B : ℕ := i.1 + 3 + i.2 * (i.1 + 1)
  let f : ℕ → ℕ := Nat.pair i.2
  have hf (n : ℕ) : n ≤ f n := Nat.right_le_pair _ _
  have hg : Tendsto (fun n => (mesh (f n) : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : N ≤ mesh (f n) := by have := mesh_lower (f n); have := hf n; omega
    exact hN.le.trans (by exact_mod_cast h)
  have ht : Tendsto (fun n => step (f n)) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hg
  have ht' : Tendsto (fun n => ENNReal.ofReal (step (f n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ht
  have ht'' : Tendsto (fun n => ENNReal.ofReal (((B : ℝ) + 1) * step (f n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (ht.const_mul ((B : ℝ) + 1))
  apply le_antisymm _ (show (0 : ℝ≥0∞) ≤ _ from bot_le)
  refine (Measure.hausdorffMeasure_le_liminf_sum s (piece i) _ ht'
    (fun n (j : Fin (B * mesh (f n) + 1)) => cell (f n) j)
    (Eventually.of_forall fun n j => by rw [cell_ediam]; exact ENNReal.ofReal_le_ofReal (step_half _))
    (Eventually.of_forall fun n x hx => mem_iInter.mp hx.2 n)).trans ?_
  rw [← ht''.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (2 / s)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply cell_sum_bound B (f n) s hs
  have h : N ≤ f n + 1 := by have := hf n; omega
  exact ((div_lt_iff₀ hs).mp hN).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs.le)

noncomputable def grid (n : ℕ) (x : ℝ) : ℕ := ⌈x * (mesh n : ℝ)⌉₊

lemma grid_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (grid n x : ℝ) * step n ∧ (grid n x : ℝ) * step n ≤ x + step n := by
  have hm := mesh_pos n
  constructor
  · rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hm).2 (Nat.le_ceil _)
  · calc
      _ ≤ (x * (mesh n : ℝ) + 1) * step n := by
        apply mul_le_mul_of_nonneg_right _ (step_pos n).le
        have hx' : 0 ≤ x * (mesh n : ℝ) := by positivity
        exact (Nat.ceil_lt_add_one_of_gt_neg_one (by linarith : -1 < x * (mesh n : ℝ))).le
      _ = _ := by simp only [step]; field_simp [hm.ne']

noncomputable def left (m : ℕ) (d : ℝ) : ℕ → ℝ
  | 0 => (m : ℝ) + 1
  | n + 1 =>
    let kd := ((Nat.unpair n).1 : ℝ) * d
    (grid n (left m d n + kd) : ℝ) * step n - kd

def band (m : ℕ) (d : ℝ) (n : ℕ) : Set ℝ :=
  Icc (left m d n) (left m d n + 2 * step n)

lemma left_nonneg (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) : 0 ≤ left m d n := by
  induction n with
  | zero => simp only [left]; positivity
  | succ n ih =>
    have h := (grid_bounds n (x := left m d n + ((Nat.unpair n).1 : ℝ) * d) (by positivity)).1
    simp only [left]
    linarith

lemma band_anti (m : ℕ) {d : ℝ} (hd : 0 ≤ d) : Antitone (band m d) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨hl, hu⟩ := grid_bounds n (x := left m d n + ((Nat.unpair n).1 : ℝ) * d)
    (by have := left_nonneg m hd n; positivity)
  apply Icc_subset_Icc
  · simp only [left]; linarith
  · simp only [left]; linarith [step_half n]

lemma band_left (m : ℕ) (d : ℝ) (n : ℕ) : left m d n ∈ band m d n := by
  exact ⟨le_rfl, by linarith [step_pos n]⟩

lemma band_zero (m : ℕ) (d : ℝ) : band m d 0 = Icc ((m : ℝ) + 1) ((m : ℝ) + 2) := by
  norm_num [band, left, step, mesh]
  congr 1
  ring

lemma band_nonempty_iInter (m : ℕ) {d : ℝ} (hd : 0 ≤ d) : (⋂ n, band m d n).Nonempty := by
  have ha := band_anti m hd
  have hb : BddAbove (range (left m d)) := by
    refine ⟨(m : ℝ) + 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := ha (Nat.zero_le n) (band_left m d n)
    rw [band_zero] at h
    exact h.2
  refine ⟨sSup (range (left m d)), mem_iInter.mpr fun n => ⟨le_csSup hb ⟨n, rfl⟩, ?_⟩⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨j, rfl⟩
  have h₁ := ha (le_max_left j n) (band_left m d (max j n))
  have h₂ := ha (le_max_right j n) (band_left m d (max j n))
  exact h₁.1.trans h₂.2

lemma band_cover (m n : ℕ) {d t : ℝ} (hd : 0 ≤ d) (hD : d ≤ (m : ℝ) + 1)
    (ht : t ∈ band m d (n + 1)) :
    t + ((Nat.unpair n).1 : ℝ) * d ∈ cover (m + 3 + (Nat.unpair n).1 * (m + 1)) n := by
  let k := (Nat.unpair n).1
  let j := grid n (left m d n + (k : ℝ) * d)
  have hj : left m d (n + 1) + (k : ℝ) * d = (j : ℝ) * step n := by
    simp [left, j, k]
  have hbase := band_anti m hd (Nat.zero_le (n + 1)) (band_left m d (n + 1))
  rw [band_zero] at hbase
  have hB : (j : ℝ) * step n ≤ (m : ℝ) + 3 + (k : ℝ) * ((m : ℝ) + 1) := by
    rw [← hj]
    have h₁ := mul_le_mul_of_nonneg_left hD (show 0 ≤ (k : ℝ) by positivity)
    linarith [hbase.2]
  have hJ : j ≤ (m + 3 + k * (m + 1)) * mesh n := by
    rw [← div_eq_mul_inv] at hB
    have h := (div_le_iff₀ (mesh_pos n)).mp hB
    exact_mod_cast h
  refine mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hJ⟩, ?_⟩
  change (j : ℝ) * step n ≤ t + (k : ℝ) * d ∧
    t + (k : ℝ) * d ≤ (j : ℝ) * step n + 2 * step (n + 1)
  rw [← hj]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma progression (d : ℝ) (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, t + (k : ℝ) * d ∈ ⋃ i, piece i := by
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (max d d⁻¹)
  have hD : d ≤ (m : ℝ) + 1 := by linarith [(le_max_left d d⁻¹).trans_lt hm]
  have hlo : 1 / ((m : ℝ) + 1) ≤ d := by
    have h : (1 : ℝ) / d < (m : ℝ) + 1 := by
      rw [one_div]
      linarith [(le_max_right d d⁻¹).trans_lt hm]
    apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).2
    linarith [(div_lt_iff₀ hd).mp h]
  obtain ⟨t, ht⟩ := band_nonempty_iInter m hd.le
  have hT := mem_iInter.mp ht 0
  rw [band_zero] at hT
  refine ⟨t, (by positivity : 0 < (m : ℝ) + 1).trans_le hT.1, fun k => ?_⟩
  refine mem_iUnion.mpr ⟨(m, k), ⟨?_, mem_iInter.mpr fun n => ?_⟩⟩
  · change (m : ℝ) + 1 + (k : ℝ) / ((m : ℝ) + 1) ≤ t + (k : ℝ) * d
    apply add_le_add hT.1
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hlo (show 0 ≤ (k : ℝ) by positivity)
  · simpa using band_cover m (Nat.pair k n) hd.le hD (mem_iInter.mp ht (Nat.pair k n + 1))

lemma union_dim_zero : dimH (⋃ i, piece i) = 0 := by
  apply le_antisymm _ bot_le
  apply dimH_le
  intro d hd
  by_contra! hp
  have hp' : 0 < (d : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hp)
  rw [measure_iUnion_null fun i => piece_null i (d : ℝ) hp'] at hd
  exact ENNReal.zero_ne_top hd

end OMA.Mo298750

open OMA.Mo298750

theorem OMA.solution : type_of% @OMA.S_mo_298750.main := by
  refine ⟨⋃ i, piece i, piece_locallyFinite.isClosed_iUnion piece_closed, ?_, union_dim_zero, progression⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have h : (i.1 : ℝ) + 1 + (i.2 : ℝ) / ((i.1 : ℝ) + 1) ≤ x := hi.1
  exact (by positivity : 0 ≤ (i.1 : ℝ) + 1 + (i.2 : ℝ) / ((i.1 : ℝ) + 1)).trans h