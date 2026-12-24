import OMAStatements.S_mo_382189
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open OMA.S_mo_382189
open scoped ENNReal NNReal Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter

namespace OMA.P_mo_382189

/-! ### Section 1: Product Hausdorff dimension with an open set in Fin d → ℝ -/

private def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Icc 0 1

private lemma mll {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr

private lemma mlr {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr

private lemma ediam_prod_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (s : Set X) (t : Set Y) :
    Metric.ediam (s ×ˢ t) ≤ max (Metric.ediam s) (Metric.ediam t) := by
  refine Metric.ediam_le_iff.2 fun x hx y hy => ?_
  change max (edist x.1 y.1) (edist x.2 y.2) ≤ _
  exact max_le_max (Metric.edist_le_ediam_of_mem hx.1 hy.1) (Metric.edist_le_ediam_of_mem hx.2 hy.2)

private lemma ediam_closedBall_le_two_mul {X : Type*} [PseudoMetricSpace X]
    (x : X) (r : ℝ≥0∞) :
    Metric.ediam (Metric.closedEBall x r) ≤ 2 * r := by
  refine Metric.ediam_le_iff.2 fun y hy z hz => ?_
  calc edist y z ≤ edist y x + edist x z := edist_triangle y x z
    _ = edist y x + edist z x := by rw [edist_comm x z]
    _ ≤ r + r := add_le_add hy hz
    _ = 2 * r := (two_mul r).symm

private lemma closedBall_pi_eq_Icc {d : ℕ} (x : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    Metric.closedEBall x (ENNReal.ofReal r) = Icc (fun i => x i - r) (fun i => x i + r) := by
  ext y
  simp only [Metric.mem_closedEBall, mem_Icc, Pi.le_def, edist_pi_def, Finset.sup_le_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have hi := h i (Finset.mem_univ i)
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hr] at hi
      linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
  · intro ⟨h1, h2⟩ i _
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hr, abs_le]
    exact ⟨by linarith [h1 i], by linarith [h2 i]⟩

private lemma volume_closedBall_pi_le {d : ℕ} (x : Fin d → ℝ) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    volume (Metric.closedEBall x r) ≤ (2 * r) ^ d := by
  have h1 : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr).symm
  rw [h1, closedBall_pi_eq_Icc x r.toReal ENNReal.toReal_nonneg, Real.volume_Icc_pi]
  have hprod : ∏ i : Fin d, ENNReal.ofReal (x i + r.toReal - (x i - r.toReal)) =
      (ENNReal.ofReal (2 * r.toReal)) ^ d := by
    have h2 : ∀ i, x i + r.toReal - (x i - r.toReal) = 2 * r.toReal := fun i => by ring
    simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

private lemma dimH_unitCube {d : ℕ} : dimH (unitCube d) = (d : ℝ≥0∞) := by
  rw [unitCube]
  have hmem : Icc (0 : Fin d → ℝ) 1 ∈ 𝓝 (fun _ : Fin d => (1 / 2 : ℝ)) :=
    pi_Icc_mem_nhds (fun i => by norm_num) (fun i => by norm_num)
  rw [Real.dimH_of_mem_nhds hmem, Module.finrank_pi, Fintype.card_fin]

private lemma hausdorffMeasure_eq_zero_of_prod_cube_eq_zero {d : ℕ} (hd : 0 < d) {s : ℝ≥0}
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {S : Set Y}
    (h : μH[(d + s : ℝ)] (unitCube d ×ˢ S) = 0) :
    μH[(s : ℝ)] S = 0 := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_antisymm ?_ zero_le
  refine iSup₂_le fun R hR => ?_
  set r : ℝ≥0∞ := min (R / 2) 1
  have hr_pos : 0 < r := lt_min (ENNReal.div_pos hR.ne' ENNReal.ofNat_ne_top) one_pos
  have hr_ne_top : r ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have h2r_le_R : 2 * r ≤ R := by
    calc 2 * r ≤ 2 * (R / 2) := mll (min_le_left _ _) 2
      _ = R := ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top
  have hsum_zero :
      (⨅ (t : ℕ → Set ((Fin d → ℝ) × Y)) (_ : unitCube d ×ˢ S ⊆ ⋃ n, t n)
        (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d + (s : ℝ))) = 0 := by
    have H' := h.le
    rw [Measure.hausdorffMeasure_apply] at H'
    have hle := (le_iSup₂ (f := fun r _ =>
      ⨅ (t : ℕ → Set ((Fin d → ℝ) × Y)) (_ : unitCube d ×ˢ S ⊆ ⋃ n, t n)
        (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d + (s : ℝ))) r hr_pos).trans
      H'
    exact le_antisymm hle zero_le
  have hpow_ne_zero : (2 : ℝ≥0∞) ^ (d + (s : ℝ)) ≠ 0 :=
    (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hpow_ne_top : (2 : ℝ≥0∞) ^ (d + (s : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (d + (s : ℝ))
  have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hpow_ne_top
  have hex : ∃ (t : ℕ → Set ((Fin d → ℝ) × Y)),
      unitCube d ×ˢ S ⊆ ⋃ n, t n ∧
      (∀ n, Metric.ediam (t n) ≤ r) ∧
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d + (s : ℝ)) < δ := by
    by_contra hall
    push_neg at hall
    have : δ ≤ 0 := hsum_zero ▸ le_iInf fun t => le_iInf fun ht1 => le_iInf fun ht2 =>
      hall t ht1 ht2
    exact (not_le_of_gt hδ_pos) this
  obtain ⟨t, hcov, hdiam, hsum_lt⟩ := hex
  classical
  let B₁ : ℕ → Set (Fin d → ℝ) := fun n =>
    if hne : (t n).Nonempty then Metric.closedEBall hne.choose.1 (Metric.ediam (t n)) else ∅
  let B₂ : ℕ → Set Y := fun n =>
    if hne : (t n).Nonempty then Metric.closedEBall hne.choose.2 (Metric.ediam (t n)) else ∅
  have hB₁_meas : ∀ n, MeasurableSet (B₁ n) := by
    intro n
    dsimp [B₁]
    split_ifs
    · exact Metric.isClosed_closedEBall.measurableSet
    · exact MeasurableSet.empty
  have hsub : ∀ n, t n ⊆ B₁ n ×ˢ B₂ n := by
    intro n p hp
    have hne : (t n).Nonempty := ⟨p, hp⟩
    simp only [B₁, B₂, hne, ↓reduceDIte, mem_prod, Metric.mem_closedEBall]
    have hd_le := Metric.edist_le_ediam_of_mem hp hne.choose_spec
    exact ⟨(le_max_left _ _).trans hd_le, (le_max_right _ _).trans hd_le⟩
  have hB₂_diam : ∀ n, Metric.ediam (B₂ n) ≤ 2 * Metric.ediam (t n) := by
    intro n
    dsimp [B₂]
    split_ifs
    · exact ediam_closedBall_le_two_mul _ _
    · simp
  let f : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun n =>
    (B₁ n).indicator fun _ =>
      ⨆ _ : (t n).Nonempty, (2 * Metric.ediam (t n)) ^ (s : ℝ)
  have hpt : ∀ x ∈ unitCube d,
      (⨅ (u : ℕ → Set Y) (_ : S ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ R),
        ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (s : ℝ)) ≤ ∑' n, f n x := by
    intro x hx
    let u : ℕ → Set Y := fun n => if x ∈ B₁ n then B₂ n else ∅
    refine iInf_le_of_le u ?_
    refine iInf_le_of_le ?_ ?_
    · intro y hy
      have hmem : (x, y) ∈ ⋃ n, t n := hcov ⟨hx, hy⟩
      rw [mem_iUnion] at hmem ⊢
      obtain ⟨n, hn⟩ := hmem
      have ⟨h1, h2⟩ := hsub n hn
      exact ⟨n, by simp [u, h1, h2]⟩
    refine iInf_le_of_le ?_ ?_
    · intro n
      dsimp [u]
      split_ifs
      · exact (hB₂_diam n).trans ((mll (hdiam n) 2).trans h2r_le_R)
      · simp
    · refine ENNReal.tsum_le_tsum fun n => ?_
      dsimp [u, f]
      by_cases hxB : x ∈ B₁ n
      · simp only [hxB, ↓reduceIte, indicator_of_mem]
        by_cases hne : (t n).Nonempty
        · refine iSup_le fun _ => le_iSup_of_le hne ?_
          exact ENNReal.rpow_le_rpow (hB₂_diam n) (by positivity)
        · exfalso
          simp [B₁, hne] at hxB
      · simp [hxB]
  have hvol_cube : volume (unitCube d) = 1 := by
    rw [unitCube, Real.volume_Icc_pi]
    simp
  have hconst :=
    setLIntegral_const (μ := (volume : Measure (Fin d → ℝ))) (unitCube d)
      (⨅ (u : ℕ → Set Y) (_ : S ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ R),
        ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (s : ℝ))
  rw [hvol_cube, mul_one] at hconst
  calc (⨅ (u : ℕ → Set Y) (_ : S ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ R),
          ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (s : ℝ))
      = ∫⁻ x in unitCube d,
          (⨅ (u : ℕ → Set Y) (_ : S ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ R),
            ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (s : ℝ)) ∂volume := hconst.symm
    _ ≤ ∫⁻ x in unitCube d, ∑' n, f n x ∂volume := setLIntegral_mono' measurableSet_Icc hpt
    _ ≤ ∫⁻ x, ∑' n, f n x ∂volume := setLIntegral_le_lintegral _ _
    _ = ∑' n, ∫⁻ x, f n x ∂volume :=
        lintegral_tsum fun n => aemeasurable_const.indicator (hB₁_meas n)
    _ = ∑' n, (⨆ _ : (t n).Nonempty, (2 * Metric.ediam (t n)) ^ (s : ℝ)) * volume (B₁ n) := by
        congr 1; ext n
        exact lintegral_indicator_const (hB₁_meas n) _
    _ ≤ ∑' n, (2 : ℝ≥0∞) ^ (d + (s : ℝ)) *
          (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d + (s : ℝ))) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        by_cases hne : (t n).Nonempty
        · simp only [B₁, hne, ↓reduceDIte, ciSup_pos]
          have hρ_ne_top : Metric.ediam (t n) ≠ ⊤ := (lt_of_le_of_lt (hdiam n) hr_ne_top.lt_top).ne
          have hvb := volume_closedBall_pi_le hne.choose.1 hρ_ne_top
          calc (2 * Metric.ediam (t n)) ^ (s : ℝ) *
                volume (Metric.closedEBall hne.choose.1 (Metric.ediam (t n)))
              ≤ (2 * Metric.ediam (t n)) ^ (s : ℝ) * (2 * Metric.ediam (t n)) ^ d :=
                mll hvb _
            _ = (2 * Metric.ediam (t n)) ^ (d + (s : ℝ)) := by
                rw [mul_comm, ← ENNReal.rpow_natCast]
                by_cases h0 : Metric.ediam (t n) = 0
                · simp [h0, ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr hd),
                    ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + (s : ℝ))]
                · rw [← ENNReal.rpow_add _ _ (mul_ne_zero (by norm_num) h0)
                    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hρ_ne_top)]
            _ = (2 : ℝ≥0∞) ^ (d + (s : ℝ)) * Metric.ediam (t n) ^ (d + (s : ℝ)) :=
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        · simp [B₁, hne]
    _ = (2 : ℝ≥0∞) ^ (d + (s : ℝ)) *
          ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d + (s : ℝ)) := ENNReal.tsum_mul_left
    _ ≤ (2 : ℝ≥0∞) ^ (d + (s : ℝ)) * δ := mll hsum_lt.le _
    _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel hpow_ne_zero hpow_ne_top

private lemma dimH_add_le_dimH_unitCube_prod {d : ℕ} {Y : Type*} [MetricSpace Y]
    {S : Set Y} (hS : S.Nonempty) :
    (d : ℝ≥0∞) + dimH S ≤ dimH (unitCube d ×ˢ S) := by
  borelize Y
  have hbase : (d : ℝ≥0∞) ≤ dimH (unitCube d ×ˢ S) := by
    obtain ⟨y₀, hy₀⟩ := hS
    have hiso : Isometry (fun x : Fin d → ℝ => (x, y₀)) := fun x₁ x₂ => by
      simp [Prod.edist_eq]
    calc (d : ℝ≥0∞) = dimH (unitCube d) := dimH_unitCube.symm
      _ = dimH ((fun x => (x, y₀)) '' unitCube d) := (hiso.dimH_image _).symm
      _ ≤ dimH (unitCube d ×ˢ S) := dimH_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, hy₀⟩)
  by_cases hd : d = 0
  · subst hd
    simp only [Nat.cast_zero, zero_add]
    have hiso : Isometry (fun y : Y => ((0 : Fin 0 → ℝ), y)) := fun y₁ y₂ => by
      simp [Prod.edist_eq]
    calc dimH S = dimH ((fun y => ((0 : Fin 0 → ℝ), y)) '' S) := (hiso.dimH_image _).symm
      _ ≤ dimH (unitCube 0 ×ˢ S) := dimH_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, hy⟩)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hS_dim := dimH_def S
  rw [hS_dim]
  refine le_of_forall_lt fun a ha => ?_
  by_cases hle : a < (d : ℝ≥0∞)
  · exact lt_of_lt_of_le hle hbase
  push_neg at hle
  have hex : ∃ s : ℝ≥0, μH[(s : ℝ)] S = ⊤ ∧ a < (d : ℝ≥0∞) + (s : ℝ≥0∞) := by
    have hlt_sup : a - (d : ℝ≥0∞) < ⨆ (s : ℝ≥0) (_ : μH[(s : ℝ)] S = ⊤), (s : ℝ≥0∞) := by
      by_contra hcon
      push_neg at hcon
      have := add_le_add (le_refl (d : ℝ≥0∞)) hcon
      rw [add_tsub_cancel_of_le hle] at this
      exact not_lt_of_ge this ha
    rw [lt_iSup_iff] at hlt_sup
    obtain ⟨s, hs⟩ := hlt_sup
    rw [lt_iSup_iff] at hs
    obtain ⟨hμ, hlt⟩ := hs
    refine ⟨s, hμ, ?_⟩
    have := ENNReal.add_lt_add_left (a := (d : ℝ≥0∞)) (ENNReal.natCast_ne_top d) hlt
    rwa [add_tsub_cancel_of_le hle] at this
  obtain ⟨s, hμ, hlt⟩ := hex
  refine lt_of_lt_of_le hlt ?_
  by_contra hnot
  push_neg at hnot
  have hzero : μH[(((d : ℝ≥0) + s : ℝ≥0) : ℝ)] (unitCube d ×ˢ S) = 0 :=
    hausdorffMeasure_of_dimH_lt (by rw [ENNReal.coe_add, ENNReal.coe_natCast]; exact hnot)
  push_cast at hzero
  have hSz := hausdorffMeasure_eq_zero_of_prod_cube_eq_zero hd_pos hzero
  rw [hμ] at hSz
  exact ENNReal.top_ne_zero hSz

private lemma unitCube_cover_subcubes {d N : ℕ} (hN : 0 < N) :
    unitCube d ⊆ ⋃ a : Fin d → Fin N,
      Icc (fun i => (a i : ℝ) / N) (fun i => ((a i : ℝ) + 1) / N) := by
  intro x hx
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : Fin d → Fin N := fun i =>
    ⟨min (Nat.floor (x i * N)) (N - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN one_pos)⟩
  refine mem_iUnion.mpr ⟨a, ?_, ?_⟩
  · intro i
    have hxi0 : 0 ≤ x i := hx.1 i
    rw [div_le_iff₀ hNR]
    calc ((a i : ℕ) : ℝ) ≤ (Nat.floor (x i * N) : ℝ) := by
          exact_mod_cast min_le_left _ _
      _ ≤ x i * N := Nat.floor_le (by positivity)
  · intro i
    have hxi1 : x i ≤ 1 := hx.2 i
    rw [le_div_iff₀ hNR]
    by_cases hfl : Nat.floor (x i * N) ≤ N - 1
    · have ha : (a i : ℕ) = Nat.floor (x i * N) := min_eq_left hfl
      rw [ha]
      exact (Nat.lt_floor_add_one (x i * N)).le
    · have ha : (a i : ℕ) = N - 1 := min_eq_right (le_of_not_ge hfl)
      rw [ha, Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
      nlinarith

private lemma ediam_subcube_le {d N : ℕ} (hN : 0 < N) (a : Fin d → Fin N) :
    Metric.ediam (Icc (fun i => (a i : ℝ) / N) (fun i => ((a i : ℝ) + 1) / N)) ≤
      ENNReal.ofReal (1 / (N : ℝ)) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine Metric.ediam_le_iff.2 fun x hx y hy => ?_
  rw [edist_pi_def, Finset.sup_le_iff]
  intro i _
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff (by positivity), abs_le]
  have hlen : ((a i : ℝ) + 1) / N - (a i : ℝ) / N = 1 / (N : ℝ) := by ring
  exact ⟨by linarith [hx.1 i, hy.2 i, hlen], by linarith [hx.2 i, hy.1 i, hlen]⟩

private lemma hausdorffMeasure_unitCube_prod_eq_zero {d : ℕ} {t : ℝ≥0} (ht : 0 < t)
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {S : Set Y}
    (h : μH[(t : ℝ)] S = 0) :
    μH[(d + (t : ℝ))] (unitCube d ×ˢ S) = 0 := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_antisymm ?_ zero_le
  refine iSup₂_le fun R hR => ?_
  set r : ℝ≥0∞ := min R 1
  have hr_pos : 0 < r := lt_min hR one_pos
  have hr_le_one : r ≤ 1 := min_le_right _ _
  have hr_ne_top : r ≠ ⊤ := (lt_of_le_of_lt hr_le_one ENNReal.one_lt_top).ne
  have hsum_zero :
      (⨅ (u : ℕ → Set Y) (_ : S ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ r),
        ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (t : ℝ)) = 0 := by
    have H' := h.le
    rw [Measure.hausdorffMeasure_apply] at H'
    have hle := (le_iSup₂ (f := fun r _ =>
      ⨅ (u : ℕ → Set Y) (_ : S ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ r),
        ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (t : ℝ)) r hr_pos).trans
      H'
    exact le_antisymm hle zero_le
  have hc_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ d := pos_iff_ne_zero.2 (pow_ne_zero d two_ne_zero)
  have hc_ne_top : (2 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  set δ : ℝ≥0∞ := ((ε : ℝ≥0∞) / 2) / (2 : ℝ≥0∞) ^ d
  have hε2_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top
  have hδ_pos : 0 < δ := ENNReal.div_pos hε2_pos.ne' hc_ne_top
  have hex : ∃ (u : ℕ → Set Y),
      S ⊆ ⋃ n, u n ∧
      (∀ n, Metric.ediam (u n) ≤ r) ∧
      ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (t : ℝ) < δ := by
    by_contra hall
    push_neg at hall
    have : δ ≤ 0 := hsum_zero ▸ le_iInf fun u => le_iInf fun hu1 => le_iInf fun hu2 =>
      hall u hu1 hu2
    exact (not_le_of_gt hδ_pos) this
  obtain ⟨u, hcov, hdiam, hsum_lt⟩ := hex
  classical
  let S₀ : Set Y := ⋃ (n : ℕ) (_ : Metric.ediam (u n) = 0), u n
  let S₁ : Set Y := ⋃ (n : ℕ) (_ : 0 < Metric.ediam (u n)), u n
  have hS_sub : S ⊆ S₀ ∪ S₁ := by
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hy)
    by_cases h0 : Metric.ediam (u n) = 0
    · exact Or.inl (mem_iUnion₂.mpr ⟨n, h0, hn⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨n, pos_iff_ne_zero.mpr h0, hn⟩)
  have hμ₀ : μH[(d + (t : ℝ))] (unitCube d ×ˢ S₀) = 0 := by
    have hS₀_count : S₀.Countable :=
      countable_iUnion fun n => countable_iUnion fun h0 =>
        Set.Subsingleton.countable (Metric.ediam_eq_zero_iff.mp h0)
    have hdim : dimH (unitCube d ×ˢ S₀) ≤ (d : ℝ≥0∞) := by
      have : unitCube d ×ˢ S₀ = ⋃ y ∈ S₀, (fun x => (x, y)) '' unitCube d := by
        ext ⟨x, y⟩; simp
      rw [this, dimH_bUnion hS₀_count]
      refine iSup₂_le fun y _ => ?_
      have hiso : Isometry (fun x : Fin d → ℝ => (x, y)) := fun x₁ x₂ => by
        simp [Prod.edist_eq]
      rw [hiso.dimH_image, dimH_unitCube]
    have hlt : dimH (unitCube d ×ˢ S₀) < ((d : ℝ≥0) + t : ℝ≥0) := by
      refine lt_of_le_of_lt hdim ?_
      rw [ENNReal.coe_add, ENNReal.coe_natCast]
      exact ENNReal.lt_add_right (ENNReal.natCast_ne_top d) (ENNReal.coe_pos.mpr ht).ne'
    exact_mod_cast hausdorffMeasure_of_dimH_lt hlt
  have hH₀ : (⨅ (w : ℕ → Set ((Fin d → ℝ) × Y)) (_ : unitCube d ×ˢ S₀ ⊆ ⋃ k, w k)
      (_ : ∀ k, Metric.ediam (w k) ≤ R),
      ∑' k, ⨆ _ : (w k).Nonempty, Metric.ediam (w k) ^ (d + (t : ℝ))) = 0 := by
    have H'0 := hμ₀.le
    rw [Measure.hausdorffMeasure_apply] at H'0
    have hle := (le_iSup₂ (f := fun r _ =>
      ⨅ (w : ℕ → Set ((Fin d → ℝ) × Y)) (_ : unitCube d ×ˢ S₀ ⊆ ⋃ k, w k)
        (_ : ∀ k, Metric.ediam (w k) ≤ r),
        ∑' k, ⨆ _ : (w k).Nonempty, Metric.ediam (w k) ^ (d + (t : ℝ))) R hR).trans
      H'0
    exact le_antisymm hle zero_le
  have hex₀ : ∃ (w₀ : ℕ → Set ((Fin d → ℝ) × Y)),
      unitCube d ×ˢ S₀ ⊆ ⋃ k, w₀ k ∧
      (∀ k, Metric.ediam (w₀ k) ≤ R) ∧
      ∑' k, ⨆ _ : (w₀ k).Nonempty, Metric.ediam (w₀ k) ^ (d + (t : ℝ)) < (ε : ℝ≥0∞) / 2 := by
    by_contra hall
    push_neg at hall
    have : (ε : ℝ≥0∞) / 2 ≤ 0 := hH₀ ▸ le_iInf fun w => le_iInf fun hw1 => le_iInf fun hw2 =>
      hall w hw1 hw2
    exact (not_le_of_gt hε2_pos) this
  obtain ⟨w₀, hcov₀, hdiam₀, hsum₀⟩ := hex₀
  let Nof : ℕ → ℕ := fun n =>
    if 0 < Metric.ediam (u n) then Nat.ceil (Metric.ediam (u n)).toReal⁻¹ else 0
  let ι := Σ n : ℕ, Fin d → Fin (Nof n)
  let piece : ι → Set ((Fin d → ℝ) × Y) := fun ⟨n, a⟩ =>
    Icc (fun i => (a i : ℝ) / Nof n) (fun i => ((a i : ℝ) + 1) / Nof n) ×ˢ u n
  have hNof_pos : ∀ n, 0 < Metric.ediam (u n) → 0 < Nof n := by
    intro n hn
    simp only [Nof, hn, ↓reduceIte]
    have hρ_ne_top : Metric.ediam (u n) ≠ ⊤ := (lt_of_le_of_lt (hdiam n) hr_ne_top.lt_top).ne
    have hρ_pos : 0 < (Metric.ediam (u n)).toReal := ENNReal.toReal_pos hn.ne' hρ_ne_top
    exact Nat.ceil_pos.mpr (inv_pos.mpr hρ_pos)
  have hpiece_cov : unitCube d ×ˢ S₁ ⊆ ⋃ p : ι, piece p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨n, hn_pos, hyn⟩ := mem_iUnion₂.mp hy
    obtain ⟨a, hxa⟩ := mem_iUnion.mp (unitCube_cover_subcubes (hNof_pos n hn_pos) hx)
    exact mem_iUnion.mpr ⟨⟨n, a⟩, hxa, hyn⟩
  have hpiece_diam : ∀ p : ι, Metric.ediam (piece p) ≤ Metric.ediam (u p.1) := by
    intro ⟨n, a⟩
    by_cases hn_pos : 0 < Metric.ediam (u n)
    swap
    · have hN0 : Nof n = 0 := by simp only [Nof, hn_pos, ↓reduceIte]
      by_cases hd0 : d = 0
      · subst hd0
        refine (ediam_prod_le _ _).trans (max_le ?_ le_rfl)
        rw [Metric.ediam_subsingleton (fun x _ y _ => Subsingleton.elim x y)]
        exact zero_le
      · exact Fin.elim0 (hN0 ▸ a ⟨0, Nat.pos_of_ne_zero hd0⟩)
    have hρ_ne_top : Metric.ediam (u n) ≠ ⊤ := (lt_of_le_of_lt (hdiam n) hr_ne_top.lt_top).ne
    have hρ_pos : 0 < (Metric.ediam (u n)).toReal := ENNReal.toReal_pos hn_pos.ne' hρ_ne_top
    have hN_ge : (Metric.ediam (u n)).toReal⁻¹ ≤ (Nof n : ℝ) := by
      simp only [Nof, hn_pos, ↓reduceIte]
      exact Nat.le_ceil _
    have hinv : 1 / (Nof n : ℝ) ≤ (Metric.ediam (u n)).toReal := by
      rw [one_div]
      exact (inv_le_comm₀ (Nat.cast_pos.mpr (hNof_pos n hn_pos)) hρ_pos).mpr hN_ge
    calc Metric.ediam (piece ⟨n, a⟩)
        ≤ max (Metric.ediam (Icc (fun i => (a i : ℝ) / Nof n) (fun i => ((a i : ℝ) + 1) / Nof n)))
              (Metric.ediam (u n)) := ediam_prod_le _ _
      _ ≤ max (ENNReal.ofReal (1 / (Nof n : ℝ))) (Metric.ediam (u n)) :=
          max_le_max_right _ (ediam_subcube_le (hNof_pos n hn_pos) a)
      _ ≤ Metric.ediam (u n) := max_le
          ((ENNReal.ofReal_le_ofReal hinv).trans (by rw [ENNReal.ofReal_toReal hρ_ne_top])) le_rfl
  have hpiece_sum : ∑' p : ι, ⨆ _ : (piece p).Nonempty, Metric.ediam (piece p) ^ (d + (t : ℝ)) ≤
      (ε : ℝ≥0∞) / 2 := by
    rw [ENNReal.tsum_sigma']
    calc ∑' n : ℕ, ∑' a : Fin d → Fin (Nof n),
            ⨆ _ : (piece ⟨n, a⟩).Nonempty, Metric.ediam (piece ⟨n, a⟩) ^ (d + (t : ℝ))
        ≤ ∑' n : ℕ, (2 : ℝ≥0∞) ^ d * ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (t : ℝ) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          by_cases hn_pos : 0 < Metric.ediam (u n)
          · have hρ_ne_top : Metric.ediam (u n) ≠ ⊤ := (lt_of_le_of_lt (hdiam n) hr_ne_top.lt_top).ne
            have hρ_pos : 0 < (Metric.ediam (u n)).toReal := ENNReal.toReal_pos hn_pos.ne' hρ_ne_top
            have hρ_le_one : (Metric.ediam (u n)).toReal ≤ 1 := by
              have := (hdiam n).trans hr_le_one
              exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
            have hne_u : (u n).Nonempty := by
              by_contra he
              rw [not_nonempty_iff_eq_empty] at he
              simp [he] at hn_pos
            have hN_le : (Nof n : ℝ) ≤ 2 * (Metric.ediam (u n)).toReal⁻¹ := by
              simp only [Nof, hn_pos, ↓reduceIte]
              have hinv1 : (1 : ℝ) ≤ (Metric.ediam (u n)).toReal⁻¹ :=
                (one_le_inv₀ hρ_pos).mpr hρ_le_one
              linarith [Nat.ceil_lt_add_one (inv_nonneg.mpr hρ_pos.le)]
            rw [tsum_fintype]
            calc ∑ a : Fin d → Fin (Nof n),
                    ⨆ _ : (piece ⟨n, a⟩).Nonempty, Metric.ediam (piece ⟨n, a⟩) ^ (d + (t : ℝ))
                ≤ ∑ _a : Fin d → Fin (Nof n), Metric.ediam (u n) ^ (d + (t : ℝ)) := by
                  refine Finset.sum_le_sum fun a _ => iSup_le fun _ => ?_
                  exact ENNReal.rpow_le_rpow (hpiece_diam ⟨n, a⟩) (by positivity)
              _ = ((Nof n : ℝ≥0∞) ^ d) * Metric.ediam (u n) ^ (d + (t : ℝ)) := by
                  simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]
              _ ≤ ((2 : ℝ≥0∞) ^ d * (Metric.ediam (u n))⁻¹ ^ d) * Metric.ediam (u n) ^ (d + (t : ℝ)) := by
                  refine mlr ?_ _
                  rw [← mul_pow]
                  refine pow_le_pow_left' ?_ d
                  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hρ_ne_top,
                    ← ENNReal.ofReal_inv_of_pos hρ_pos, ← ENNReal.ofReal_ofNat,
                    ← ENNReal.ofReal_mul (by norm_num)]
                  exact ENNReal.ofReal_le_ofReal hN_le
              _ = (2 : ℝ≥0∞) ^ d * Metric.ediam (u n) ^ (t : ℝ) := by
                  have h1 : (Metric.ediam (u n))⁻¹ ^ d * Metric.ediam (u n) ^ d = 1 := by
                    rw [← mul_pow, ENNReal.inv_mul_cancel hn_pos.ne' hρ_ne_top, one_pow]
                  rw [ENNReal.rpow_add _ _ hn_pos.ne' hρ_ne_top, ENNReal.rpow_natCast,
                    mul_assoc, ← mul_assoc _ (Metric.ediam (u n) ^ d), h1, one_mul]
              _ = (2 : ℝ≥0∞) ^ d * ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (t : ℝ) := by
                  simp [hne_u]
          · have hN0 : Nof n = 0 := by simp [Nof, hn_pos]
            by_cases hd0 : d = 0
            · have h0 : Metric.ediam (u n) = 0 := le_antisymm (not_lt.mp hn_pos) zero_le
              rw [tsum_fintype]
              refine (Finset.sum_le_sum (g := fun _ => (0 : ℝ≥0∞))
                fun a _ => iSup_le fun _ => ?_).trans (by simp)
              have h1 := hpiece_diam ⟨n, a⟩
              have h2 : Metric.ediam (piece ⟨n, a⟩) = 0 := le_antisymm (h1.trans_eq h0) zero_le
              have h3 : (0 : ℝ) < (d : ℝ) + (t : ℝ) := by
                have := NNReal.coe_pos.mpr ht
                positivity
              rw [h2, ENNReal.zero_rpow_of_pos h3]
            · rw [tsum_fintype]
              haveI : IsEmpty (Fin d → Fin (Nof n)) :=
                ⟨fun f => Fin.elim0 (hN0 ▸ f ⟨0, Nat.pos_of_ne_zero hd0⟩)⟩
              simp
      _ = (2 : ℝ≥0∞) ^ d * ∑' n : ℕ, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (t : ℝ) :=
          ENNReal.tsum_mul_left
      _ ≤ (2 : ℝ≥0∞) ^ d * δ := mll hsum_lt.le _
      _ = (ε : ℝ≥0∞) / 2 := ENNReal.mul_div_cancel hc_pos.ne' hc_ne_top
  -- Combine w₀ and the encoded pieces into a single ℕ-indexed cover
  haveI : Encodable ι := by infer_instance
  let w₁ : ℕ → Set ((Fin d → ℝ) × Y) := fun k =>
    match Encodable.decode₂ ι k with
    | some p => piece p
    | none => ∅
  let w : ℕ → Set ((Fin d → ℝ) × Y) := fun k =>
    if k % 2 = 0 then w₀ (k / 2) else w₁ (k / 2)
  refine iInf_le_of_le w ?_
  refine iInf_le_of_le ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases hS_sub hy with hy0 | hy1
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov₀ ⟨hx, hy0⟩)
      exact mem_iUnion.mpr ⟨2 * k, by simp [w, hk]⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.mp (hpiece_cov ⟨hx, hy1⟩)
      refine mem_iUnion.mpr ⟨2 * Encodable.encode p + 1, ?_⟩
      simp [w, w₁, Nat.mul_add_div (by norm_num : 0 < 2), Encodable.encodek₂, hp]
  refine iInf_le_of_le ?_ ?_
  · intro k
    dsimp [w]
    split_ifs
    · exact hdiam₀ _
    · dsimp [w₁]
      cases Encodable.decode₂ ι (k / 2) with
      | none => simp
      | some p => exact (hpiece_diam p).trans ((hdiam p.1).trans (min_le_left _ _))
  · have hsplit : ∑' k, ⨆ _ : (w k).Nonempty, Metric.ediam (w k) ^ (d + (t : ℝ)) =
        (∑' k, ⨆ _ : (w₀ k).Nonempty, Metric.ediam (w₀ k) ^ (d + (t : ℝ))) +
        (∑' k, ⨆ _ : (w₁ k).Nonempty, Metric.ediam (w₁ k) ^ (d + (t : ℝ))) := by
      have hev := (tsum_even_add_odd
        (f := fun k => ⨆ _ : (w k).Nonempty, Metric.ediam (w k) ^ (d + (t : ℝ)))
        ENNReal.summable ENNReal.summable).symm
      rw [hev]
      congr 1
      · congr 1; ext k; simp [w]
      · congr 1; ext k; simp [w, Nat.mul_add_div (by norm_num : 0 < 2)]
    rw [hsplit]
    have hsum₁ : ∑' k, ⨆ _ : (w₁ k).Nonempty, Metric.ediam (w₁ k) ^ (d + (t : ℝ)) ≤
        ∑' p : ι, ⨆ _ : (piece p).Nonempty, Metric.ediam (piece p) ^ (d + (t : ℝ)) := by
      let g : ℕ → ℝ≥0∞ := fun k => ⨆ _ : (w₁ k).Nonempty, Metric.ediam (w₁ k) ^ (d + (t : ℝ))
      have hg_eq : ∑' k, g k = ∑' p : ι, g (Encodable.encode p) := by
        symm
        refine (Encodable.encode_injective (α := ι)).tsum_eq (f := g) ?_
        intro k hk
        have : ∃ p, Encodable.decode₂ ι k = some p := by
          cases hdec : Encodable.decode₂ ι k with
          | none => exfalso; simp [g, w₁, hdec] at hk
          | some p => exact ⟨p, rfl⟩
        obtain ⟨p, hp⟩ := this
        exact ⟨p, Encodable.decode₂_eq_some.mp hp⟩
      rw [hg_eq]
      refine ENNReal.tsum_le_tsum fun p => ?_
      simp [g, w₁, Encodable.encodek₂]
    calc (∑' k, ⨆ _ : (w₀ k).Nonempty, Metric.ediam (w₀ k) ^ (d + (t : ℝ))) +
          (∑' k, ⨆ _ : (w₁ k).Nonempty, Metric.ediam (w₁ k) ^ (d + (t : ℝ)))
        ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := add_le_add hsum₀.le (hsum₁.trans hpiece_sum)
      _ = (ε : ℝ≥0∞) := ENNReal.add_halves _

private lemma dimH_unitCube_prod_le {d : ℕ} {Y : Type*} [MetricSpace Y] (S : Set Y) :
    dimH (unitCube d ×ˢ S) ≤ (d : ℝ≥0∞) + dimH S := by
  borelize Y
  refine le_of_forall_gt fun a ha => ?_
  have hS_lt : dimH S < a - (d : ℝ≥0∞) := by
    by_contra hcon
    push_neg at hcon
    have hle : (d : ℝ≥0∞) + (a - (d : ℝ≥0∞)) ≤ (d : ℝ≥0∞) + dimH S := by
      exact add_le_add le_rfl hcon
    exact not_le_of_gt ha (by
      have hda : (d : ℝ≥0∞) ≤ a := le_trans (le_self_add) ha.le
      rwa [add_tsub_cancel_of_le hda] at hle)
  have hex : ∃ t : ℝ≥0, dimH S < (t : ℝ≥0∞) ∧ (d : ℝ≥0∞) + (t : ℝ≥0∞) < a := by
    have hlt := exists_between hS_lt
    obtain ⟨b, hb1, hb2⟩ := hlt
    have hb_ne_top : b ≠ ⊤ := (lt_of_lt_of_le hb2 le_top).ne
    refine ⟨b.toNNReal, by rwa [ENNReal.coe_toNNReal hb_ne_top], ?_⟩
    rw [ENNReal.coe_toNNReal hb_ne_top]
    have hda : (d : ℝ≥0∞) ≤ a := le_trans le_self_add ha.le
    exact lt_tsub_iff_left.mp hb2
  obtain ⟨t, hSt, hta⟩ := hex
  have ht_pos : 0 < t := ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hSt)
  have hμ : μH[(t : ℝ)] S = 0 := hausdorffMeasure_of_dimH_lt hSt
  have hμp := hausdorffMeasure_unitCube_prod_eq_zero (d := d) ht_pos hμ
  have hle_dt : dimH (unitCube d ×ˢ S) ≤ (d : ℝ≥0∞) + (t : ℝ≥0∞) := by
    rw [dimH_eq_iInf]
    refine iInf_le_of_le ((d : ℝ≥0) + t) ?_
    refine iInf_le_of_le ?_ (by push_cast; rfl)
    push_cast; exact hμp
  exact hle_dt.trans_lt hta

private lemma dimH_prod_open_eq {d : ℕ} {V : Set (Fin d → ℝ)} (hV : IsOpen V) (hVne : V.Nonempty)
    {Y : Type*} [MetricSpace Y] {S : Set Y} (hS : S.Nonempty) :
    dimH (V ×ˢ S) = (d : ℝ≥0∞) + dimH S := by
  refine le_antisymm ?_ ?_
  · have hcov : V ×ˢ S ⊆ ⋃ z : Fin d → ℤ,
        (fun p : (Fin d → ℝ) × Y => (p.1 + fun i => (z i : ℝ), p.2)) '' (unitCube d ×ˢ S) := by
      rintro ⟨x, y⟩ ⟨_, hy⟩
      refine mem_iUnion.mpr ⟨fun i => Int.floor (x i), (fun i => x i - Int.floor (x i), y),
        ⟨⟨fun i => sub_nonneg.mpr (Int.floor_le (x i)),
          fun i => by
            have h := Int.lt_floor_add_one (x i)
            change x i - Int.floor (x i) ≤ (1 : ℝ)
            linarith⟩, hy⟩, by ext i <;> simp⟩
    calc dimH (V ×ˢ S)
        ≤ dimH (⋃ z : Fin d → ℤ,
            (fun p : (Fin d → ℝ) × Y => (p.1 + fun i => (z i : ℝ), p.2)) '' (unitCube d ×ˢ S)) :=
          dimH_mono hcov
      _ = ⨆ z : Fin d → ℤ,
            dimH ((fun p : (Fin d → ℝ) × Y => (p.1 + fun i => (z i : ℝ), p.2)) '' (unitCube d ×ˢ S)) :=
          dimH_iUnion _
      _ ≤ (d : ℝ≥0∞) + dimH S := by
          refine iSup_le fun z => ?_
          have hiso : Isometry (fun p : (Fin d → ℝ) × Y => (p.1 + fun i => (z i : ℝ), p.2)) := by
            intro p q
            simp [Prod.edist_eq]
          rw [hiso.dimH_image]
          exact dimH_unitCube_prod_le S
  · obtain ⟨x₀, hx₀⟩ := hVne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
    let c : ℝ := r / 2
    have hc_pos : 0 < c := by positivity
    let f : (Fin d → ℝ) × Y → (Fin d → ℝ) × Y := fun p => (x₀ + c • p.1, p.2)
    have hanti : AntilipschitzWith (max (Real.toNNReal c⁻¹) 1) f := by
      intro p q
      simp only [f, Prod.edist_eq, ENNReal.coe_max, ENNReal.coe_one]
      have h1 : edist p.1 q.1 ≤ (Real.toNNReal c⁻¹ : ℝ≥0∞) * edist (x₀ + c • p.1) (x₀ + c • q.1) := by
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hc_pos.le,
          ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      refine max_le ?_ ?_
      · exact h1.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) zero_le zero_le)
      · exact (le_max_right _ _).trans
          (le_mul_of_one_le_left zero_le (le_max_right (Real.toNNReal c⁻¹ : ℝ≥0∞) 1))
    have himg : f '' (unitCube d ×ˢ S) ⊆ V ×ˢ S := by
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      refine ⟨hr_sub ?_, hy⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc_pos.le]
      have hxn : ‖x‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [show (0 : ℝ) ≤ x i from hx.1 i], hx.2 i⟩
      have : c * ‖x‖ ≤ c := by nlinarith
      change c * ‖x‖ < r
      have hcr : c = r / 2 := rfl
      linarith
    calc (d : ℝ≥0∞) + dimH S
        ≤ dimH (unitCube d ×ˢ S) := dimH_add_le_dimH_unitCube_prod hS
      _ ≤ dimH (f '' (unitCube d ×ˢ S)) := hanti.le_dimH_image _
      _ ≤ dimH (V ×ˢ S) := dimH_mono himg

/-! ### Section 2: Invariance of dimH under local C¹ diffeomorphisms -/

private lemma dimH_image_eq_of_contDiffOn_inv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    {U : Set E} {V : Set F} {f : E → F} {g : F → E} {s : Set E}
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g V)
    (hfU : ∀ x ∈ U, f x ∈ V) (hgf : ∀ x ∈ U, g (f x) = x) (hs : s ⊆ U) :
    dimH (f '' s) = dimH s := by
  refine le_antisymm ?_ ?_
  · refine dimH_image_le_of_locally_lipschitzOn fun x hx => ?_
    obtain ⟨K, t, ht, hlip⟩ := (hf.contDiffAt (hU.mem_nhds (hs hx))).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩
  · have hgf_img : g '' (f '' s) = s := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rwa [hgf y (hs hy)]
      · intro hx
        exact ⟨f x, ⟨x, hx, rfl⟩, hgf x (hs hx)⟩
    calc dimH s = dimH (g '' (f '' s)) := by rw [hgf_img]
      _ ≤ dimH (f '' s) := by
          refine dimH_image_le_of_locally_lipschitzOn (f := g) (s := f '' s) fun y hy => ?_
          obtain ⟨x, hx, rfl⟩ := hy
          obtain ⟨K, t, ht, hlip⟩ :=
            (hg.contDiffAt (hV.mem_nhds (hfU x (hs hx)))).exists_lipschitzOnWith
          exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

/-! ### Section 3: Matrix norms, Dani correspondence, P⁻ and SL(ℤ) invariance -/

private lemma norm_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) :
    ‖M.mulVec v‖ ≤ (Fintype.card κ : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Matrix.mulVec, dotProduct]
  calc ‖∑ j : κ, M i j * v j‖
      ≤ ∑ j : κ, ‖M i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : κ, ‖M i j‖ * ‖v j‖ := by simp [norm_mul]
    _ ≤ ∑ _j : κ, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
        exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
    _ = (Fintype.card κ : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, mul_assoc]

private def unip {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (LatticeIndex m n) (LatticeIndex m n) ℝ :=
  Matrix.fromBlocks 1 A 0 1

private lemma unip_det {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (unip A).det = 1 := by
  simp [unip, Matrix.det_fromBlocks_zero₂₁]

private lemma unip_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : LatticeIndex m n → ℤ) :
    (unip A).mulVec (realVector v) =
      Sum.elim (A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl))
        (realVector (v ∘ Sum.inr)) := by
  ext i
  cases i with
  | inl i =>
    simp [unip, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realVector, Matrix.one_apply,
      add_comm]
  | inr j =>
    simp [unip, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realVector, Matrix.one_apply]

private lemma norm_flow_unip_lt_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t ε : ℝ)
    (v : LatticeIndex m n → ℤ) :
    ‖fun i => flowWeight m n t i * (unip A).mulVec (realVector v) i‖ < ε ↔
      Real.exp (t / (m : ℝ)) * ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖ < ε ∧
      Real.exp (-t / (n : ℝ)) * ‖realVector (v ∘ Sum.inr)‖ < ε := by
  rw [unip_mulVec]
  constructor
  · intro h
    constructor
    · by_cases hm : m = 0
      · subst hm
        have : ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖ = 0 := by
          rw [norm_eq_zero]; ext i; exact Fin.elim0 i
        rw [this, mul_zero]
        by_contra hcon
        push_neg at hcon
        exact (not_le_of_gt (lt_of_le_of_lt (norm_nonneg _) h)) hcon
      · have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg _) h
        have hpos : 0 < Real.exp (t / (m : ℝ)) := Real.exp_pos _
        have hle : ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖ ≤
            ‖fun i => flowWeight m n t i *
              Sum.elim (A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl))
                (realVector (v ∘ Sum.inr)) i‖ / Real.exp (t / (m : ℝ)) := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          rw [le_div_iff₀' hpos]
          have hi := norm_le_pi_norm (fun k => flowWeight m n t k *
            Sum.elim (A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl))
              (realVector (v ∘ Sum.inr)) k) (.inl i)
          simpa [flowWeight, norm_mul, Real.norm_of_nonneg hpos.le] using hi
        calc Real.exp (t / (m : ℝ)) * ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖
            ≤ ‖fun i => flowWeight m n t i *
                Sum.elim (A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl))
                  (realVector (v ∘ Sum.inr)) i‖ := (le_div_iff₀' hpos).mp hle
          _ < ε := h
    · have hpos : 0 < Real.exp (-t / (n : ℝ)) := Real.exp_pos _
      have hle : ‖realVector (v ∘ Sum.inr)‖ ≤
          ‖fun i => flowWeight m n t i *
            Sum.elim (A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl))
              (realVector (v ∘ Sum.inr)) i‖ / Real.exp (-t / (n : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        rw [le_div_iff₀' hpos]
        have hj := norm_le_pi_norm (fun k => flowWeight m n t k *
          Sum.elim (A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl))
            (realVector (v ∘ Sum.inr)) k) (.inr j)
        simpa [flowWeight, norm_mul, Real.norm_of_nonneg hpos.le] using hj
      calc Real.exp (-t / (n : ℝ)) * ‖realVector (v ∘ Sum.inr)‖
          ≤ ‖fun i => flowWeight m n t i *
              Sum.elim (A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl))
                (realVector (v ∘ Sum.inr)) i‖ := (le_div_iff₀' hpos).mp hle
        _ < ε := h
  · intro ⟨h1, h2⟩
    have hε : 0 < ε := lt_of_le_of_lt (by positivity) h1
    rw [pi_norm_lt_iff hε]
    intro i
    cases i with
    | inl i =>
      have hpos : 0 < Real.exp (t / (m : ℝ)) := Real.exp_pos _
      calc ‖flowWeight m n t (.inl i) *
              (A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)) i‖
          = Real.exp (t / (m : ℝ)) *
              ‖(A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)) i‖ := by
            simp [flowWeight, norm_mul, Real.norm_of_nonneg hpos.le]
        _ ≤ Real.exp (t / (m : ℝ)) *
              ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) hpos.le
        _ < ε := h1
    | inr j =>
      have hpos : 0 < Real.exp (-t / (n : ℝ)) := Real.exp_pos _
      calc ‖flowWeight m n t (.inr j) * realVector (v ∘ Sum.inr) j‖
          = Real.exp (-t / (n : ℝ)) * ‖realVector (v ∘ Sum.inr) j‖ := by
            simp [flowWeight, norm_mul, Real.norm_of_nonneg hpos.le]
        _ ≤ Real.exp (-t / (n : ℝ)) * ‖realVector (v ∘ Sum.inr)‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) hpos.le
        _ < ε := h2

private lemma unip_mem_divergentLifts_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    unip A ∈ divergentLifts m n ↔ A ∈ singularMatrices m n := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨_, hdiv⟩ ε hε
    set δ : ℝ := min (1 / 2) (ε ^ ((m : ℝ) / ((m : ℝ) + (n : ℝ))))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hε _)
    obtain ⟨T, hT0, hT⟩ := hdiv δ hδ_pos
    refine ⟨max 1 (δ * Real.exp (T / (n : ℝ))), le_max_left _ _, fun Q hQ => ?_⟩
    have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_pos : 0 < Q := lt_of_lt_of_le one_pos hQ1
    set t : ℝ := (n : ℝ) * Real.log (Q / δ)
    have ht_ge_T : T ≤ t := by
      have h1 : δ * Real.exp (T / (n : ℝ)) ≤ Q := (le_max_right _ _).trans hQ
      have h2 : Real.exp (T / (n : ℝ)) ≤ Q / δ := (le_div_iff₀' hδ_pos).mpr h1
      have h3 : T / (n : ℝ) ≤ Real.log (Q / δ) := (Real.le_log_iff_exp_le (div_pos hQ_pos hδ_pos)).mpr h2
      exact (div_le_iff₀' hnR).mp h3
    have ht_nonneg : 0 ≤ t := hT0.trans ht_ge_T
    obtain ⟨v, hv_ne, hv_lt⟩ := hT t ht_ge_T
    obtain ⟨h1, h2⟩ := (norm_flow_unip_lt_iff A t δ v).mp hv_lt
    have hexp_n : Real.exp (t / (n : ℝ)) = Q / δ := by
      have : t / (n : ℝ) = Real.log (Q / δ) := by dsimp [t]; field_simp
      rw [this, Real.exp_log (div_pos hQ_pos hδ_pos)]
    have hexp_m : Real.exp (-t / (m : ℝ)) = (Q / δ) ^ (-(n : ℝ) / (m : ℝ)) := by
      have : -t / (m : ℝ) = Real.log (Q / δ) * (-(n : ℝ) / (m : ℝ)) := by dsimp [t]; field_simp
      rw [this, Real.rpow_def_of_pos (div_pos hQ_pos hδ_pos)]
    refine ⟨v ∘ Sum.inl, v ∘ Sum.inr, ?_, ?_, ?_⟩
    · intro hq0
      have hp_ne : v ∘ Sum.inl ≠ 0 := by
        intro hp0
        apply hv_ne
        ext i; cases i with
        | inl i => exact congr_fun hp0 i
        | inr j => exact congr_fun hq0 j
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hp_ne
      have hi1 : (1 : ℝ) ≤ |(v (.inl i) : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      have hpn : (1 : ℝ) ≤ ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖ := by
        rw [hq0]
        have hzero : realVector (0 : Fin n → ℤ) = 0 := by ext; simp [realVector]
        rw [hzero, Matrix.mulVec_zero, zero_add]
        exact hi1.trans (norm_le_pi_norm (realVector (v ∘ Sum.inl)) i)
      have hexp1 : 1 ≤ Real.exp (t / (m : ℝ)) := Real.one_le_exp (by positivity)
      have : (1 : ℝ) ≤ Real.exp (t / (m : ℝ)) *
          ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖ := by nlinarith
      have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    · have h2' : ‖realVector (v ∘ Sum.inr)‖ < δ * Real.exp (t / (n : ℝ)) := by
        have hneg : Real.exp (-t / (n : ℝ)) = (Real.exp (t / (n : ℝ)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hneg] at h2
        calc ‖realVector (v ∘ Sum.inr)‖
            = Real.exp (t / (n : ℝ)) * ((Real.exp (t / (n : ℝ)))⁻¹ * ‖realVector (v ∘ Sum.inr)‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
          _ < Real.exp (t / (n : ℝ)) * δ := mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
          _ = δ * Real.exp (t / (n : ℝ)) := mul_comm _ _
      rw [hexp_n, mul_div_cancel₀ _ hδ_pos.ne'] at h2'
      exact h2'.le
    · have h1' : ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖ <
          δ * Real.exp (-t / (m : ℝ)) := by
        have hneg : Real.exp (-t / (m : ℝ)) = (Real.exp (t / (m : ℝ)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hneg]
        calc ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖
            = (Real.exp (t / (m : ℝ)))⁻¹ * (Real.exp (t / (m : ℝ)) *
                ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
          _ < (Real.exp (t / (m : ℝ)))⁻¹ * δ := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (Real.exp_pos _))
          _ = δ * (Real.exp (t / (m : ℝ)))⁻¹ := mul_comm _ _
      rw [hexp_m] at h1'
      have hpow : δ * (Q / δ) ^ (-(n : ℝ) / (m : ℝ)) =
          δ ^ (((m : ℝ) + (n : ℝ)) / (m : ℝ)) * Q ^ (-(n : ℝ) / (m : ℝ)) := by
        have hexp : ((m : ℝ) + (n : ℝ)) / (m : ℝ) = 1 + -(-(n : ℝ) / (m : ℝ)) := by
          field_simp
        have hpos_exp : 0 < 1 + -(-(n : ℝ) / (m : ℝ)) := by
          rw [neg_div, neg_neg]; positivity
        rw [Real.div_rpow hQ_pos.le hδ_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hδ_pos.le, mul_left_comm, hexp,
          Real.rpow_one_add' hδ_pos.le hpos_exp.ne', mul_comm]
      have hδ_pow : δ ^ (((m : ℝ) + (n : ℝ)) / (m : ℝ)) ≤ ε := by
        calc δ ^ (((m : ℝ) + (n : ℝ)) / (m : ℝ))
            ≤ (ε ^ ((m : ℝ) / ((m : ℝ) + (n : ℝ)))) ^ (((m : ℝ) + (n : ℝ)) / (m : ℝ)) :=
              Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by positivity)
          _ = ε ^ (((m : ℝ) / ((m : ℝ) + (n : ℝ))) * (((m : ℝ) + (n : ℝ)) / (m : ℝ))) :=
              (Real.rpow_mul hε.le _ _).symm
          _ = ε := by
              have : ((m : ℝ) / ((m : ℝ) + (n : ℝ))) * (((m : ℝ) + (n : ℝ)) / (m : ℝ)) = 1 := by
                field_simp
              rw [this, Real.rpow_one]
      calc ‖A.mulVec (realVector (v ∘ Sum.inr)) + realVector (v ∘ Sum.inl)‖
          ≤ δ * (Q / δ) ^ (-(n : ℝ) / (m : ℝ)) := h1'.le
        _ = δ ^ (((m : ℝ) + (n : ℝ)) / (m : ℝ)) * Q ^ (-(n : ℝ) / (m : ℝ)) := hpow
        _ ≤ ε * Q ^ (-(n : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hδ_pow (Real.rpow_nonneg hQ_pos.le _)
  · intro hsing
    refine ⟨unip_det A, fun ε hε => ?_⟩
    set ε' : ℝ := (ε / 2) * (ε / 2) ^ ((n : ℝ) / (m : ℝ))
    have hε'_pos : 0 < ε' := mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨Q₀, hQ₀1, hQ₀⟩ := hsing ε' hε'_pos
    refine ⟨max 0 ((n : ℝ) * Real.log (2 * Q₀ / ε)), le_max_left _ _, fun t ht => ?_⟩
    set Q : ℝ := (ε / 2) * Real.exp (t / (n : ℝ))
    have hQ_ge : Q₀ ≤ Q := by
      have ht_log : (n : ℝ) * Real.log (2 * Q₀ / ε) ≤ t := (le_max_right _ _).trans ht
      have h1 : Real.log (2 * Q₀ / ε) ≤ t / (n : ℝ) := (le_div_iff₀' hnR).mpr ht_log
      have h2 : 2 * Q₀ / ε ≤ Real.exp (t / (n : ℝ)) :=
        (Real.log_le_iff_le_exp (by positivity)).mp h1
      calc Q₀ = (ε / 2) * (2 * Q₀ / ε) := by field_simp
        _ ≤ Q := mul_le_mul_of_nonneg_left h2 (by positivity)
    obtain ⟨p, q, hq_ne, hq_le, hpq_le⟩ := hQ₀ Q hQ_ge
    refine ⟨Sum.elim p q, ?_, ?_⟩
    · intro hv0
      apply hq_ne
      ext j
      exact congr_fun hv0 (.inr j)
    · rw [norm_flow_unip_lt_iff]
      have hcomp_l : Sum.elim p q ∘ Sum.inl = p := by ext; rfl
      have hcomp_r : Sum.elim p q ∘ Sum.inr = q := by ext; rfl
      rw [hcomp_l, hcomp_r]
      constructor
      · have hQ_pow : Q ^ (-(n : ℝ) / (m : ℝ)) =
            (ε / 2) ^ (-(n : ℝ) / (m : ℝ)) * Real.exp (-t / (m : ℝ)) := by
          dsimp [Q]
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2; field_simp
        have hcancel : Real.exp (t / (m : ℝ)) * (ε' * Q ^ (-(n : ℝ) / (m : ℝ))) = ε / 2 := by
          rw [hQ_pow]
          dsimp [ε']
          have h1 : (ε / 2) ^ ((n : ℝ) / (m : ℝ)) * (ε / 2) ^ (-(n : ℝ) / (m : ℝ)) = 1 := by
            rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero]
          have h2 : Real.exp (t / (m : ℝ)) * Real.exp (-t / (m : ℝ)) = 1 := by
            rw [← Real.exp_add, show t / (m : ℝ) + -t / (m : ℝ) = 0 by ring, Real.exp_zero]
          calc Real.exp (t / (m : ℝ)) * ((ε / 2) * (ε / 2) ^ ((n : ℝ) / (m : ℝ)) *
                  ((ε / 2) ^ (-(n : ℝ) / (m : ℝ)) * Real.exp (-t / (m : ℝ))))
              = (ε / 2) * ((ε / 2) ^ ((n : ℝ) / (m : ℝ)) * (ε / 2) ^ (-(n : ℝ) / (m : ℝ))) *
                  (Real.exp (t / (m : ℝ)) * Real.exp (-t / (m : ℝ))) := by ring
            _ = ε / 2 := by rw [h1, h2]; ring
        calc Real.exp (t / (m : ℝ)) * ‖A.mulVec (realVector q) + realVector p‖
            ≤ Real.exp (t / (m : ℝ)) * (ε' * Q ^ (-(n : ℝ) / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hpq_le (Real.exp_pos _).le
          _ = ε / 2 := hcancel
          _ < ε := by linarith
      · calc Real.exp (-t / (n : ℝ)) * ‖realVector q‖
            ≤ Real.exp (-t / (n : ℝ)) * Q := mul_le_mul_of_nonneg_left hq_le (Real.exp_pos _).le
          _ = (ε / 2) * (Real.exp (-t / (n : ℝ)) * Real.exp (t / (n : ℝ))) := by dsimp [Q]; ring
          _ = ε / 2 := by
              rw [← Real.exp_add, show -t / (n : ℝ) + t / (n : ℝ) = 0 by ring, Real.exp_zero, mul_one]
          _ < ε := by linarith

private lemma norm_flow_conj_lowerBlock_mulVec_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (G₁ : Matrix (Fin m) (Fin m) ℝ) (G₂ : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) {t : ℝ} (ht : 0 ≤ t) (w : LatticeIndex m n → ℝ) :
    ‖fun i => flowWeight m n t i * (Matrix.fromBlocks G₁ 0 C G₂).mulVec
        (fun j => (flowWeight m n t j)⁻¹ * w j) i‖ ≤
      ((m + n : ℕ) : ℝ) * ‖Matrix.fromBlocks G₁ 0 C G₂‖ * ‖w‖ := by
  let P := Matrix.fromBlocks G₁ 0 C G₂
  let M : Matrix (LatticeIndex m n) (LatticeIndex m n) ℝ :=
    fun i j => flowWeight m n t i * P i j * (flowWeight m n t j)⁻¹
  have heq : (fun i => flowWeight m n t i * P.mulVec (fun j => (flowWeight m n t j)⁻¹ * w j) i) =
      M.mulVec w := by
    ext i
    simp [M, Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum, mul_assoc]
  rw [heq]
  have hM : ‖M‖ ≤ ‖P‖ := by
    rw [Matrix.norm_le_iff (norm_nonneg P)]
    intro i j
    have hPij : ‖P i j‖ ≤ ‖P‖ := Matrix.norm_entry_le_entrywise_sup_norm P
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hpos : flowWeight m n t (.inl i) * (flowWeight m n t (.inl j))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.exp_pos _).ne'
        simpa [M, mul_right_comm _ _ (flowWeight m n t _ )⁻¹, hpos] using hPij
      | inr j =>
        simp [M, P, norm_nonneg P]
    | inr i =>
      cases j with
      | inl j =>
        have hle1 : flowWeight m n t (.inr i) * (flowWeight m n t (.inl j))⁻¹ ≤ 1 := by
          simp only [flowWeight, ← Real.exp_neg, ← Real.exp_add]
          exact Real.exp_le_one_iff.mpr (by
            have h1 : 0 ≤ t / (n : ℝ) := div_nonneg ht (Nat.cast_nonneg n)
            have h2 : 0 ≤ t / (m : ℝ) := div_nonneg ht (Nat.cast_nonneg m)
            linarith [show -t / (n : ℝ) = -(t / (n : ℝ)) by ring])
        have hpos : 0 ≤ flowWeight m n t (.inr i) * (flowWeight m n t (.inl j))⁻¹ :=
          mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Real.exp_pos _).le)
        calc ‖M (.inr i) (.inl j)‖
            = (flowWeight m n t (.inr i) * (flowWeight m n t (.inl j))⁻¹) * ‖P (.inr i) (.inl j)‖ := by
              simp [M, mul_right_comm _ _ (flowWeight m n t _ )⁻¹, norm_mul,
                Real.norm_of_nonneg hpos]
          _ ≤ 1 * ‖P‖ := mul_le_mul hle1 hPij (norm_nonneg _) zero_le_one
          _ = ‖P‖ := one_mul _
      | inr j =>
        have hpos : flowWeight m n t (.inr i) * (flowWeight m n t (.inr j))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.exp_pos _).ne'
        simpa [M, mul_right_comm _ _ (flowWeight m n t _ )⁻¹, hpos] using hPij
  calc ‖M.mulVec w‖
      ≤ (Fintype.card (LatticeIndex m n) : ℝ) * ‖M‖ * ‖w‖ := norm_mulVec_le M w
    _ = ((m + n : ℕ) : ℝ) * ‖M‖ * ‖w‖ := by simp [LatticeIndex]
    _ ≤ ((m + n : ℕ) : ℝ) * ‖P‖ * ‖w‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) (norm_nonneg _)

private lemma lowerBlock_mul_mem_divergentLifts_of_mem {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (G₁ : Matrix (Fin m) (Fin m) ℝ) (G₂ : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (hdet : G₁.det * G₂.det = 1)
    {B : Matrix (LatticeIndex m n) (LatticeIndex m n) ℝ} (hB : B ∈ divergentLifts m n) :
    Matrix.fromBlocks G₁ 0 C G₂ * B ∈ divergentLifts m n := by
  let P := Matrix.fromBlocks G₁ 0 C G₂
  have hPdet : P.det = 1 := by simp [P, Matrix.det_fromBlocks_zero₁₂, hdet]
  refine ⟨by rw [Matrix.det_mul, hPdet, hB.1, one_mul], fun ε hε => ?_⟩
  set K : ℝ := max 1 (((m + n : ℕ) : ℝ) * ‖P‖)
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨T, hT0, hT⟩ := hB.2 (ε / K) (div_pos hε hK_pos)
  refine ⟨T, hT0, fun t ht => ?_⟩
  obtain ⟨v, hv_ne, hv_lt⟩ := hT t ht
  refine ⟨v, hv_ne, ?_⟩
  let w : LatticeIndex m n → ℝ := fun j => flowWeight m n t j * B.mulVec (realVector v) j
  have hw_eq : (fun j => (flowWeight m n t j)⁻¹ * w j) = B.mulVec (realVector v) := by
    ext j
    have hpos : flowWeight m n t j ≠ 0 := by cases j <;> exact (Real.exp_pos _).ne'
    simp [w, inv_mul_cancel_left₀ hpos]
  calc ‖fun i => flowWeight m n t i * (P * B).mulVec (realVector v) i‖
      = ‖fun i => flowWeight m n t i * P.mulVec (fun j => (flowWeight m n t j)⁻¹ * w j) i‖ := by
        rw [hw_eq, Matrix.mulVec_mulVec]
    _ ≤ ((m + n : ℕ) : ℝ) * ‖P‖ * ‖w‖ :=
        norm_flow_conj_lowerBlock_mulVec_le hm hn G₁ G₂ C (hT0.trans ht) w
    _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hv_lt hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

private lemma lowerBlock_mul_mem_divergentLifts_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (G₁ : Matrix (Fin m) (Fin m) ℝ) (G₂ : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (hdet : G₁.det * G₂.det = 1)
    (B : Matrix (LatticeIndex m n) (LatticeIndex m n) ℝ) :
    Matrix.fromBlocks G₁ 0 C G₂ * B ∈ divergentLifts m n ↔ B ∈ divergentLifts m n := by
  constructor
  · intro hPB
    have hG₁ : IsUnit G₁.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
    have hG₂ : IsUnit G₂.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
    have hinv_det : G₁⁻¹.det * G₂⁻¹.det = 1 := by
      rw [Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        ← mul_inv, hdet, inv_one]
    have hPinv : Matrix.fromBlocks G₁⁻¹ 0 (-G₂⁻¹ * C * G₁⁻¹) G₂⁻¹ *
        Matrix.fromBlocks G₁ 0 C G₂ = 1 := by
      simp [Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul G₁ hG₁,
        Matrix.nonsing_inv_mul G₂ hG₂, Matrix.mul_assoc, Matrix.mul_nonsing_inv G₁ hG₁]
    have h := lowerBlock_mul_mem_divergentLifts_of_mem hm hn G₁⁻¹ G₂⁻¹ (-G₂⁻¹ * C * G₁⁻¹) hinv_det hPB
    rwa [← Matrix.mul_assoc, hPinv, Matrix.one_mul] at h
  · exact lowerBlock_mul_mem_divergentLifts_of_mem hm hn G₁ G₂ C hdet

private lemma mul_right_int_sl_mem_divergentLifts_iff {m n : ℕ}
    (γ : Matrix (LatticeIndex m n) (LatticeIndex m n) ℤ) (hγ : γ.det = 1)
    (B : Matrix (LatticeIndex m n) (LatticeIndex m n) ℝ) :
    B * γ.map (Int.cast : ℤ → ℝ) ∈ divergentLifts m n ↔ B ∈ divergentLifts m n := by
  let γR : Matrix (LatticeIndex m n) (LatticeIndex m n) ℝ := γ.map (Int.cast : ℤ → ℝ)
  have hγR_det : γR.det = 1 := by
    have := (RingHom.map_det (Int.castRingHom ℝ) γ).symm
    simpa [γR, hγ] using this
  have hmulVec_cast : ∀ v : LatticeIndex m n → ℤ,
      γR.mulVec (realVector v) = realVector (γ.mulVec v) := by
    intro v; ext i
    simp [γR, realVector, Matrix.mulVec, dotProduct]
  have hunit : IsUnit γ.det := by rw [hγ]; exact isUnit_one
  constructor
  · rintro ⟨hdet, hdiv⟩
    refine ⟨by rw [Matrix.det_mul, hγR_det, mul_one] at hdet; exact hdet, fun ε hε => ?_⟩
    obtain ⟨T, hT0, hT⟩ := hdiv ε hε
    refine ⟨T, hT0, fun t ht => ?_⟩
    obtain ⟨v, hv_ne, hv_lt⟩ := hT t ht
    refine ⟨γ.mulVec v, ?_, ?_⟩
    · intro h0
      apply hv_ne
      have := congr_arg (γ⁻¹.mulVec) h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul γ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    · rwa [← hmulVec_cast, Matrix.mulVec_mulVec]
  · rintro ⟨hdet, hdiv⟩
    refine ⟨by rw [Matrix.det_mul, hdet, hγR_det, mul_one], fun ε hε => ?_⟩
    obtain ⟨T, hT0, hT⟩ := hdiv ε hε
    refine ⟨T, hT0, fun t ht => ?_⟩
    obtain ⟨v, hv_ne, hv_lt⟩ := hT t ht
    refine ⟨γ⁻¹.mulVec v, ?_, ?_⟩
    · intro h0
      apply hv_ne
      have := congr_arg (γ.mulVec) h0
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv γ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    · have heq : (B * γ.map (Int.cast : ℤ → ℝ)).mulVec (realVector (γ⁻¹.mulVec v)) =
          B.mulVec (realVector v) := by
        change (B * γR).mulVec (realVector (γ⁻¹.mulVec v)) = B.mulVec (realVector v)
        rw [← Matrix.mulVec_mulVec, hmulVec_cast, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv γ hunit, Matrix.one_mulVec]
      rw [heq]
      exact hv_lt

/-! ### Section 4: Smooth Bruhat chart and finite SL(ℤ) cover -/

private def matrixToPiCLE (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix ι κ ℝ ≃L[ℝ] (ι → κ → ℝ) :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := fun M i j => M i j
      invFun := fun f i j => f i j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun M => by
        change ‖(fun i j => M i j : ι → κ → ℝ)‖ = ‖M‖
        rfl }

private lemma contDiffOn_matrix_iff {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] {U : Set E} {f : E → Matrix ι κ ℝ} :
    ContDiffOn ℝ 1 f U ↔ ∀ i j, ContDiffOn ℝ 1 (fun x => f x i j) U := by
  let e := matrixToPiCLE ι κ
  constructor
  · intro hf i j
    have hpi : ContDiffOn ℝ 1 (fun x => e (f x)) U := e.contDiff.comp_contDiffOn hf
    exact ((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (κ → ℝ) i)).comp_contDiffOn hpi
  · intro h
    have hpi : ContDiffOn ℝ 1 (fun x => e (f x)) U := by
      rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
      exact h i j
    have := e.symm.contDiff.comp_contDiffOn hpi
    change ContDiffOn ℝ 1 (fun x => e.symm (e (f x))) U at this
    simpa only [e.symm_apply_apply] using this

private lemma contDiff_matrix_iff {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → Matrix ι κ ℝ} :
    ContDiff ℝ 1 f ↔ ∀ i j, ContDiff ℝ 1 (fun x => f x i j) := by
  simp_rw [← contDiffOn_univ, contDiffOn_matrix_iff]

private lemma contDiffOn_matrix_entry {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] {U : Set E} {f : E → Matrix ι κ ℝ}
    (hf : ContDiffOn ℝ 1 f U) (i : ι) (j : κ) :
    ContDiffOn ℝ 1 (fun x => f x i j) U :=
  contDiffOn_matrix_iff.mp hf i j

private lemma contDiff_matrix_entry {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → Matrix ι κ ℝ}
    (hf : ContDiff ℝ 1 f) (i : ι) (j : κ) :
    ContDiff ℝ 1 (fun x => f x i j) :=
  contDiff_matrix_iff.mp hf i j

private lemma contDiffOn_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {U : Set E} {f : E → Matrix ι ι ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 (fun x => (f x).det) U := by
  have heq : (fun x => (f x).det) =
      fun x => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, f x (σ i) i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  have hprod : ∀ s : Finset ι, ContDiffOn ℝ 1 (fun x => ∏ i ∈ s, f x (σ i) i) U := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : E => (1 : ℝ)) U)
    | cons a s ha ih =>
      simp_rw [Finset.prod_cons]
      exact (contDiffOn_matrix_entry hf (σ a) a).mul ih
  exact hprod Finset.univ

private lemma contDiffOn_matrix_inv {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {U : Set E} {f : E → Matrix ι ι ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hdet : ∀ x ∈ U, (f x).det ≠ 0) :
    ContDiffOn ℝ 1 (fun x => (f x)⁻¹) U := by
  rw [contDiffOn_matrix_iff]
  intro i j
  have heq : (fun x => (f x)⁻¹ i j) =
      fun x => (f x).det⁻¹ * (Matrix.updateRow (f x) j (Pi.single i 1)).det := by
    ext x
    simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  refine ContDiffOn.mul ((contDiffOn_matrix_det hf).inv hdet) ?_
  refine contDiffOn_matrix_det ?_
  rw [contDiffOn_matrix_iff]
  intro r c
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hr]
    exact contDiffOn_matrix_entry hf r c

private abbrev Coord (m n : ℕ) :=
  {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)} ⊕
    (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin (m + 1))

private def M0 {m n : ℕ} (c : Coord m n → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => if h : (i, j) = (0, 0) then 0 else c (.inl ⟨(i, j), h⟩)

private def G2 {m n : ℕ} (c : Coord m n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => c (.inr (.inl (i, j)))

private def Cmat {m n : ℕ} (c : Coord m n → ℝ) : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
  fun i j => c (.inr (.inr (i, j)))

private def cof00 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  (M.submatrix Fin.succ Fin.succ).det

private def put00 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => if i = 0 ∧ j = 0 then x else M i j

private lemma det_put00 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : ℝ) :
    (put00 M x).det = M.det + (x - M 0 0) * cof00 M := by
  rw [Matrix.det_succ_row_zero (put00 M x), Matrix.det_succ_row_zero M]
  have hsub : ∀ j : Fin (m + 1),
      (put00 M x).submatrix Fin.succ j.succAbove = M.submatrix Fin.succ j.succAbove := by
    intro j; ext i k
    simp [put00, Fin.succ_ne_zero]
  simp_rw [hsub]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∀ j : Fin m, put00 M x 0 j.succ = M 0 j.succ := fun j => by
    simp [put00, Fin.succ_ne_zero]
  simp_rw [htail]
  have hhead : put00 M x 0 0 = x := by simp [put00]
  rw [hhead]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, cof00]
  ring

private noncomputable def G1 {m n : ℕ} (c : Coord m n → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  put00 (M0 c) (((G2 c).det⁻¹ - (M0 c).det) / cof00 (M0 c))

private lemma cof00_G1 {m n : ℕ} (c : Coord m n → ℝ) :
    cof00 (G1 c) = cof00 (M0 c) := by
  unfold cof00 G1
  congr 1

private lemma det_G1_mul_det_G2 {m n : ℕ} (c : Coord m n → ℝ)
    (hcof : cof00 (M0 c) ≠ 0) (hG2 : (G2 c).det ≠ 0) :
    (G1 c).det * (G2 c).det = 1 := by
  have hM00 : M0 c 0 0 = 0 := by simp [M0]
  rw [G1, det_put00, hM00, sub_zero, div_mul_cancel₀ _ hcof, add_sub_cancel,
    inv_mul_cancel₀ hG2]

private def chartDomain (m n : ℕ) : Set (Coord m n → ℝ) :=
  {c | cof00 (M0 c) ≠ 0 ∧ (G2 c).det ≠ 0}

private lemma isOpen_chartDomain (m n : ℕ) : IsOpen (chartDomain m n) := by
  have hM0 : ContDiff ℝ 1 (M0 (m := m) (n := n)) := by
    rw [contDiff_matrix_iff]; intro i j
    dsimp [M0]; split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℝ ℝ _
  have hG2 : ContDiff ℝ 1 (G2 (m := m) (n := n)) := by
    rw [contDiff_matrix_iff]; intro i j
    exact contDiff_apply ℝ ℝ _
  have hc1 : Continuous (fun c : Coord m n → ℝ => cof00 (M0 c)) := by
    have hsub : ContDiffOn ℝ 1 (fun c : Coord m n → ℝ => (M0 c).submatrix Fin.succ Fin.succ) univ := by
      rw [contDiffOn_matrix_iff]; intro i j
      exact (contDiff_matrix_entry hM0 i.succ j.succ).contDiffOn
    exact continuousOn_univ.mp (contDiffOn_matrix_det hsub).continuousOn
  have hc2 : Continuous (fun c : Coord m n → ℝ => (G2 c).det) :=
    continuousOn_univ.mp (contDiffOn_matrix_det hG2.contDiffOn).continuousOn
  exact (isOpen_ne.preimage hc1).inter (isOpen_ne.preimage hc2)

private lemma nonempty_chartDomain (m n : ℕ) : (chartDomain m n).Nonempty := by
  let c : Coord m n → ℝ := fun
    | .inl ⟨(i, j), _⟩ => if i = j then 1 else 0
    | .inr (.inl (i, j)) => if i = j then 1 else 0
    | .inr (.inr _) => 0
  refine ⟨c, ?_, ?_⟩
  · have : (M0 c).submatrix Fin.succ Fin.succ = 1 := by
      ext i j; simp [M0, c, Fin.succ_ne_zero, Matrix.one_apply, Fin.succ_inj]
    simp [cof00, this]
  · have : G2 c = 1 := by ext i j; simp [G2, c, Matrix.one_apply]
    simp [this]

private noncomputable def bruhatPhi (m n : ℕ) :
    (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ →
      Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ :=
  fun ⟨c, A⟩ => Matrix.fromBlocks (G1 c) 0 (Cmat c) (G2 c) * unip A

private noncomputable def bruhatPsi (m n : ℕ) :
    Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ →
      (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  fun B =>
    let B₁₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := B.submatrix Sum.inl Sum.inl
    let B₁₂ : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ := B.submatrix Sum.inl Sum.inr
    let B₂₁ : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ := B.submatrix Sum.inr Sum.inl
    let B₂₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := B.submatrix Sum.inr Sum.inr
    let G2B := B₂₂ - B₂₁ * B₁₁⁻¹ * B₁₂
    (fun
      | .inl ⟨(i, j), _⟩ => B₁₁ i j
      | .inr (.inl (i, j)) => G2B i j
      | .inr (.inr (i, j)) => B₂₁ i j,
     B₁₁⁻¹ * B₁₂)

private def chartTarget (m n : ℕ) :
    Set (Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ) :=
  {B | (B.submatrix Sum.inl Sum.inl).det ≠ 0 ∧ cof00 (B.submatrix Sum.inl Sum.inl) ≠ 0}

private lemma isOpen_chartTarget (m n : ℕ) : IsOpen (chartTarget m n) := by
  have hB11 : ContDiff ℝ 1
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        B.submatrix Sum.inl Sum.inl) := by
    rw [contDiff_matrix_iff]; intro i j
    exact contDiff_matrix_entry contDiff_id (Sum.inl i) (Sum.inl j)
  have hc1 : Continuous
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        (B.submatrix Sum.inl Sum.inl).det) :=
    continuousOn_univ.mp (contDiffOn_matrix_det hB11.contDiffOn).continuousOn
  have hc2 : Continuous
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        cof00 (B.submatrix Sum.inl Sum.inl)) := by
    have hsub : ContDiffOn ℝ 1
        (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
          (B.submatrix Sum.inl Sum.inl).submatrix Fin.succ Fin.succ) univ := by
      rw [contDiffOn_matrix_iff]; intro i j
      exact (contDiff_matrix_entry hB11 i.succ j.succ).contDiffOn
    exact continuousOn_univ.mp (contDiffOn_matrix_det hsub).continuousOn
  exact (isOpen_ne.preimage hc1).inter (isOpen_ne.preimage hc2)

private lemma contDiffOn_bruhatPhi (m n : ℕ) :
    ContDiffOn ℝ 1 (bruhatPhi m n) (chartDomain m n ×ˢ univ) := by
  have hM0 : ContDiffOn ℝ 1
      (fun p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ => M0 p.1)
      (chartDomain m n ×ˢ univ) := by
    rw [contDiffOn_matrix_iff]; intro i j
    dsimp [M0]; split_ifs
    · exact contDiffOn_const
    · exact ((contDiff_apply ℝ ℝ _).comp contDiff_fst).contDiffOn
  have hG2 : ContDiffOn ℝ 1
      (fun p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ => G2 p.1)
      (chartDomain m n ×ˢ univ) := by
    rw [contDiffOn_matrix_iff]; intro i j
    exact ((contDiff_apply ℝ ℝ _).comp contDiff_fst).contDiffOn
  have hC : ContDiffOn ℝ 1
      (fun p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ => Cmat p.1)
      (chartDomain m n ×ˢ univ) := by
    rw [contDiffOn_matrix_iff]; intro i j
    exact ((contDiff_apply ℝ ℝ _).comp contDiff_fst).contDiffOn
  have hA : ContDiffOn ℝ 1
      (fun p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ => p.2)
      (chartDomain m n ×ˢ univ) := contDiff_snd.contDiffOn
  have hG1 : ContDiffOn ℝ 1
      (fun p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ => G1 p.1)
      (chartDomain m n ×ˢ univ) := by
    have hcof_cd : ContDiffOn ℝ 1
        (fun p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ => cof00 (M0 p.1))
        (chartDomain m n ×ˢ univ) := by
      refine contDiffOn_matrix_det ?_
      rw [contDiffOn_matrix_iff]; intro i j
      exact contDiffOn_matrix_entry hM0 i.succ j.succ
    have hx_cd : ContDiffOn ℝ 1
        (fun p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ =>
          ((G2 p.1).det⁻¹ - (M0 p.1).det) / cof00 (M0 p.1))
        (chartDomain m n ×ˢ univ) :=
      (((contDiffOn_matrix_det hG2).inv fun p hp => hp.1.2).sub
        (contDiffOn_matrix_det hM0)).div hcof_cd fun p hp => hp.1.1
    rw [contDiffOn_matrix_iff]; intro i j
    dsimp [G1, put00]; split_ifs
    · exact hx_cd
    · exact contDiffOn_matrix_entry hM0 i j
  rw [contDiffOn_matrix_iff]; intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have heq : (fun p => bruhatPhi m n p (.inl i) (.inl j)) = fun p => G1 p.1 i j := by
        ext p; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply]
      rw [heq]
      exact contDiffOn_matrix_entry hG1 i j
    | inr j =>
      have heq : (fun p => bruhatPhi m n p (.inl i) (.inr j)) =
          fun p => ∑ k : Fin (m + 1), G1 p.1 i k * p.2 k j := by
        ext p; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply, Matrix.mul_apply]
      rw [heq]
      exact ContDiffOn.sum fun k _ =>
        (contDiffOn_matrix_entry hG1 i k).mul (contDiffOn_matrix_entry hA k j)
  | inr i =>
    cases j with
    | inl j =>
      have heq : (fun p => bruhatPhi m n p (.inr i) (.inl j)) = fun p => Cmat p.1 i j := by
        ext p; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply]
      rw [heq]
      exact contDiffOn_matrix_entry hC i j
    | inr j =>
      have heq : (fun p => bruhatPhi m n p (.inr i) (.inr j)) =
          fun p => (∑ k : Fin (m + 1), Cmat p.1 i k * p.2 k j) + G2 p.1 i j := by
        ext p; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply, Matrix.mul_apply, Matrix.one_apply]
      rw [heq]
      exact (ContDiffOn.sum fun k _ =>
        (contDiffOn_matrix_entry hC i k).mul (contDiffOn_matrix_entry hA k j)).add
        (contDiffOn_matrix_entry hG2 i j)

private lemma contDiffOn_bruhatPsi (m n : ℕ) :
    ContDiffOn ℝ 1 (bruhatPsi m n) (chartTarget m n) := by
  have hB11 : ContDiffOn ℝ 1
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        B.submatrix Sum.inl Sum.inl) (chartTarget m n) := by
    rw [contDiffOn_matrix_iff]; intro i j
    exact contDiffOn_matrix_entry contDiffOn_id (Sum.inl i) (Sum.inl j)
  have hB12 : ContDiffOn ℝ 1
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        B.submatrix Sum.inl Sum.inr) (chartTarget m n) := by
    rw [contDiffOn_matrix_iff]; intro i j
    exact contDiffOn_matrix_entry contDiffOn_id (Sum.inl i) (Sum.inr j)
  have hB21 : ContDiffOn ℝ 1
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        B.submatrix Sum.inr Sum.inl) (chartTarget m n) := by
    rw [contDiffOn_matrix_iff]; intro i j
    exact contDiffOn_matrix_entry contDiffOn_id (Sum.inr i) (Sum.inl j)
  have hB22 : ContDiffOn ℝ 1
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        B.submatrix Sum.inr Sum.inr) (chartTarget m n) := by
    rw [contDiffOn_matrix_iff]; intro i j
    exact contDiffOn_matrix_entry contDiffOn_id (Sum.inr i) (Sum.inr j)
  have hinv := contDiffOn_matrix_inv hB11 fun B hB => hB.1
  have hA : ContDiffOn ℝ 1
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        (B.submatrix Sum.inl Sum.inl)⁻¹ * B.submatrix Sum.inl Sum.inr) (chartTarget m n) := by
    rw [contDiffOn_matrix_iff]; intro i j
    have heq : (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        ((B.submatrix Sum.inl Sum.inl)⁻¹ * B.submatrix Sum.inl Sum.inr) i j) =
      fun B => ∑ k : Fin (m + 1), (B.submatrix Sum.inl Sum.inl)⁻¹ i k *
        B.submatrix Sum.inl Sum.inr k j := by
      ext B; simp [Matrix.mul_apply]
    rw [heq]
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_matrix_entry hinv i k).mul (contDiffOn_matrix_entry hB12 k j)
  have hG2 : ContDiffOn ℝ 1
      (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        B.submatrix Sum.inr Sum.inr -
        B.submatrix Sum.inr Sum.inl * (B.submatrix Sum.inl Sum.inl)⁻¹ * B.submatrix Sum.inl Sum.inr)
      (chartTarget m n) := by
    rw [contDiffOn_matrix_iff]; intro i j
    have heq : (fun B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ =>
        (B.submatrix Sum.inr Sum.inr -
        B.submatrix Sum.inr Sum.inl * (B.submatrix Sum.inl Sum.inl)⁻¹ *
          B.submatrix Sum.inl Sum.inr) i j) =
      fun B => B.submatrix Sum.inr Sum.inr i j -
        ∑ k : Fin (m + 1), B.submatrix Sum.inr Sum.inl i k *
          ((B.submatrix Sum.inl Sum.inl)⁻¹ * B.submatrix Sum.inl Sum.inr) k j := by
      ext B; simp [Matrix.mul_assoc, Matrix.mul_apply]
    rw [heq]
    exact (contDiffOn_matrix_entry hB22 i j).sub (ContDiffOn.sum fun k _ =>
      (contDiffOn_matrix_entry hB21 i k).mul (contDiffOn_matrix_entry hA k j))
  refine ContDiffOn.prodMk ?_ hA
  rw [contDiffOn_pi]; intro q
  rcases q with ⟨⟨i, j⟩, _⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  · exact contDiffOn_matrix_entry hB11 i j
  · exact contDiffOn_matrix_entry hG2 i j
  · exact contDiffOn_matrix_entry hB21 i j

private lemma bruhatPhi_mem_chartTarget {m n : ℕ}
    {p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ}
    (hp : p.1 ∈ chartDomain m n) :
    bruhatPhi m n p ∈ chartTarget m n := by
  have hsub : (bruhatPhi m n p).submatrix Sum.inl Sum.inl = G1 p.1 := by
    ext i j; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply]
  rw [chartTarget, mem_setOf_eq, hsub, cof00_G1]
  exact ⟨left_ne_zero_of_mul_eq_one (det_G1_mul_det_G2 p.1 hp.1 hp.2), hp.1⟩

private lemma bruhatPsi_bruhatPhi {m n : ℕ}
    {p : (Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ}
    (hp : p.1 ∈ chartDomain m n) :
    bruhatPsi m n (bruhatPhi m n p) = p := by
  rcases p with ⟨c, A⟩
  have hG1_unit : IsUnit (G1 c).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (det_G1_mul_det_G2 c hp.1 hp.2))
  have h11 : (bruhatPhi m n (c, A)).submatrix Sum.inl Sum.inl = G1 c := by
    ext i j; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply]
  have h12 : (bruhatPhi m n (c, A)).submatrix Sum.inl Sum.inr = G1 c * A := by
    ext i j; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply]
  have h21 : (bruhatPhi m n (c, A)).submatrix Sum.inr Sum.inl = Cmat c := by
    ext i j; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply]
  have h22 : (bruhatPhi m n (c, A)).submatrix Sum.inr Sum.inr = Cmat c * A + G2 c := by
    ext i j; simp [bruhatPhi, unip, Matrix.fromBlocks_multiply]
  ext
  · rename_i q
    simp only [bruhatPsi, h11, h12, h21, h22]
    rcases q with ⟨⟨i, j⟩, hij⟩ | (⟨i, j⟩ | ⟨i, j⟩)
    · have hne : ¬ (i = 0 ∧ j = 0) := fun ⟨hi, hj⟩ => hij (Prod.ext hi hj)
      simp [G1, put00, M0, hne, hij]
    · rw [Matrix.mul_assoc, show (G1 c)⁻¹ * (G1 c * A) = A by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (G1 c) hG1_unit, Matrix.one_mul]]
      simp [G2]
    · simp [Cmat]
  · rename_i i j
    simp only [bruhatPsi, h11, h12]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (G1 c) hG1_unit, Matrix.one_mul]

private lemma bruhatPhi_bruhatPsi {m n : ℕ}
    {B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ}
    (hB : B ∈ chartTarget m n) (hdet : B.det = 1) :
    bruhatPhi m n (bruhatPsi m n B) = B := by
  let B₁₁ := B.submatrix Sum.inl Sum.inl
  let B₁₂ := B.submatrix Sum.inl Sum.inr
  let B₂₁ := B.submatrix Sum.inr Sum.inl
  let B₂₂ := B.submatrix Sum.inr Sum.inr
  let G2B := B₂₂ - B₂₁ * B₁₁⁻¹ * B₁₂
  have hB11_unit : IsUnit B₁₁.det := isUnit_iff_ne_zero.mpr hB.1
  have hschur : B₁₁.det * G2B.det = 1 := by
    have hBeq : B = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
      ext i j; cases i <;> cases j <;> rfl
    have hfac : B = Matrix.fromBlocks B₁₁ 0 B₂₁ G2B * unip (B₁₁⁻¹ * B₁₂) := by
      rw [hBeq, unip, Matrix.fromBlocks_multiply]
      simp [G2B, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B₁₁ hB11_unit]
    have hd := congr_arg Matrix.det hfac
    rw [hdet, Matrix.det_mul, unip_det, mul_one, Matrix.det_fromBlocks_zero₁₂] at hd
    exact hd.symm
  have hG1_eq : G1 (bruhatPsi m n B).1 = B₁₁ := by
    have hM0_eq : M0 (bruhatPsi m n B).1 = put00 B₁₁ 0 := by
      ext i j
      by_cases h : (i, j) = (0, 0)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [M0, put00]
      · have hne : ¬ (i = 0 ∧ j = 0) := fun ⟨hi, hj⟩ => h (Prod.ext hi hj)
        simp [M0, put00, bruhatPsi, h, hne, B₁₁]
    have hcof_eq : cof00 (M0 (bruhatPsi m n B).1) = cof00 B₁₁ := by
      rw [hM0_eq]; unfold cof00; congr 1
    have hG2_eq : G2 (bruhatPsi m n B).1 = G2B := by
      ext i j; simp [G2, bruhatPsi, G2B, B₁₁, B₁₂, B₂₁, B₂₂]
    have hdet_rel : (put00 B₁₁ 0).det = B₁₁.det - B₁₁ 0 0 * cof00 B₁₁ := by
      rw [det_put00]; ring
    have hinv_eq : G2B.det⁻¹ = B₁₁.det :=
      inv_eq_of_mul_eq_one_left hschur
    have hval : ((G2 (bruhatPsi m n B).1).det⁻¹ - (M0 (bruhatPsi m n B).1).det) /
        cof00 (M0 (bruhatPsi m n B).1) = B₁₁ 0 0 := by
      rw [hG2_eq, hcof_eq, hM0_eq, hinv_eq, hdet_rel]
      have : B₁₁.det - (B₁₁.det - B₁₁ 0 0 * cof00 B₁₁) = B₁₁ 0 0 * cof00 B₁₁ := by ring
      rw [this, mul_div_cancel_right₀ _ hB.2]
    ext i j
    rw [G1, hval, hM0_eq]
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp [put00]
    · simp [put00, h]
  have hG2_eq : G2 (bruhatPsi m n B).1 = G2B := by
    ext i j; simp [G2, bruhatPsi, G2B, B₁₁, B₁₂, B₂₁, B₂₂]
  have hC_eq : Cmat (bruhatPsi m n B).1 = B₂₁ := by
    ext i j; simp [Cmat, bruhatPsi, B₂₁]
  have hA_eq : (bruhatPsi m n B).2 = B₁₁⁻¹ * B₁₂ := rfl
  rw [bruhatPhi, hG1_eq, hG2_eq, hC_eq, hA_eq, unip, Matrix.fromBlocks_multiply]
  have hBeq : B = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    ext i j; cases i <;> cases j <;> rfl
  rw [hBeq]
  simp [G2B, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B₁₁ hB11_unit]

private lemma bruhatPsi_mem_chartDomain {m n : ℕ}
    {B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ}
    (hB : B ∈ chartTarget m n) (hdet : B.det = 1) :
    (bruhatPsi m n B).1 ∈ chartDomain m n := by
  let B₁₁ := B.submatrix Sum.inl Sum.inl
  let B₁₂ := B.submatrix Sum.inl Sum.inr
  let B₂₁ := B.submatrix Sum.inr Sum.inl
  let B₂₂ := B.submatrix Sum.inr Sum.inr
  let G2B := B₂₂ - B₂₁ * B₁₁⁻¹ * B₁₂
  have hB11_unit : IsUnit B₁₁.det := isUnit_iff_ne_zero.mpr hB.1
  refine ⟨?_, ?_⟩
  · have : (M0 (bruhatPsi m n B).1).submatrix Fin.succ Fin.succ = B₁₁.submatrix Fin.succ Fin.succ := by
      ext i j; simp [M0, bruhatPsi, Fin.succ_ne_zero, B₁₁]
    rw [cof00, this]; exact hB.2
  · have hG2_eq : G2 (bruhatPsi m n B).1 = G2B := by
      ext i j; simp [G2, bruhatPsi, G2B, B₁₁, B₁₂, B₂₁, B₂₂]
    rw [hG2_eq]
    have hBeq : B = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
      ext i j; cases i <;> cases j <;> rfl
    have hfac : B = Matrix.fromBlocks B₁₁ 0 B₂₁ G2B * unip (B₁₁⁻¹ * B₁₂) := by
      rw [hBeq, unip, Matrix.fromBlocks_multiply]
      simp [G2B, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B₁₁ hB11_unit]
    have hd := congr_arg Matrix.det hfac
    rw [hdet, Matrix.det_mul, unip_det, mul_one, Matrix.det_fromBlocks_zero₁₂] at hd
    exact right_ne_zero_of_mul_eq_one hd.symm

private def signedPerm (m n : ℕ) (σ : Equiv.Perm (LatticeIndex (m + 1) (n + 1))) :
    Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℤ :=
  fun i j => if i = σ j then (if j = .inl 0 then (Equiv.Perm.sign σ : ℤ) else 1) else 0

private lemma signedPerm_det (m n : ℕ) (σ : Equiv.Perm (LatticeIndex (m + 1) (n + 1))) :
    (signedPerm m n σ).det = 1 := by
  have heq : signedPerm m n σ =
      Matrix.submatrix (Matrix.diagonal fun j =>
        if j = (.inl 0 : LatticeIndex (m + 1) (n + 1)) then (Equiv.Perm.sign σ : ℤ) else 1)
        σ.symm id := by
    ext i j
    simp only [signedPerm, Matrix.submatrix_apply, id_eq, Matrix.diagonal]
    by_cases h : i = σ j
    · subst h; simp
    · simp [h, Equiv.symm_apply_eq]
  rw [heq]
  have hd : (Matrix.submatrix
      (Matrix.diagonal fun j : LatticeIndex (m + 1) (n + 1) =>
        if j = .inl 0 then (Equiv.Perm.sign σ : ℤ) else 1) σ.symm id).det =
      (Equiv.Perm.sign σ.symm : ℤ) *
        (Matrix.diagonal fun j : LatticeIndex (m + 1) (n + 1) =>
          if j = .inl 0 then (Equiv.Perm.sign σ : ℤ) else 1).det := by
    simpa [Units.smul_def] using Matrix.det_permute σ.symm
      (Matrix.diagonal fun j : LatticeIndex (m + 1) (n + 1) =>
        if j = .inl 0 then (Equiv.Perm.sign σ : ℤ) else 1)
  rw [hd, Matrix.det_diagonal, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    Equiv.Perm.sign_symm]
  have hsq : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := Int.units_mul_self _
  rw [← Units.val_mul, hsq, Units.val_one]

private lemma exists_perm_mem_chartTarget {m n : ℕ}
    {B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ}
    (hdet : B.det = 1) :
    ∃ σ : Equiv.Perm (LatticeIndex (m + 1) (n + 1)),
      B * (signedPerm m n σ).map (Int.cast : ℤ → ℝ) ∈ chartTarget m n := by
  -- Step 1: columns of the top (m+1) rows span Fin (m+1) → ℝ
  let col : LatticeIndex (m + 1) (n + 1) → (Fin (m + 1) → ℝ) := fun j i => B (.inl i) j
  have hspan : Submodule.span ℝ (Set.range col) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span ℝ (Set.range col) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    let c : Fin (m + 1) → ℝ := fun i => f (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hf_ne
      apply LinearMap.ext; intro x
      have hx : x = ∑ i : Fin (m + 1), x i • Pi.single i (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      rw [hx, map_sum]
      simp [show ∀ i, f (Pi.single i 1) = 0 from fun i => congr_fun hc0 i]
    let w : LatticeIndex (m + 1) (n + 1) → ℝ := Sum.elim c 0
    have hw_ne : w ≠ 0 := fun hw0 => hc_ne (by ext i; exact congr_fun hw0 (.inl i))
    have hBt : B.transpose.mulVec w = 0 := by
      ext j
      have hcol_mem : col j ∈ Submodule.span ℝ (Set.range col) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hf0 : f (col j) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) hcol_mem
        rw [hf_ker] at this
        simpa using this
      have hsum : col j = ∑ i : Fin (m + 1), col j i • Pi.single i (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      rw [hsum, map_sum] at hf0
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w, col, c, mul_comm,
        Matrix.transpose_apply] at hf0 ⊢
      exact hf0
    have hB_unit : IsUnit B.transpose.det := by rw [Matrix.det_transpose, hdet]; exact isUnit_one
    have := congr_arg B.transpose⁻¹.mulVec hBt
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B.transpose hB_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact hw_ne this
  -- Step 2: extract a basis of Fin (m+1) → ℝ from columns
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent ℝ (Set.range col)
  let hbasis := Module.Basis.mk hli_s (by
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hspan_s, hspan])
  haveI : Fintype s := ((Set.finite_range col).subset hs_sub).fintype
  have hcard : Fintype.card s = m + 1 := by
    rw [← Module.finrank_eq_card_basis hbasis, Module.finrank_pi, Fintype.card_fin]
  let e : Fin (m + 1) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let b : Fin (m + 1) → LatticeIndex (m + 1) (n + 1) :=
    fun k => (hs_sub (e k).2).choose
  have hb_col : ∀ k, col (b k) = (e k).1 := fun k => (hs_sub (e k).2).choose_spec
  have hb_inj : Function.Injective b := by
    intro k₁ k₂ h
    have : (e k₁).1 = (e k₂).1 := by rw [← hb_col k₁, ← hb_col k₂, h]
    exact e.injective (Subtype.ext this)
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i k => B (.inl i) (b k)
  have hM_det : M.det ≠ 0 := by
    have hli : LinearIndependent ℝ (fun k => col (b k)) := by
      have : (fun k => col (b k)) = fun k => hbasis (e k) := by
        ext k i
        have hbk : hbasis (e k) = (e k).1 := Module.Basis.mk_apply _ _ (e k)
        rw [hbk, hb_col k]
      rw [this]
      exact hbasis.linearIndependent.comp e e.injective
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ k, v k • col (b k) = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, M, col, mul_comm] using congr_fun hv0 i
    exact hv_ne (funext fun k => Fintype.linearIndependent_iff.mp hli v hsum k)
  -- Step 3: pick j₀ with nonzero (0, j₀)-cofactor and swap 0 and j₀
  have hcof_ex : ∃ j₀ : Fin (m + 1), (M.submatrix Fin.succ j₀.succAbove).det ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hM_det
    rw [Matrix.det_succ_row_zero]
    simp [hall]
  obtain ⟨j₀, hj₀⟩ := hcof_ex
  let b' : Fin (m + 1) → LatticeIndex (m + 1) (n + 1) := b ∘ Equiv.swap 0 j₀
  have hb'_inj : Function.Injective b' := hb_inj.comp (Equiv.swap 0 j₀).injective
  -- Step 4: extend b' to a permutation σ of LatticeIndex (m+1) (n+1)
  have hcomp_card : Fintype.card (Fin (n + 1)) = Fintype.card {x : LatticeIndex (m + 1) (n + 1) // x ∉ Set.range b'} := by
    have h1 := Fintype.card_subtype_compl (fun x : LatticeIndex (m + 1) (n + 1) => x ∈ Set.range b')
    have h2 : Fintype.card {x // x ∈ Set.range b'} = m + 1 := by
      let f : Fin (m + 1) → {x // x ∈ Set.range b'} := fun k => ⟨b' k, k, rfl⟩
      have hf : Function.Bijective f :=
        ⟨fun _ _ h => hb'_inj (congr_arg Subtype.val h), fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
      rw [← Fintype.card_of_bijective hf, Fintype.card_fin]
    have h3 : Fintype.card (LatticeIndex (m + 1) (n + 1)) = (m + 1) + (n + 1) := by
      simp [LatticeIndex]
    simp only [Fintype.card_fin]
    omega
  let e_comp : Fin (n + 1) ≃ {x : LatticeIndex (m + 1) (n + 1) // x ∉ Set.range b'} :=
    Fintype.equivOfCardEq hcomp_card
  let σ_fun : LatticeIndex (m + 1) (n + 1) → LatticeIndex (m + 1) (n + 1) :=
    Sum.elim b' (fun k => (e_comp k).1)
  have hσ_inj : Function.Injective σ_fun := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congr_arg Sum.inl (hb'_inj h)
      | inr y => exfalso; exact (e_comp y).2 ⟨x, h⟩
    | inr x =>
      cases y with
      | inl y => exfalso; exact (e_comp x).2 ⟨y, h.symm⟩
      | inr y => exact congr_arg Sum.inr (e_comp.injective (Subtype.ext h))
  let σ : Equiv.Perm (LatticeIndex (m + 1) (n + 1)) :=
    Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_inl : ∀ j : Fin (m + 1), σ (.inl j) = b' j := fun _ => rfl
  refine ⟨σ, ?_, ?_⟩
  · have hmul : (B * (signedPerm m n σ).map (Int.cast : ℤ → ℝ)).submatrix Sum.inl Sum.inl =
        fun i j => M i (Equiv.swap 0 j₀ j) * (if j = 0 then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply, signedPerm,
        Int.cast_ite, Int.cast_zero, Int.cast_one, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hσ_inl, b', M, Function.comp_apply]
      by_cases hj : j = 0 <;> simp [hj]
    rw [hmul]
    have hfac : (fun i j : Fin (m + 1) =>
        M i (Equiv.swap 0 j₀ j) * (if j = 0 then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 1)) =
        (M.submatrix id (Equiv.swap 0 j₀)) *
          Matrix.diagonal (fun j : Fin (m + 1) => if j = 0 then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 1) := by
      ext i j; simp [Matrix.mul_diagonal]
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
    have hperm_det : (M.submatrix id (Equiv.swap 0 j₀)).det ≠ 0 := by
      have := Matrix.det_permute (Equiv.swap 0 j₀) M.transpose
      rw [Matrix.det_transpose] at this
      have htr : (M.submatrix id (Equiv.swap 0 j₀)).det = (M.transpose.submatrix (Equiv.swap 0 j₀) id).det := by
        rw [← Matrix.det_transpose]; rfl
      rw [htr, this]
      exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign (Equiv.swap 0 j₀)).ne_zero) hM_det
    exact mul_ne_zero hperm_det (by exact_mod_cast (Equiv.Perm.sign σ).ne_zero)
  · have hsub : ((B * (signedPerm m n σ).map (Int.cast : ℤ → ℝ)).submatrix Sum.inl Sum.inl).submatrix
        Fin.succ Fin.succ = fun i j => M i.succ (Equiv.swap 0 j₀ j.succ) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply, signedPerm,
        Int.cast_ite, Int.cast_zero, Int.cast_one, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hσ_inl, b', M, Function.comp_apply,
        Sum.inl.injEq, Fin.succ_ne_zero, if_false, mul_one]
    rw [cof00, hsub]
    have hmap_ne : ∀ j : Fin m, Equiv.swap 0 j₀ j.succ ≠ j₀ := by
      intro j h
      have := (Equiv.swap 0 j₀).injective (h.trans (Equiv.swap_apply_left 0 j₀).symm)
      exact Fin.succ_ne_zero j this
    let τ_fun : Fin m → Fin m := fun j =>
      (Fin.exists_succAbove_eq (hmap_ne j)).choose
    have hτ_spec : ∀ j : Fin m, j₀.succAbove (τ_fun j) = Equiv.swap 0 j₀ j.succ :=
      fun j => (Fin.exists_succAbove_eq (hmap_ne j)).choose_spec
    have hτ_inj : Function.Injective τ_fun := by
      intro j₁ j₂ h
      have : Equiv.swap 0 j₀ j₁.succ = Equiv.swap 0 j₀ j₂.succ := by
        rw [← hτ_spec j₁, ← hτ_spec j₂, h]
      exact Fin.succ_injective m ((Equiv.swap 0 j₀).injective this)
    let τ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
    have hrel : (fun i j : Fin m => M i.succ (Equiv.swap 0 j₀ j.succ)) =
        (M.submatrix Fin.succ j₀.succAbove).submatrix id τ := by
      ext i j; simp [τ, hτ_spec]
    rw [hrel]
    have htr : ((M.submatrix Fin.succ j₀.succAbove).submatrix id τ).det =
        ((M.submatrix Fin.succ j₀.succAbove).transpose.submatrix τ id).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [htr, Matrix.det_permute τ (M.submatrix Fin.succ j₀.succAbove).transpose, Matrix.det_transpose]
    exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign τ).ne_zero) hj₀

private lemma dimH_image_coord_prod {m n : ℕ} {S : Set (Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)}
    (hS : S.Nonempty) :
    dimH (chartDomain m n ×ˢ S) = (Fintype.card (Coord m n) : ℝ≥0∞) + dimH S := by
  let e : (Fin (Fintype.card (Coord m n)) → ℝ) ≃L[ℝ] (Coord m n → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (Coord m n)))
  let hprod_e : ((Fin (Fintype.card (Coord m n)) → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
      ≃L[ℝ] ((Coord m n → ℝ) × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :=
    ContinuousLinearEquiv.prodCongr e (ContinuousLinearEquiv.refl ℝ _)
  have himg : hprod_e '' ((e ⁻¹' chartDomain m n) ×ˢ S) = chartDomain m n ×ˢ S := by
    ext ⟨c, A⟩
    constructor
    · rintro ⟨⟨x, B⟩, ⟨hx, hB⟩, h⟩
      simp only [hprod_e, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
        Prod.mk.injEq] at h
      exact ⟨h.1 ▸ hx, h.2 ▸ hB⟩
    · rintro ⟨hc, hA⟩
      exact ⟨⟨e.symm c, A⟩, ⟨by simpa using hc, hA⟩, by simp [hprod_e]⟩
  rw [← himg]
  have hdim_eq : dimH (hprod_e '' ((e ⁻¹' chartDomain m n) ×ˢ S)) =
      dimH ((e ⁻¹' chartDomain m n) ×ˢ S) :=
    dimH_image_eq_of_contDiffOn_inv isOpen_univ isOpen_univ
      hprod_e.contDiff.contDiffOn hprod_e.symm.contDiff.contDiffOn
      (fun _ _ => trivial) (fun x _ => hprod_e.symm_apply_apply x) (subset_univ _)
  rw [hdim_eq]
  exact dimH_prod_open_eq ((isOpen_chartDomain m n).preimage e.continuous)
    (let ⟨c, hc⟩ := nonempty_chartDomain m n; ⟨e.symm c, by simpa using hc⟩) hS

private lemma singularMatrices_nonempty (m n : ℕ) (hn : 0 < n) :
    (singularMatrices m n).Nonempty := by
  refine ⟨0, fun ε hε => ⟨1, le_rfl, fun Q hQ => ⟨0, Pi.single ⟨0, hn⟩ 1, ?_, ?_, ?_⟩⟩⟩
  · intro h0
    have := congr_fun h0 ⟨0, hn⟩
    simp at this
  · rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro j
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simpa [realVector] using hQ
    · simp [realVector, hj]; linarith
  · have : (0 : Matrix (Fin m) (Fin n) ℝ).mulVec (realVector (Pi.single ⟨0, hn⟩ (1 : ℤ))) +
        realVector (0 : Fin m → ℤ) = 0 := by ext i; simp [realVector]
    rw [this, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg (by linarith) _)

private lemma dimH_mul_right_int_sl {m n : ℕ}
    (γ : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℤ) (hγ : γ.det = 1)
    (T : Set (Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ)) :
    dimH ((fun B => B * (γ.map (Int.cast : ℤ → ℝ))⁻¹) '' T) = dimH T := by
  let γR : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ :=
    γ.map (Int.cast : ℤ → ℝ)
  have hunit : IsUnit γR.det := by
    have := (RingHom.map_det (Int.castRingHom ℝ) γ).symm
    have hd : γR.det = 1 := by simpa [γR, hγ] using this
    rw [hd]; exact isUnit_one
  let e : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ ≃L[ℝ]
      Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun B => B * γR⁻¹
        map_add' := fun A B => Matrix.add_mul A B γR⁻¹
        map_smul' := fun r A => by simp [Matrix.smul_mul]
        invFun := fun B => B * γR
        left_inv := fun B => by dsimp only; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul γR hunit, Matrix.mul_one]
        right_inv := fun B => by dsimp only; rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv γR hunit, Matrix.mul_one] }
  exact e.dimH_image T

private lemma main_succ (m n : ℕ) :
    dimH {B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ | B.det = 1} -
      dimH (divergentLifts (m + 1) (n + 1)) =
    ((m + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) - dimH (singularMatrices (m + 1) (n + 1)) := by
  let SL := {B : Matrix (LatticeIndex (m + 1) (n + 1)) (LatticeIndex (m + 1) (n + 1)) ℝ | B.det = 1}
  let U₀ := chartTarget m n ∩ SL
  let d : ℕ := Fintype.card (Coord m n)
  -- Step 1: Bruhat chart computes dimH U₀ and dimH (U₀ ∩ divergentLifts)
  have hU₀_img : bruhatPhi m n '' (chartDomain m n ×ˢ univ) = U₀ := by
    ext B
    constructor
    · rintro ⟨⟨c, A⟩, ⟨hc, _⟩, rfl⟩
      refine ⟨bruhatPhi_mem_chartTarget hc, ?_⟩
      change (Matrix.fromBlocks (G1 c) 0 (Cmat c) (G2 c) * unip A).det = 1
      rw [Matrix.det_mul, unip_det, mul_one, Matrix.det_fromBlocks_zero₁₂,
        det_G1_mul_det_G2 c hc.1 hc.2]
    · rintro ⟨hBt, hBdet⟩
      exact ⟨bruhatPsi m n B, ⟨bruhatPsi_mem_chartDomain hBt hBdet, trivial⟩,
        bruhatPhi_bruhatPsi hBt hBdet⟩
  have hDiv₀_img : bruhatPhi m n '' (chartDomain m n ×ˢ singularMatrices (m + 1) (n + 1)) =
      U₀ ∩ divergentLifts (m + 1) (n + 1) := by
    ext B
    constructor
    · rintro ⟨⟨c, A⟩, ⟨hc, hA⟩, rfl⟩
      refine ⟨⟨bruhatPhi_mem_chartTarget hc, ?_⟩, ?_⟩
      · change (Matrix.fromBlocks (G1 c) 0 (Cmat c) (G2 c) * unip A).det = 1
        rw [Matrix.det_mul, unip_det, mul_one, Matrix.det_fromBlocks_zero₁₂,
          det_G1_mul_det_G2 c hc.1 hc.2]
      · rw [bruhatPhi, lowerBlock_mul_mem_divergentLifts_iff (Nat.succ_pos m) (Nat.succ_pos n)
          (G1 c) (G2 c) (Cmat c) (det_G1_mul_det_G2 c hc.1 hc.2),
          unip_mem_divergentLifts_iff (Nat.succ_pos m) (Nat.succ_pos n)]
        exact hA
    · rintro ⟨⟨hBt, hBdet⟩, hBdiv⟩
      have hψ := bruhatPsi_mem_chartDomain hBt hBdet
      have hback := bruhatPhi_bruhatPsi hBt hBdet
      refine ⟨bruhatPsi m n B, ⟨hψ, ?_⟩, hback⟩
      rw [← hback, bruhatPhi,
        lowerBlock_mul_mem_divergentLifts_iff (Nat.succ_pos m) (Nat.succ_pos n)
          (G1 (bruhatPsi m n B).1) (G2 (bruhatPsi m n B).1) (Cmat (bruhatPsi m n B).1)
          (det_G1_mul_det_G2 _ hψ.1 hψ.2),
        unip_mem_divergentLifts_iff (Nat.succ_pos m) (Nat.succ_pos n)] at hBdiv
      exact hBdiv
  have hdim_U₀ : dimH U₀ = (d : ℝ≥0∞) + ((m + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [← hU₀_img, dimH_image_eq_of_contDiffOn_inv
      ((isOpen_chartDomain m n).prod isOpen_univ) (isOpen_chartTarget m n)
      (contDiffOn_bruhatPhi m n) (contDiffOn_bruhatPsi m n)
      (fun _ hp => bruhatPhi_mem_chartTarget hp.1)
      (fun _ hp => bruhatPsi_bruhatPhi hp.1) Subset.rfl,
      dimH_image_coord_prod univ_nonempty]
    let eM : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ ≃L[ℝ] (Fin (m + 1) × Fin (n + 1) → ℝ) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun A p => A p.1 p.2
          invFun := fun f i j => f (i, j)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have huniv : dimH (univ : Set (Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)) =
        dimH (univ : Set (Fin (m + 1) × Fin (n + 1) → ℝ)) := by
      have h := dimH_image_eq_of_contDiffOn_inv (s := univ) isOpen_univ isOpen_univ
        eM.contDiff.contDiffOn eM.symm.contDiff.contDiffOn
        (fun _ _ => trivial) (fun x _ => eM.symm_apply_apply x) Subset.rfl
      have hsurj : eM '' (univ : Set (Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)) = univ :=
        Set.image_univ_of_surjective eM.surjective
      exact h.symm.trans (congrArg dimH hsurj)
    rw [huniv, Real.dimH_univ_pi]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rfl
  have hdim_Div₀ : dimH (U₀ ∩ divergentLifts (m + 1) (n + 1)) =
      (d : ℝ≥0∞) + dimH (singularMatrices (m + 1) (n + 1)) := by
    rw [← hDiv₀_img, dimH_image_eq_of_contDiffOn_inv
      ((isOpen_chartDomain m n).prod isOpen_univ) (isOpen_chartTarget m n)
      (contDiffOn_bruhatPhi m n) (contDiffOn_bruhatPsi m n)
      (fun _ hp => bruhatPhi_mem_chartTarget hp.1)
      (fun _ hp => bruhatPsi_bruhatPhi hp.1) (prod_mono_right (subset_univ _)),
      dimH_image_coord_prod (singularMatrices_nonempty (m + 1) (n + 1) (Nat.succ_pos n))]
  -- Step 2: cover SL and divergentLifts by finitely many signed permutation translates of U₀
  have hSL_cov : SL = ⋃ σ : Equiv.Perm (LatticeIndex (m + 1) (n + 1)),
      (fun B => B * ((signedPerm m n σ).map (Int.cast : ℤ → ℝ))⁻¹) '' U₀ := by
    ext B
    constructor
    · intro hB
      obtain ⟨σ, hσ⟩ := exists_perm_mem_chartTarget hB
      let γR := (signedPerm m n σ).map (Int.cast : ℤ → ℝ)
      have hγ_det : γR.det = 1 := by
        have := (RingHom.map_det (Int.castRingHom ℝ) (signedPerm m n σ)).symm
        simpa [γR, signedPerm_det] using this
      have hunit : IsUnit γR.det := by rw [hγ_det]; exact isUnit_one
      refine mem_iUnion.mpr ⟨σ, B * γR, ⟨hσ, by
        change (B * γR).det = 1
        rw [Matrix.det_mul, hB, hγ_det, one_mul]⟩, ?_⟩
      change B * γR * γR⁻¹ = B
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv γR hunit, Matrix.mul_one]
    · intro hB
      obtain ⟨σ, C, ⟨_, hCdet⟩, rfl⟩ := mem_iUnion.mp hB
      let γR := (signedPerm m n σ).map (Int.cast : ℤ → ℝ)
      have hγ_det : γR.det = 1 := by
        have := (RingHom.map_det (Int.castRingHom ℝ) (signedPerm m n σ)).symm
        simpa [γR, signedPerm_det] using this
      change (C * γR⁻¹).det = 1
      rw [Matrix.det_mul, hCdet, Matrix.det_nonsing_inv, hγ_det, Ring.inverse_one, mul_one]
  have hDiv_cov : divergentLifts (m + 1) (n + 1) =
      ⋃ σ : Equiv.Perm (LatticeIndex (m + 1) (n + 1)),
        (fun B => B * ((signedPerm m n σ).map (Int.cast : ℤ → ℝ))⁻¹) ''
          (U₀ ∩ divergentLifts (m + 1) (n + 1)) := by
    ext B
    constructor
    · intro hB
      obtain ⟨σ, hσ⟩ := exists_perm_mem_chartTarget hB.1
      let γR := (signedPerm m n σ).map (Int.cast : ℤ → ℝ)
      have hγ_det : γR.det = 1 := by
        have := (RingHom.map_det (Int.castRingHom ℝ) (signedPerm m n σ)).symm
        simpa [γR, signedPerm_det] using this
      have hunit : IsUnit γR.det := by rw [hγ_det]; exact isUnit_one
      have hBγ_div : B * γR ∈ divergentLifts (m + 1) (n + 1) :=
        (mul_right_int_sl_mem_divergentLifts_iff (signedPerm m n σ) (signedPerm_det m n σ) B).mpr hB
      refine mem_iUnion.mpr ⟨σ, B * γR, ⟨⟨hσ, hBγ_div.1⟩, hBγ_div⟩, ?_⟩
      change B * γR * γR⁻¹ = B
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv γR hunit, Matrix.mul_one]
    · intro hB
      obtain ⟨σ, C, ⟨_, hCdiv⟩, rfl⟩ := mem_iUnion.mp hB
      let γR := (signedPerm m n σ).map (Int.cast : ℤ → ℝ)
      have hγ_det : γR.det = 1 := by
        have := (RingHom.map_det (Int.castRingHom ℝ) (signedPerm m n σ)).symm
        simpa [γR, signedPerm_det] using this
      have hunit : IsUnit γR.det := by rw [hγ_det]; exact isUnit_one
      refine (mul_right_int_sl_mem_divergentLifts_iff (signedPerm m n σ) (signedPerm_det m n σ)
        (C * γR⁻¹)).mp ?_
      change C * γR⁻¹ * γR ∈ divergentLifts (m + 1) (n + 1)
      rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul γR hunit, Matrix.mul_one]
  have hdim_SL : dimH SL = (d : ℝ≥0∞) + ((m + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [hSL_cov, dimH_iUnion]
    simp_rw [dimH_mul_right_int_sl _ (signedPerm_det m n _), hdim_U₀]
    exact ciSup_const
  have hdim_Div : dimH (divergentLifts (m + 1) (n + 1)) =
      (d : ℝ≥0∞) + dimH (singularMatrices (m + 1) (n + 1)) := by
    rw [hDiv_cov, dimH_iUnion]
    simp_rw [dimH_mul_right_int_sl _ (signedPerm_det m n _), hdim_Div₀]
    exact ciSup_const
  rw [hdim_SL, hdim_Div, tsub_add_eq_tsub_tsub, ENNReal.add_sub_cancel_left (ENNReal.natCast_ne_top d)]

end OMA.P_mo_382189

theorem OMA.solution : type_of% @OMA.S_mo_382189.main := by
  intro m n hm hn
  rcases m with _ | m
  · omega
  rcases n with _ | n
  · omega
  exact OMA.P_mo_382189.main_succ m n
