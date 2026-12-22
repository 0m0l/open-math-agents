import OMAReductions.R_Erdos120_erdos_120_R2_H2_R2

/-!
# Proof of `Erdos120.erdos_120.R2.H2.R2.H1` (Lower-box-dimension scale-elimination theorem)

Given any set `A : Set ℝ` and any compact set `K : Set ℝ` of positive Lebesgue measure whose
signed log-exceptional scale set on every bounded window `[k - 1, k + 2]` (`k : ℤ`) satisfies the
sub-full lower box-counting condition (`∃ m ≥ 2, ∀ ε > 0, ∃ ρ > 0, ∃ C : Finset ℝ` covering the
window with `|C| ^ m * (2 * ρ) ^ (m - 1) < ε`), we construct a positive-measure measurable set
`E ⊆ K` containing no nontrivial affine copy of `A` (`Erdos120For A`).

## Proof Outline
1. **Dilation continuity on compact sets (`exists_delta_dilation_defect_lt_of_compact`)**:
   By outer regularity and compactness, cover `K` by a finite union `U` of open intervals with
   `volume (U \ K) < ε`. Each interval satisfies
   `volume (Ioo a b \ (r * ·)⁻¹' Ioo a b) ≤ 2 * (|a| + |b|) * |r - 1|` for `r ∈ [1 / 2, 2]`,
   so `volume (K \ (exp h * ·)⁻¹' K) → 0` as `h → 0⁺`.
2. **Product-measure difference avoidance (`exists_avoiding_shifts_of_box_cover`)**:
   On `Fin (m - 1) → ℝ`, every shift vector `h` admitting `u ∈ L` with `u + h j ∈ L` for all `j`
   lies in a union of `|C| ^ m` boxes of side `2 * ρ`, whose product Lebesgue measure is at most
   `|C| ^ m * (2 * ρ) ^ (m - 1) < δ ^ (m - 1) = volume ((0, δ) ^ (m - 1))`. Thus an avoiding
   shift tuple `h ∈ (0, δ) ^ (m - 1)` exists.
3. **Countable near-identity intersection (`h1_proof`)**:
   For each `k : ℤ`, pick `δ_k ≤ 1 / 2` so each shift loses at most a `2 ^ (-(e k + 1)) / (4 * m_k)`
   fraction of `volume K`, then pick an avoiding tuple `h_k ∈ (0, δ_k) ^ (m_k - 1)`. Setting
   `E = K ∩ ⋂ k, ⋂ j, (exp (h_k j) * ·)⁻¹' K` gives `volume (K \ E) < volume K`, so
   `0 < volume E`, while no nonzero scale `s = ± exp u` can survive in `E`.
-/

namespace OMA.P_Erdos120_R2_H2_R2_H1

open Filter Topology MeasureTheory Set Erdos120
open scoped ENNReal

private def dilPre (r : ℝ) (S : Set ℝ) : Set ℝ :=
  (fun x : ℝ => r * x) ⁻¹' S

private lemma measurableSet_dilPre {r : ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (dilPre r S) :=
  hS.preimage (measurable_const.mul measurable_id)

private lemma volume_Ioo_sdiff_dilPre_le {a b r : ℝ} (hrlo : 1 / 2 ≤ r) (hrhi : r ≤ 2) :
    volume (Ioo a b \ dilPre r (Ioo a b)) ≤ ENNReal.ofReal (2 * (|a| + |b|) * |r - 1|) := by
  have hrpos : 0 < r := by linarith
  have hsub : Ioo a b \ dilPre r (Ioo a b) ⊆ Ioc a (a / r) ∪ Ico (b / r) b := by
    intro x ⟨hx, hnot⟩
    simp only [dilPre, mem_preimage, mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle | hge
    · left
      exact ⟨hx.1, (le_div_iff₀ hrpos).mpr (by linarith)⟩
    · right
      exact ⟨(div_le_iff₀ hrpos).mpr (by linarith), hx.2⟩
  have h1 : volume (Ioc a (a / r)) ≤ ENNReal.ofReal (2 * |a| * |r - 1|) := by
    rw [Real.volume_Ioc]
    apply ENNReal.ofReal_le_ofReal
    have heq : a / r - a = a * (1 - r) / r := by field_simp [ne_of_gt hrpos]
    rw [heq]
    have habs : |a * (1 - r) / r| = |a| * |r - 1| / r := by
      rw [abs_div, abs_mul, abs_of_pos hrpos, abs_sub_comm]
    have hle1 : a * (1 - r) / r ≤ |a| * |r - 1| / r := by
      rw [← habs]; exact le_abs_self _
    have hle2 : |a| * |r - 1| / r ≤ 2 * |a| * |r - 1| := by
      rw [div_le_iff₀ hrpos]
      have hnn : 0 ≤ |a| * |r - 1| := mul_nonneg (abs_nonneg a) (abs_nonneg (r - 1))
      nlinarith
    exact le_trans hle1 hle2
  have h2 : volume (Ico (b / r) b) ≤ ENNReal.ofReal (2 * |b| * |r - 1|) := by
    rw [Real.volume_Ico]
    apply ENNReal.ofReal_le_ofReal
    have heq : b - b / r = b * (r - 1) / r := by field_simp [ne_of_gt hrpos]
    rw [heq]
    have habs : |b * (r - 1) / r| = |b| * |r - 1| / r := by
      rw [abs_div, abs_mul, abs_of_pos hrpos]
    have hle1 : b * (r - 1) / r ≤ |b| * |r - 1| / r := by
      rw [← habs]; exact le_abs_self _
    have hle2 : |b| * |r - 1| / r ≤ 2 * |b| * |r - 1| := by
      rw [div_le_iff₀ hrpos]
      have hnn : 0 ≤ |b| * |r - 1| := mul_nonneg (abs_nonneg b) (abs_nonneg (r - 1))
      nlinarith
    exact le_trans hle1 hle2
  calc volume (Ioo a b \ dilPre r (Ioo a b))
      ≤ volume (Ioc a (a / r) ∪ Ico (b / r) b) := measure_mono hsub
    _ ≤ volume (Ioc a (a / r)) + volume (Ico (b / r) b) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * |a| * |r - 1|) + ENNReal.ofReal (2 * |b| * |r - 1|) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * (|a| + |b|) * |r - 1|) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

private lemma exists_pos_ofReal_lt {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (4 * ε) < η := by
  by_cases htop : η = ⊤
  · subst htop
    exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
  · have hpos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
    refine ⟨η.toReal / 8, by linarith, ?_⟩
    have heq : 4 * (η.toReal / 8) = η.toReal / 2 := by ring
    rw [heq]
    calc ENNReal.ofReal (η.toReal / 2)
        < ENNReal.ofReal η.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
      _ = η := ENNReal.ofReal_toReal htop

private lemma exists_delta_dilation_defect_lt_of_compact {K : Set ℝ} (hK : IsCompact K)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ h : ℝ, 0 < h → h < δ → volume (K \ dilPre (Real.exp h) K) < η := by
  classical
  obtain ⟨ε, hεpos, hεlt⟩ := exists_pos_ofReal_lt hη
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hεenn : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hεpos).ne'
  obtain ⟨W, hKW, hWopen, hWlt⟩ := K.exists_isOpen_lt_add (μ := volume) hKfin hεenn
  have hWK : volume (W \ K) < ENNReal.ofReal ε := by
    have hadd : volume (W \ K) + volume K = volume W := by
      rw [measure_sdiff hKW hK.measurableSet.nullMeasurableSet hKfin]
      exact tsub_add_cancel_of_le (measure_mono hKW)
    rw [← hadd, add_comm (volume K)] at hWlt
    exact (ENNReal.add_lt_add_iff_right hKfin).mp hWlt
  have hball : ∀ x ∈ K, ∃ ρ : ℝ, 0 < ρ ∧ Ioo (x - ρ) (x + ρ) ⊆ W := by
    intro x hx
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hWopen x (hKW hx)
    refine ⟨ρ, hρ, fun y hy => hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  choose rad hrad_pos hrad_sub using fun x : K => hball x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Ioo (x.1 - rad x) (x.1 + rad x) := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hp := hrad_pos ⟨x, hx⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun x : K => Ioo (x.1 - rad x) (x.1 + rad x))
    (fun _ => isOpen_Ioo) hcov
  let U : Set ℝ := ⋃ x ∈ S, Ioo (x.1 - rad x) (x.1 + rad x)
  have hKU : K ⊆ U := hS
  have hUW : U ⊆ W := by
    intro y hy
    simp only [U, mem_iUnion] at hy
    obtain ⟨x, _, hyx⟩ := hy
    exact hrad_sub x hyx
  have hUK : volume (U \ K) < ENNReal.ofReal ε :=
    lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left hUW)) hWK
  let M : ℝ := ∑ x ∈ S, 2 * (|x.1 - rad x| + |x.1 + rad x|)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun x _ => by positivity
  have hM_pos : 0 < M + 1 := by linarith
  have hcont : Tendsto (fun h : ℝ => Real.exp h) (𝓝 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto
  have hnear : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |Real.exp h - 1| < min (1 / 2) (ε / (M + 1)) := by
    have hpos_m : 0 < min (1 / 2) (ε / (M + 1)) := lt_min (by norm_num) (div_pos hεpos hM_pos)
    have hball' := Metric.tendsto_nhds.mp hcont (min (1 / 2) (ε / (M + 1))) hpos_m
    simpa [Real.dist_eq] using hball'
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min (1 / 2) δ₀, lt_min (by norm_num) hδ₀pos, min_le_left _ _, fun h hhpos hhlt => ?_⟩
  have hh_dist : dist h 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhpos]
    exact lt_of_lt_of_le hhlt (min_le_right _ _)
  have hexp_close : |Real.exp h - 1| < min (1 / 2) (ε / (M + 1)) := hδ₀ hh_dist
  have hr_close1 : |Real.exp h - 1| < 1 / 2 := lt_of_lt_of_le hexp_close (min_le_left _ _)
  have hr_close2 : |Real.exp h - 1| < ε / (M + 1) := lt_of_lt_of_le hexp_close (min_le_right _ _)
  have hrlo : 1 / 2 ≤ Real.exp h := by linarith [(abs_lt.mp hr_close1).1]
  have hrhi : Real.exp h ≤ 2 := by linarith [(abs_lt.mp hr_close1).2]
  have hrpos : 0 < Real.exp h := Real.exp_pos h
  have hsub_def : K \ dilPre (Real.exp h) K ⊆
      (U \ dilPre (Real.exp h) U) ∪ dilPre (Real.exp h) (U \ K) := by
    intro y ⟨hyK, hynot⟩
    by_cases hyU : y ∈ dilPre (Real.exp h) U
    · exact Or.inr ⟨hyU, hynot⟩
    · exact Or.inl ⟨hKU hyK, hyU⟩
  have hU_def : volume (U \ dilPre (Real.exp h) U) ≤ ENNReal.ofReal ε := by
    have hsubU : U \ dilPre (Real.exp h) U ⊆
        ⋃ x ∈ S, (Ioo (x.1 - rad x) (x.1 + rad x) \ dilPre (Real.exp h) (Ioo (x.1 - rad x) (x.1 + rad x))) := by
      intro y ⟨hyU, hynot⟩
      simp only [U, mem_iUnion] at hyU ⊢
      obtain ⟨x, hxS, hyx⟩ := hyU
      refine ⟨x, hxS, hyx, fun hyx' => hynot ?_⟩
      simp only [dilPre, mem_preimage, U, mem_iUnion]
      exact ⟨x, hxS, hyx'⟩
    calc volume (U \ dilPre (Real.exp h) U)
        ≤ volume (⋃ x ∈ S, (Ioo (x.1 - rad x) (x.1 + rad x) \
            dilPre (Real.exp h) (Ioo (x.1 - rad x) (x.1 + rad x)))) := measure_mono hsubU
      _ ≤ ∑ x ∈ S, volume (Ioo (x.1 - rad x) (x.1 + rad x) \
            dilPre (Real.exp h) (Ioo (x.1 - rad x) (x.1 + rad x))) := measure_biUnion_finset_le _ _
      _ ≤ ∑ x ∈ S, ENNReal.ofReal (2 * (|x.1 - rad x| + |x.1 + rad x|) * |Real.exp h - 1|) :=
          Finset.sum_le_sum fun x _ => volume_Ioo_sdiff_dilPre_le hrlo hrhi
      _ = ENNReal.ofReal (∑ x ∈ S, 2 * (|x.1 - rad x| + |x.1 + rad x|) * |Real.exp h - 1|) :=
          (ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity).symm
      _ = ENNReal.ofReal (M * |Real.exp h - 1|) := by
          congr 1; rw [← Finset.sum_mul]
      _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : M * |Real.exp h - 1| ≤ (M + 1) * |Real.exp h - 1| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          have h2 : (M + 1) * |Real.exp h - 1| < ε := by
            rwa [lt_div_iff₀ hM_pos, mul_comm] at hr_close2
          linarith
  have hdil_UK : volume (dilPre (Real.exp h) (U \ K)) ≤ ENNReal.ofReal (2 * ε) := by
    unfold dilPre
    rw [Real.volume_preimage_mul_left (ne_of_gt hrpos), abs_of_pos (inv_pos.mpr hrpos)]
    have hinv_le : (Real.exp h)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hrpos]; linarith
    calc ENNReal.ofReal (Real.exp h)⁻¹ * volume (U \ K)
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal ε :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hinv_le) hUK.le
      _ = ENNReal.ofReal (2 * ε) := (ENNReal.ofReal_mul (by norm_num)).symm
  have hsum_le : volume (K \ dilPre (Real.exp h) K) ≤ ENNReal.ofReal (3 * ε) := by
    calc volume (K \ dilPre (Real.exp h) K)
        ≤ volume ((U \ dilPre (Real.exp h) U) ∪ dilPre (Real.exp h) (U \ K)) :=
          measure_mono hsub_def
      _ ≤ volume (U \ dilPre (Real.exp h) U) + volume (dilPre (Real.exp h) (U \ K)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (2 * ε) := add_le_add hU_def hdil_UK
      _ = ENNReal.ofReal (3 * ε) := by
          rw [← ENNReal.ofReal_add hεpos.le (by linarith)]; congr 1; ring
  have h3lt4 : ENNReal.ofReal (3 * ε) < ENNReal.ofReal (4 * ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact lt_of_le_of_lt hsum_le (lt_trans h3lt4 hεlt)

private lemma exists_avoiding_shifts_of_box_cover {L : Set ℝ} {m : ℕ} (hm : 2 ≤ m)
    {δ : ℝ} (hδ : 0 < δ)
    (hcov : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : Finset ℝ,
      (∀ u ∈ L, ∃ c ∈ C, u ∈ Icc c (c + ρ)) ∧
      (C.card : ℝ) ^ m * (2 * ρ) ^ (m - 1) < ε) :
    ∃ h : Fin (m - 1) → ℝ, (∀ j, 0 < h j ∧ h j < δ) ∧
      ∀ u : ℝ, ¬ (u ∈ L ∧ ∀ j : Fin (m - 1), u + h j ∈ L) := by
  classical
  set d := m - 1
  have hd_add : d + 1 = m := by omega
  obtain ⟨ρ, hρ, C, hCcov, hCvol⟩ := hcov (δ ^ d) (pow_pos hδ d)
  let Box : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) δ
  let F : Finset (Fin d → ℝ) := Fintype.piFinset fun _ : Fin d => C
  let Bad : Set (Fin d → ℝ) :=
    ⋃ c₀ ∈ C, ⋃ f ∈ F, Set.univ.pi fun j : Fin d => Icc (f j - c₀ - ρ) (f j - c₀ + ρ)
  have hvol_box : volume Box = ENNReal.ofReal (δ ^ d) := by
    simp only [Box, volume_pi_pi, Real.volume_Ioo, sub_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow hδ.le d).symm
  have hvol_cell : ∀ (c₀ : ℝ) (f : Fin d → ℝ),
      volume (Set.univ.pi fun j : Fin d => Icc (f j - c₀ - ρ) (f j - c₀ + ρ)) =
        ENNReal.ofReal ((2 * ρ) ^ d) := by
    intro c₀ f
    simp only [volume_pi_pi, Real.volume_Icc]
    have hsub : ∀ j : Fin d, (f j - c₀ + ρ) - (f j - c₀ - ρ) = 2 * ρ := fun j => by ring
    simp_rw [hsub]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (by linarith) d).symm
  have hcard_F : F.card = C.card ^ d := by
    simp [F, Fintype.card_piFinset]
  have hvol_bad : volume Bad ≤ ENNReal.ofReal ((C.card : ℝ) ^ m * (2 * ρ) ^ d) := by
    calc volume Bad
        ≤ ∑ c₀ ∈ C, volume (⋃ f ∈ F, Set.univ.pi fun j : Fin d => Icc (f j - c₀ - ρ) (f j - c₀ + ρ)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ c₀ ∈ C, ∑ f ∈ F, volume (Set.univ.pi fun j : Fin d => Icc (f j - c₀ - ρ) (f j - c₀ + ρ)) :=
          Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
      _ = ∑ _c₀ ∈ C, ∑ _f ∈ F, ENNReal.ofReal ((2 * ρ) ^ d) := by
          refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun f _ => hvol_cell c₀ f
      _ = (C.card : ℝ≥0∞) * ((F.card : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ) ^ d)) := by
          simp [nsmul_eq_mul]
      _ = ENNReal.ofReal ((C.card : ℝ) ^ m * (2 * ρ) ^ d) := by
          rw [hcard_F, ← mul_assoc, ← ENNReal.ofReal_natCast C.card,
            ← ENNReal.ofReal_natCast (C.card ^ d),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Nat.cast_pow, ← pow_succ', hd_add]
  have hlt : volume Bad < volume Box := by
    rw [hvol_box]
    exact lt_of_le_of_lt hvol_bad ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hδ d)).mpr hCvol)
  have hnsub : ¬ Box ⊆ Bad := fun hsub => (measure_mono hsub).not_gt hlt
  obtain ⟨h, hBox, hnotBad⟩ := Set.not_subset.mp hnsub
  refine ⟨h, fun j => hBox j (mem_univ j), fun u ⟨huL, huShift⟩ => hnotBad ?_⟩
  obtain ⟨c₀, hc₀C, hu0⟩ := hCcov u huL
  choose f hfC huf using fun j : Fin d => hCcov (u + h j) (huShift j)
  have hfF : f ∈ F := Fintype.mem_piFinset.mpr hfC
  simp only [Bad, mem_iUnion]
  refine ⟨c₀, hc₀C, f, hfF, fun j _ => ?_⟩
  have h1 := hu0
  have h2 := huf j
  simp only [mem_Icc] at h1 h2 ⊢
  constructor <;> linarith

private lemma tsum_inv_two_pow_succ : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
  have h1 : (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = fun n => (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := by
    funext n; rw [pow_succ']
  rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem h1_proof : OMA.R_Erdos120_erdos_120_R2_H2_R2.H1 := by
  classical
  intro A K hKcomp hKpos hKcov
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let L : ℤ → Set ℝ := fun k =>
    {u ∈ Icc ((k : ℝ) - 1) ((k : ℝ) + 2) |
      ∃ x : ℝ, (fun t => Real.exp u * t + x) '' A ⊆ K ∨
        (fun t => -(Real.exp u) * t + x) '' A ⊆ K}
  have hstep : ∀ k : ℤ, ∃ m : ℕ, 2 ≤ m ∧ ∃ h : Fin (m - 1) → ℝ,
      (∀ j, 0 < h j ∧ h j < 1 / 2) ∧
      (∀ j, volume (K \ dilPre (Real.exp (h j)) K) <
        (volume K / 4) * (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) / (m : ℝ≥0∞)) ∧
      (∀ u : ℝ, ¬ (u ∈ L k ∧ ∀ j : Fin (m - 1), u + h j ∈ L k)) := by
    intro k
    obtain ⟨m, hm, hcov⟩ := hKcov k
    have hm_ne : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hKfin : volume K ≠ ⊤ := hKcomp.measure_lt_top.ne
    have hbud_pos : 0 < (volume K / 4) * (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) / (m : ℝ≥0∞) := by
      have h1 : (volume K / 4) ≠ 0 := (ENNReal.div_pos hKpos.ne' (by simp)).ne'
      have h2 : (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) ≠ 0 :=
        (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _).ne'
      exact ENNReal.div_pos (mul_ne_zero h1 h2) (ENNReal.natCast_ne_top m)
    obtain ⟨δ, hδpos, hδhalf, hδdef⟩ :=
      exists_delta_dilation_defect_lt_of_compact hKcomp hbud_pos
    have hcovL : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : Finset ℝ,
        (∀ u ∈ L k, ∃ c ∈ C, u ∈ Icc c (c + ρ)) ∧
        (C.card : ℝ) ^ m * (2 * ρ) ^ (m - 1) < ε := by
      intro ε hε
      obtain ⟨ρ, hρ, C, hC, hvol⟩ := hcov ε hε
      exact ⟨ρ, hρ, C, fun u hu => hC u hu.1 hu.2, hvol⟩
    obtain ⟨h, hh_range, hh_avoid⟩ := exists_avoiding_shifts_of_box_cover hm hδpos hcovL
    refine ⟨m, hm, h, fun j => ⟨(hh_range j).1, lt_of_lt_of_le (hh_range j).2 hδhalf⟩,
      fun j => hδdef (h j) (hh_range j).1 (hh_range j).2, hh_avoid⟩
  choose m hm h hh_range hh_vol hh_avoid using hstep
  let E : Set ℝ := K ∩ ⋂ k : ℤ, ⋂ j : Fin (m k - 1), dilPre (Real.exp (h k j)) K
  have hE_meas : MeasurableSet E :=
    hKcomp.measurableSet.inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun j => measurableSet_dilPre hKcomp.measurableSet)
  refine ⟨E, hE_meas, ?_, ?_⟩
  · have hKfin : volume K ≠ ⊤ := hKcomp.measure_lt_top.ne
    have hdiff_sub : K \ E ⊆ ⋃ k : ℤ, ⋃ j : Fin (m k - 1), (K \ dilPre (Real.exp (h k j)) K) := by
      intro y ⟨hyK, hynotE⟩
      have hnotI : ¬ y ∈ ⋂ k : ℤ, ⋂ j : Fin (m k - 1), dilPre (Real.exp (h k j)) K :=
        fun hi => hynotE ⟨hyK, hi⟩
      simp only [mem_iInter, not_forall] at hnotI
      obtain ⟨k, j, hnotj⟩ := hnotI
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, hyK, hnotj⟩⟩
    have hper_k : ∀ k : ℤ,
        volume (⋃ j : Fin (m k - 1), (K \ dilPre (Real.exp (h k j)) K)) ≤
          (volume K / 4) * (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) := by
      intro k
      calc volume (⋃ j : Fin (m k - 1), (K \ dilPre (Real.exp (h k j)) K))
          ≤ ∑ j : Fin (m k - 1), volume (K \ dilPre (Real.exp (h k j)) K) :=
            measure_iUnion_fintype_le volume _
        _ ≤ ∑ _j : Fin (m k - 1), ((volume K / 4) * (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) / (m k : ℝ≥0∞)) :=
            Finset.sum_le_sum fun j _ => (hh_vol k j).le
        _ = ((m k - 1 : ℕ) : ℝ≥0∞) * ((volume K / 4) * (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) / (m k : ℝ≥0∞)) := by
            simp [nsmul_eq_mul]
        _ ≤ (m k : ℝ≥0∞) * ((volume K / 4) * (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) / (m k : ℝ≥0∞)) := by
            gcongr; omega
        _ = (volume K / 4) * (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) := by
            have hmne : (m k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by have := hm k; omega : m k ≠ 0)
            rw [mul_comm, ENNReal.div_mul_cancel hmne (ENNReal.natCast_ne_top _)]
    have hdiff_le : volume (K \ E) ≤ volume K / 4 := by
      calc volume (K \ E)
          ≤ volume (⋃ k : ℤ, ⋃ j : Fin (m k - 1), (K \ dilPre (Real.exp (h k j)) K)) :=
            measure_mono hdiff_sub
        _ ≤ ∑' k : ℤ, volume (⋃ j : Fin (m k - 1), (K \ dilPre (Real.exp (h k j)) K)) :=
            measure_iUnion_le _
        _ ≤ ∑' k : ℤ, (volume K / 4) * (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) :=
            ENNReal.tsum_le_tsum hper_k
        _ = (volume K / 4) * ∑' k : ℤ, (2 : ℝ≥0∞)⁻¹ ^ (e k + 1) := ENNReal.tsum_mul_left
        _ = (volume K / 4) * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
            congr 1; exact Equiv.tsum_eq e (fun n => (2 : ℝ≥0∞)⁻¹ ^ (n + 1))
        _ = volume K / 4 := by rw [tsum_inv_two_pow_succ, mul_one]
    have hlt_K : volume K / 4 < volume K := by
      rw [div_eq_mul_inv]
      have h4 : (4 : ℝ≥0∞)⁻¹ < 1 := by
        rw [ENNReal.inv_lt_one]; norm_num
      simpa using ENNReal.mul_lt_mul_right hKpos.ne' hKfin h4
    by_contra hE0
    have hEeq : volume E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hE0)
    have hcovK : K ⊆ E ∪ (K \ E) := fun y hy =>
      by_cases (fun hyE : y ∈ E => Or.inl hyE) (fun hyE => Or.inr ⟨hy, hyE⟩)
    have hK_le : volume K ≤ volume (K \ E) := by
      calc volume K ≤ volume (E ∪ (K \ E)) := measure_mono hcovK
        _ ≤ volume E + volume (K \ E) := measure_union_le _ _
        _ = volume (K \ E) := by rw [hEeq, zero_add]
    exact (lt_of_le_of_lt hdiff_le hlt_K).not_ge hK_le
  · intro s x hs hsub
    set u : ℝ := Real.log |s|
    have hexp_u : Real.exp u = |s| := Real.exp_log (abs_pos.mpr hs)
    set k : ℤ := Int.floor u
    have hku_lo : (k : ℝ) ≤ u := Int.floor_le u
    have hku_hi : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
    have hu_win : u ∈ Icc ((k : ℝ) - 1) ((k : ℝ) + 2) := ⟨by linarith, by linarith⟩
    have hE_K : E ⊆ K := Set.inter_subset_left
    have hcopy_K : (fun t => s * t + x) '' A ⊆ K := hsub.trans hE_K
    have hu_L : u ∈ L k := by
      refine ⟨hu_win, x, ?_⟩
      rcases lt_or_gt_of_ne hs with hsneg | hspos
      · right
        have hseq : -(Real.exp u) = s := by rw [hexp_u, abs_of_neg hsneg, neg_neg]
        simpa [hseq] using hcopy_K
      · left
        have hseq : Real.exp u = s := by rw [hexp_u, abs_of_pos hspos]
        simpa [hseq] using hcopy_K
    have huShift_L : ∀ j : Fin (m k - 1), u + h k j ∈ L k := by
      intro j
      have hjr := hh_range k j
      have hwin_j : u + h k j ∈ Icc ((k : ℝ) - 1) ((k : ℝ) + 2) := ⟨by linarith, by linarith⟩
      refine ⟨hwin_j, Real.exp (h k j) * x, ?_⟩
      have hsub_j : (fun t => s * t + x) '' A ⊆ dilPre (Real.exp (h k j)) K := by
        intro y hy
        have hyE := hsub hy
        have hi := mem_iInter.mp hyE.2 k
        exact mem_iInter.mp hi j
      rcases lt_or_gt_of_ne hs with hsneg | hspos
      · right
        rintro _ ⟨t, ht, rfl⟩
        have hmem := hsub_j ⟨t, ht, rfl⟩
        simp only [dilPre, Set.mem_preimage] at hmem
        have hseq : -(Real.exp u) = s := by rw [hexp_u, abs_of_neg hsneg, neg_neg]
        have heq : -(Real.exp (u + h k j)) * t + Real.exp (h k j) * x =
            Real.exp (h k j) * (s * t + x) := by
          rw [Real.exp_add, ← hseq]; ring
        dsimp only
        rwa [heq]
      · left
        rintro _ ⟨t, ht, rfl⟩
        have hmem := hsub_j ⟨t, ht, rfl⟩
        simp only [dilPre, Set.mem_preimage] at hmem
        have hseq : Real.exp u = s := by rw [hexp_u, abs_of_pos hspos]
        have heq : Real.exp (u + h k j) * t + Real.exp (h k j) * x =
            Real.exp (h k j) * (s * t + x) := by
          rw [Real.exp_add, ← hseq]; ring
        dsimp only
        rwa [heq]
    exact hh_avoid k u ⟨hu_L, huShift_L⟩

end OMA.P_Erdos120_R2_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R2_H2_R2.H1 :=
  OMA.P_Erdos120_R2_H2_R2_H1.h1_proof
