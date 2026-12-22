import OMAReductions.R_arxiv_2204_12720_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for the Erdos similarity conjecture (arxiv-2204.12720.R1.H1)

Formalization of the Falconer (1984) / Eigen (1985) theorem: every strictly decreasing
positive sequence `a : ℕ → ℝ` converging to `0` with `a (n + 1) / a n → 1` is non-universal,
meaning there exists a Borel measurable set `E ⊆ ℝ` of positive Lebesgue measure (in fact
`volume E ≥ 1 / 2`) containing no nontrivial affine copy `x + t * a n` (`t ≠ 0`).

Construction:
For each `k : ℕ`, set `r k = 1 / 2 ^ (k + 2)`, choose `N k` so that
`a n - a (n + 1) < (r k / 8) * a n` for all `n ≥ N k`, set
`q k = ⌈5 * (k + 1) / a (N k)⌉₊ + 1`, and remove from `[0, 1]` the periodic open strips
`U k = ⋃ j : Fin (q k), ((j : ℝ) / q k, (j + r k) / q k)`.
-/

namespace OMA.Proof_arxiv_2204_12720_R1_H1

private noncomputable def stripWidth (k : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (k + 2)

private lemma stripWidth_pos (k : ℕ) : 0 < stripWidth k := by
  unfold stripWidth
  positivity

private lemma stripWidth_le_quarter (k : ℕ) : stripWidth k ≤ 1 / 4 := by
  unfold stripWidth
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 k)
  exact one_div_le_one_div_of_le (by norm_num) hpow

private lemma hasSum_stripWidth : HasSum stripWidth (1 / 2 : ℝ) := by
  have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) (1 - 1 / 2 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul : HasSum (fun k : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k)
      ((1 / 4 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹) := hgeom.mul_left (1 / 4 : ℝ)
  have heq : (fun k : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) = stripWidth := by
    ext k
    unfold stripWidth
    rw [pow_add, one_div_pow, div_mul_div_comm, one_mul]
    congr 1
    ring
  rw [heq] at hmul
  convert hmul using 1
  norm_num

private lemma tsum_ofReal_stripWidth :
    (∑' k : ℕ, ENNReal.ofReal (stripWidth k)) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (stripWidth_pos k).le)
    hasSum_stripWidth.summable, hasSum_stripWidth.tsum_eq]

private lemma exists_tail_step (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n)
    (hrat : Filter.Tendsto (fun n => a (n + 1) / a n) Filter.atTop (nhds 1)) (k : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → a n - a (n + 1) < (stripWidth k / 8) * a n := by
  have hε : 0 < stripWidth k / 8 := by linarith [stripWidth_pos k]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrat (stripWidth k / 8) hε
  refine ⟨N, fun n hn => ?_⟩
  have hdist : |a (n + 1) / a n - 1| < stripWidth k / 8 := by
    simpa [Real.dist_eq] using hN n hn
  have h1 : 1 - a (n + 1) / a n < stripWidth k / 8 := by
    linarith [(abs_lt.mp hdist).1]
  have han : 0 < a n := hpos n
  have hmul : (1 - a (n + 1) / a n) * a n < (stripWidth k / 8) * a n :=
    mul_lt_mul_of_pos_right h1 han
  have hsimp : (1 - a (n + 1) / a n) * a n = a n - a (n + 1) := by
    have hne : a n ≠ 0 := ne_of_gt han
    field_simp
  linarith

private lemma volume_strip_le (q : ℕ) (hq : 0 < q) (r : ℝ) :
    MeasureTheory.volume
      (⋃ j : Fin q, Set.Ioo ((j : ℝ) / (q : ℝ)) (((j : ℝ) + r) / (q : ℝ))) ≤
      ENNReal.ofReal r := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  calc MeasureTheory.volume
        (⋃ j : Fin q, Set.Ioo ((j : ℝ) / (q : ℝ)) (((j : ℝ) + r) / (q : ℝ)))
      ≤ ∑' j : Fin q,
          MeasureTheory.volume (Set.Ioo ((j : ℝ) / (q : ℝ)) (((j : ℝ) + r) / (q : ℝ))) :=
        MeasureTheory.measure_iUnion_le _
    _ = ∑ j : Fin q,
          MeasureTheory.volume (Set.Ioo ((j : ℝ) / (q : ℝ)) (((j : ℝ) + r) / (q : ℝ))) :=
        tsum_fintype _
    _ = ∑ _j : Fin q, ENNReal.ofReal (r / (q : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.volume_Ioo]
        congr 1
        ring
    _ = ENNReal.ofReal r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q),
          mul_div_cancel₀ r (ne_of_gt hq_pos)]

end OMA.Proof_arxiv_2204_12720_R1_H1

theorem OMA.solution : OMA.R_arxiv_2204_12720_R1.H1 := by
  classical
  intro a hpos hanti hlim hrat
  let r : ℕ → ℝ := OMA.Proof_arxiv_2204_12720_R1_H1.stripWidth
  have hr_pos : ∀ k, 0 < r k := OMA.Proof_arxiv_2204_12720_R1_H1.stripWidth_pos
  have hr_le : ∀ k, r k ≤ 1 / 4 := OMA.Proof_arxiv_2204_12720_R1_H1.stripWidth_le_quarter
  let N : ℕ → ℕ := fun k =>
    Classical.choose (OMA.Proof_arxiv_2204_12720_R1_H1.exists_tail_step a hpos hrat k)
  have hN_spec : ∀ k n, N k ≤ n → a n - a (n + 1) < (r k / 8) * a n := fun k =>
    Classical.choose_spec (OMA.Proof_arxiv_2204_12720_R1_H1.exists_tail_step a hpos hrat k)
  let q : ℕ → ℕ := fun k => Nat.ceil (5 * ((k : ℝ) + 1) / a (N k)) + 1
  have hq_pos : ∀ k, 0 < q k := fun k => Nat.succ_pos _
  have hq_bound : ∀ k, 5 / (q k : ℝ) ≤ (1 / ((k : ℝ) + 1)) * a (N k) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have haN : 0 < a (N k) := hpos (N k)
    have hqR : (0 : ℝ) < (q k : ℝ) := Nat.cast_pos.mpr (hq_pos k)
    have hceil : 5 * ((k : ℝ) + 1) / a (N k) ≤ (q k : ℝ) := by
      calc 5 * ((k : ℝ) + 1) / a (N k)
          ≤ (Nat.ceil (5 * ((k : ℝ) + 1) / a (N k)) : ℝ) := Nat.le_ceil _
        _ ≤ (q k : ℝ) := by
          change (Nat.ceil (5 * ((k : ℝ) + 1) / a (N k)) : ℝ) ≤
            ((Nat.ceil (5 * ((k : ℝ) + 1) / a (N k)) + 1 : ℕ) : ℝ)
          push_cast
          linarith
    have h1 : 5 * ((k : ℝ) + 1) ≤ (q k : ℝ) * a (N k) :=
      (div_le_iff₀ haN).mp hceil
    rw [one_div_mul_eq_div, div_le_div_iff₀ hqR hk1]
    linarith
  let U : ℕ → Set ℝ := fun k =>
    ⋃ j : Fin (q k), Set.Ioo ((j : ℝ) / (q k : ℝ)) (((j : ℝ) + r k) / (q k : ℝ))
  let E : Set ℝ := Set.Icc (0 : ℝ) 1 \ ⋃ k : ℕ, U k
  refine ⟨E, ?_, ?_, ?_⟩
  · refine measurableSet_Icc.diff ?_
    refine MeasurableSet.iUnion fun k => ?_
    exact MeasurableSet.iUnion fun _ => measurableSet_Ioo
  · have hU_vol : MeasureTheory.volume (⋃ k : ℕ, U k) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      calc MeasureTheory.volume (⋃ k : ℕ, U k)
          ≤ ∑' k : ℕ, MeasureTheory.volume (U k) := MeasureTheory.measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (r k) :=
          ENNReal.tsum_le_tsum fun k =>
            OMA.Proof_arxiv_2204_12720_R1_H1.volume_strip_le (q k) (hq_pos k) (r k)
        _ = ENNReal.ofReal (1 / 2 : ℝ) :=
          OMA.Proof_arxiv_2204_12720_R1_H1.tsum_ofReal_stripWidth
    have hcover : Set.Icc (0 : ℝ) 1 ⊆ E ∪ ⋃ k : ℕ, U k := by
      intro z hz
      by_cases hzu : z ∈ ⋃ k : ℕ, U k
      · exact Or.inr hzu
      · exact Or.inl ⟨hz, hzu⟩
    have hIcc_le : ENNReal.ofReal (1 : ℝ) ≤
        MeasureTheory.volume E + ENNReal.ofReal (1 / 2 : ℝ) := by
      calc ENNReal.ofReal (1 : ℝ)
          = MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := by
            rw [Real.volume_Icc]
            norm_num
        _ ≤ MeasureTheory.volume (E ∪ ⋃ k : ℕ, U k) := MeasureTheory.measure_mono hcover
        _ ≤ MeasureTheory.volume E + MeasureTheory.volume (⋃ k : ℕ, U k) :=
            MeasureTheory.measure_union_le _ _
        _ ≤ MeasureTheory.volume E + ENNReal.ofReal (1 / 2 : ℝ) :=
            add_le_add le_rfl hU_vol
    refine pos_iff_ne_zero.mpr ?_
    intro hzero
    rw [hzero, zero_add] at hIcc_le
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < ENNReal.ofReal (1 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact not_lt_of_ge hIcc_le hlt
  · intro x t ht hsub
    let y : ℕ → ℝ := fun n => x + t * a n
    let u : ℕ → ℝ := fun n => |t| * a n
    have hyE : ∀ n, y n ∈ E := fun n => hsub ⟨a n, ⟨n, rfl⟩, rfl⟩
    have hy0 : ∀ n, 0 ≤ y n := fun n => (hyE n).1.1
    have hy1 : ∀ n, y n ≤ 1 := fun n => (hyE n).1.2
    have hyU : ∀ n k, y n ∉ U k := fun n k hmem => (hyE n).2 (Set.mem_iUnion.mpr ⟨k, hmem⟩)
    have ht_abs_pos : 0 < |t| := abs_pos.mpr ht
    have hu_anti : StrictAnti u := fun i j hij =>
      mul_lt_mul_of_pos_left (hanti hij) ht_abs_pos
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
      simpa [u] using hlim.const_mul |t|
    obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt ht_abs_pos
    set Q : ℝ := (q k : ℝ)
    set R : ℝ := r k
    have hQ_pos : 0 < Q := Nat.cast_pos.mpr (hq_pos k)
    have hR_pos : 0 < R := hr_pos k
    have hR_le : R ≤ 1 / 4 := hr_le k
    have hu_Nk : 5 / Q < u (N k) := by
      calc 5 / Q ≤ (1 / ((k : ℝ) + 1)) * a (N k) := hq_bound k
        _ < |t| * a (N k) := mul_lt_mul_of_pos_right hk_lt (hpos (N k))
    have h_ex1 : ∃ n, N k ≤ n ∧ u n ≤ 4 / Q := by
      have hev : ∀ᶠ n in Filter.atTop, u n < 4 / Q :=
        hu_lim.eventually (Iio_mem_nhds (by positivity))
      rw [Filter.eventually_atTop] at hev
      obtain ⟨M, hM⟩ := hev
      exact ⟨max (N k) M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩
    let m₁ : ℕ := Nat.find h_ex1
    have hm₁_ge : N k ≤ m₁ := (Nat.find_spec h_ex1).1
    have hm₁_le : u m₁ ≤ 4 / Q := (Nat.find_spec h_ex1).2
    have hm₁_gt_Nk : N k < m₁ := by
      refine lt_of_le_of_ne hm₁_ge ?_
      intro heq
      rw [← heq] at hm₁_le
      have h45 : 4 / Q < 5 / Q := div_lt_div_of_pos_right (by norm_num) hQ_pos
      linarith
    have hm₁_pred_ge : N k ≤ m₁ - 1 := Nat.le_sub_one_of_lt hm₁_gt_Nk
    have hm₁_pred_lt : m₁ - 1 < m₁ := Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hm₁_gt_Nk) one_pos
    have hm₁_pred_succ : m₁ - 1 + 1 = m₁ := Nat.sub_add_cancel (by omega)
    have hu_pred_gt : 4 / Q < u (m₁ - 1) := by
      have hnot := Nat.find_min h_ex1 hm₁_pred_lt
      exact lt_of_not_ge fun hle => hnot ⟨hm₁_pred_ge, hle⟩
    have hu_m₁_gt : 3 / Q < u m₁ := by
      have hstep := hN_spec k (m₁ - 1) hm₁_pred_ge
      rw [hm₁_pred_succ] at hstep
      have hstep_u : u (m₁ - 1) - u m₁ < (R / 8) * u (m₁ - 1) := by
        have hmul := mul_lt_mul_of_pos_left hstep ht_abs_pos
        dsimp only [u]
        linarith
      have h1 : (1 - R / 8) * u (m₁ - 1) < u m₁ := by linarith
      have h2 : (31 / 32 : ℝ) ≤ 1 - R / 8 := by linarith
      have h3 : (31 / 32 : ℝ) * (4 / Q) < (1 - R / 8) * u (m₁ - 1) := by
        calc (31 / 32 : ℝ) * (4 / Q)
            ≤ (1 - R / 8) * (4 / Q) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ < (1 - R / 8) * u (m₁ - 1) := mul_lt_mul_of_pos_left hu_pred_gt (by linarith)
      have h4 : 3 / Q < (31 / 32 : ℝ) * (4 / Q) := by
        have hposQ : 0 < 1 / Q := one_div_pos.mpr hQ_pos
        have : 3 / Q = 3 * (1 / Q) := by ring
        have : (31 / 32 : ℝ) * (4 / Q) = (31 / 8 : ℝ) * (1 / Q) := by ring
        linarith
      linarith
    have h_ex2 : ∃ n, m₁ ≤ n ∧ u n ≤ 1 / Q := by
      have hev : ∀ᶠ n in Filter.atTop, u n < 1 / Q :=
        hu_lim.eventually (Iio_mem_nhds (by positivity))
      rw [Filter.eventually_atTop] at hev
      obtain ⟨M, hM⟩ := hev
      exact ⟨max m₁ M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩
    let m₂ : ℕ := Nat.find h_ex2
    have hm₂_ge : m₁ ≤ m₂ := (Nat.find_spec h_ex2).1
    have hm₂_le : u m₂ ≤ 1 / Q := (Nat.find_spec h_ex2).2
    have hu_gap : 2 / Q < u m₁ - u m₂ := by
      have hsubQ : 3 / Q - 1 / Q = 2 / Q := by ring
      linarith
    have hu_step : ∀ n, m₁ ≤ n → u n - u (n + 1) < R / Q := by
      intro n hn
      have hNle : N k ≤ n := le_trans hm₁_ge hn
      have hstep := hN_spec k n hNle
      have hstep_u : u n - u (n + 1) < (R / 8) * u n := by
        have hmul := mul_lt_mul_of_pos_left hstep ht_abs_pos
        dsimp only [u]
        linarith
      have hun_le : u n ≤ 4 / Q := le_trans (hu_anti.antitone hn) hm₁_le
      have hbound : (R / 8) * u n ≤ (R / 8) * (4 / Q) :=
        mul_le_mul_of_nonneg_left hun_le (by positivity)
      have hhalf : (R / 8) * (4 / Q) < R / Q := by
        have hRQ : 0 < R / Q := div_pos hR_pos hQ_pos
        have : (R / 8) * (4 / Q) = (1 / 2 : ℝ) * (R / Q) := by ring
        linarith
      linarith
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · have habs : |t| = -t := abs_of_neg ht_neg
      have hy_diff : ∀ i j, y j - y i = u i - u j := by
        intro i j
        dsimp only [y, u]
        rw [habs]
        ring
      have hy_gap : 2 / Q < y m₂ - y m₁ := by
        rw [hy_diff m₁ m₂]
        exact hu_gap
      let j : ℕ := Nat.floor (Q * y m₁) + 1
      have hj_gt : Q * y m₁ < (j : ℝ) := by
        change Q * y m₁ < ((Nat.floor (Q * y m₁) + 1 : ℕ) : ℝ)
        push_cast
        exact Nat.lt_floor_add_one (Q * y m₁)
      have hj_le : (j : ℝ) ≤ Q * y m₁ + 1 := by
        change ((Nat.floor (Q * y m₁) + 1 : ℕ) : ℝ) ≤ Q * y m₁ + 1
        push_cast
        linarith [Nat.floor_le (mul_nonneg hQ_pos.le (hy0 m₁))]
      have hj_low : y m₁ < (j : ℝ) / Q := (lt_div_iff₀ hQ_pos).mpr (by linarith)
      have hj_high : ((j : ℝ) + R) / Q < y m₂ := by
        rw [div_lt_iff₀ hQ_pos]
        have hQgap : 2 < Q * (y m₂ - y m₁) := by
          have := (div_lt_iff₀ hQ_pos).mp hy_gap
          linarith
        linarith
      have hj_lt_q : j < q k := by
        have h1 : (j : ℝ) < Q := by
          have hy2_le : y m₂ * Q ≤ Q := by nlinarith [hy1 m₂]
          have h2 : (j : ℝ) + R < y m₂ * Q := (div_lt_iff₀ hQ_pos).mp hj_high
          linarith
        exact Nat.cast_lt.mp h1
      let S : Finset ℕ := (Finset.Icc m₁ m₂).filter (fun n => y n ≤ (j : ℝ) / Q)
      have hS_ne : S.Nonempty := by
        refine ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm₂_ge⟩, hj_low.le⟩⟩
      let nstar : ℕ := S.max' hS_ne
      have hnstar_mem : nstar ∈ S := Finset.max'_mem S hS_ne
      have hnstar_Icc : nstar ∈ Finset.Icc m₁ m₂ := (Finset.mem_filter.mp hnstar_mem).1
      have hnstar_ge : m₁ ≤ nstar := (Finset.mem_Icc.mp hnstar_Icc).1
      have hnstar_le : nstar ≤ m₂ := (Finset.mem_Icc.mp hnstar_Icc).2
      have hnstar_y : y nstar ≤ (j : ℝ) / Q := (Finset.mem_filter.mp hnstar_mem).2
      have hnstar_lt : nstar < m₂ := by
        refine lt_of_le_of_ne hnstar_le ?_
        intro heq
        rw [heq] at hnstar_y
        have hRdiv : (j : ℝ) / Q < ((j : ℝ) + R) / Q := by
          rw [div_lt_div_iff_of_pos_right hQ_pos]
          linarith
        linarith
      have hnext_not_S : nstar + 1 ∉ S := by
        intro hmem
        have hle := Finset.le_max' S (nstar + 1) hmem
        omega
      have hnext_Icc : nstar + 1 ∈ Finset.Icc m₁ m₂ :=
        Finset.mem_Icc.mpr ⟨by omega, hnstar_lt⟩
      have hnext_gt : (j : ℝ) / Q < y (nstar + 1) :=
        lt_of_not_ge fun hle => hnext_not_S (Finset.mem_filter.mpr ⟨hnext_Icc, hle⟩)
      have hnext_lt : y (nstar + 1) < ((j : ℝ) + R) / Q := by
        have hstep := hu_step nstar hnstar_ge
        rw [← hy_diff nstar (nstar + 1)] at hstep
        have hadd : (j : ℝ) / Q + R / Q = ((j : ℝ) + R) / Q := by ring
        linarith
      have hinU : y (nstar + 1) ∈ U k :=
        Set.mem_iUnion.mpr ⟨⟨j, hj_lt_q⟩, hnext_gt, hnext_lt⟩
      exact hyU (nstar + 1) k hinU
    · have habs : |t| = t := abs_of_pos ht_pos
      have hy_diff : ∀ i j, y i - y j = u i - u j := by
        intro i j
        dsimp only [y, u]
        rw [habs]
        ring
      have hy_gap : 2 / Q < y m₁ - y m₂ := by
        rw [hy_diff m₁ m₂]
        exact hu_gap
      let j : ℕ := Nat.floor (Q * y m₂) + 1
      have hj_gt : Q * y m₂ < (j : ℝ) := by
        change Q * y m₂ < ((Nat.floor (Q * y m₂) + 1 : ℕ) : ℝ)
        push_cast
        exact Nat.lt_floor_add_one (Q * y m₂)
      have hj_le : (j : ℝ) ≤ Q * y m₂ + 1 := by
        change ((Nat.floor (Q * y m₂) + 1 : ℕ) : ℝ) ≤ Q * y m₂ + 1
        push_cast
        linarith [Nat.floor_le (mul_nonneg hQ_pos.le (hy0 m₂))]
      have hj_low : y m₂ < (j : ℝ) / Q := (lt_div_iff₀ hQ_pos).mpr (by linarith)
      have hj_high : ((j : ℝ) + R) / Q < y m₁ := by
        rw [div_lt_iff₀ hQ_pos]
        have hQgap : 2 < Q * (y m₁ - y m₂) := by
          have := (div_lt_iff₀ hQ_pos).mp hy_gap
          linarith
        linarith
      have hj_lt_q : j < q k := by
        have h1 : (j : ℝ) < Q := by
          have hy1_le : y m₁ * Q ≤ Q := by nlinarith [hy1 m₁]
          have h2 : (j : ℝ) + R < y m₁ * Q := (div_lt_iff₀ hQ_pos).mp hj_high
          linarith
        exact Nat.cast_lt.mp h1
      let S : Finset ℕ := (Finset.Icc m₁ m₂).filter (fun n => ((j : ℝ) + R) / Q ≤ y n)
      have hS_ne : S.Nonempty := by
        refine ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm₂_ge⟩, hj_high.le⟩⟩
      let nstar : ℕ := S.max' hS_ne
      have hnstar_mem : nstar ∈ S := Finset.max'_mem S hS_ne
      have hnstar_Icc : nstar ∈ Finset.Icc m₁ m₂ := (Finset.mem_filter.mp hnstar_mem).1
      have hnstar_ge : m₁ ≤ nstar := (Finset.mem_Icc.mp hnstar_Icc).1
      have hnstar_le : nstar ≤ m₂ := (Finset.mem_Icc.mp hnstar_Icc).2
      have hnstar_y : ((j : ℝ) + R) / Q ≤ y nstar := (Finset.mem_filter.mp hnstar_mem).2
      have hnstar_lt : nstar < m₂ := by
        refine lt_of_le_of_ne hnstar_le ?_
        intro heq
        rw [heq] at hnstar_y
        have hRdiv : (j : ℝ) / Q < ((j : ℝ) + R) / Q := by
          rw [div_lt_div_iff_of_pos_right hQ_pos]
          linarith
        linarith
      have hnext_not_S : nstar + 1 ∉ S := by
        intro hmem
        have hle := Finset.le_max' S (nstar + 1) hmem
        omega
      have hnext_Icc : nstar + 1 ∈ Finset.Icc m₁ m₂ :=
        Finset.mem_Icc.mpr ⟨by omega, hnstar_lt⟩
      have hnext_lt : y (nstar + 1) < ((j : ℝ) + R) / Q :=
        lt_of_not_ge fun hle => hnext_not_S (Finset.mem_filter.mpr ⟨hnext_Icc, hle⟩)
      have hnext_gt : (j : ℝ) / Q < y (nstar + 1) := by
        have hstep := hu_step nstar hnstar_ge
        rw [← hy_diff nstar (nstar + 1)] at hstep
        have hsubQ : ((j : ℝ) + R) / Q - R / Q = (j : ℝ) / Q := by ring
        linarith
      have hinU : y (nstar + 1) ∈ U k :=
        Set.mem_iUnion.mpr ⟨⟨j, hj_lt_q⟩, hnext_gt, hnext_lt⟩
      exact hyU (nstar + 1) k hinU
