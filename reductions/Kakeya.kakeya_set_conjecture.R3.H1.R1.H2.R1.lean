import OMAReductions.R_Kakeya_kakeya_set_conjecture_R3_H1_R1

/-!
# Kakeya maximal estimate above dimension 10000: a priori bound plus density

Write `M_δ f (ω) = sup_x (∫_T |f|) / |T|` with `T = T(x, ω, δ)` the δ-tube of length one in
direction `ω`. The leaf asks for `‖M_δ f‖_{L^n(S^{n-1})} ≤ C δ^{-ε} ‖f‖_{L^n}` for every
`f ∈ L^n`, together with `M_δ f ∈ L^n(S^{n-1})`.

This file proves that it is enough to treat continuous compactly supported `f`, and only
small `δ`:

* Hölder on a single tube gives the pointwise bound `M_δ h ≤ |B_δ|^{-1/n} ‖h‖_n`.
  Together with sublinearity this yields `|M_δ f - M_δ g| ≤ |B_δ|^{-1/n} ‖f - g‖_n`.
* Hence, for `g_k` continuous with compact support and `g_k → f` in `L^n`, the maximal
  functions `M_δ g_k` converge to `M_δ f` uniformly. This transfers measurability (H1)
  and the a priori estimate (H2) from `C_c` to all of `L^n`.
* For `δ` above any fixed `δ₀ > 0` the pointwise bound alone gives the estimate with a
  constant depending on `δ₀`, since `δ^{-ε} ≥ 1` for `δ ≤ 1`.

H1 is the qualitative statement (measurability on the sphere for `C_c` data). H2 is the
quantitative a priori Kakeya maximal estimate for `C_c` data and `δ ≤ δ₀`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1

private def tube {n : ℕ} (x ω : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ

private noncomputable def avg {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ω x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (∫⁻ y in tube x ω δ, ‖f y‖ₑ) / volume (tube x ω δ)

private noncomputable def mx {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ω : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ x, avg δ f ω x

private noncomputable def sph (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val

private noncomputable def kd (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) ^ (-(1 / (n : ℝ)))

private noncomputable def sw (n : ℕ) : ℝ≥0∞ :=
  sph n Set.univ ^ (1 / (n : ℝ))

private lemma ball_sub_tube {n : ℕ} (x ω : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Metric.ball x δ ⊆ tube x ω δ := by
  intro y hy
  refine Set.mem_iUnion₂.2 ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  simpa using hy

private lemma tube_sub_ball {n : ℕ} (x ω : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    tube x ω δ ⊆ Metric.ball x (‖ω‖ + δ) := by
  intro y hy
  obtain ⟨t, ⟨ht0, ht1⟩, hy⟩ := Set.mem_iUnion₂.1 hy
  rw [Metric.mem_ball] at hy ⊢
  have h1 : dist (x + t • ω) x ≤ ‖ω‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [norm_nonneg ω, abs_nonneg t]
  linarith [dist_triangle y (x + t • ω) x]

private lemma ball_le_tube {n : ℕ} (x ω : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) ≤ volume (tube x ω δ) := by
  calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)
      = volume (Metric.ball x δ) := (Measure.addHaar_ball_center volume x δ).symm
    _ ≤ volume (tube x ω δ) := measure_mono (ball_sub_tube x ω δ)

private lemma kd_ne_top {n : ℕ} {δ : ℝ} (hδ : 0 < δ) : kd n δ ≠ ⊤ := by
  unfold kd
  rw [ENNReal.rpow_neg]
  exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos
    (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) _ hδ)
    measure_ball_lt_top.ne).ne'

private lemma kd_anti {n : ℕ} {δ₀ δ : ℝ} (h : δ₀ ≤ δ) : kd n δ ≤ kd n δ₀ := by
  unfold kd
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball h))
    (by positivity))

private lemma sw_ne_top (n : ℕ) : sw n ≠ ⊤ := by
  unfold sw sph
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    Measure.toSphere_apply_univ]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)

/-- Hölder on one tube: the average of `|h|` is at most `|B_δ|^{-1/n} ‖h‖_n`. -/
private lemma avg_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (h : EuclideanSpace ℝ (Fin n) → ℂ) (hh : AEStronglyMeasurable h volume)
    (ω x : EuclideanSpace ℝ (Fin n)) :
    avg δ h ω x ≤ kd n δ * eLpNorm h n volume := by
  have hT0 : volume (tube x ω δ) ≠ 0 :=
    ((Metric.measure_ball_pos volume _ hδ).trans_le (ball_le_tube x ω δ)).ne'
  have hTt : volume (tube x ω δ) ≠ ⊤ :=
    ((measure_mono (tube_sub_ball x ω δ)).trans_lt measure_ball_lt_top).ne
  have hn1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  have hH : (∫⁻ y in tube x ω δ, ‖h y‖ₑ) ≤
      eLpNorm h n volume * volume (tube x ω δ) ^ (1 - 1 / (n : ℝ)) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict (tube x ω δ)) hn1 hh.restrict
    rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, ENNReal.toReal_natCast,
      ENNReal.toReal_one, div_one] at this
    exact this.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  have hsplit : volume (tube x ω δ) ^ (1 - 1 / (n : ℝ)) =
      volume (tube x ω δ) * volume (tube x ω δ) ^ (-(1 / (n : ℝ))) := by
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hT0 hTt, ENNReal.rpow_one]
  have hK : volume (tube x ω δ) ^ (-(1 / (n : ℝ))) ≤ kd n δ := by
    unfold kd
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ball_le_tube x ω δ) (by positivity))
  unfold avg
  calc (∫⁻ y in tube x ω δ, ‖h y‖ₑ) / volume (tube x ω δ)
      ≤ (eLpNorm h n volume * volume (tube x ω δ) ^ (1 - 1 / (n : ℝ))) /
          volume (tube x ω δ) := by gcongr
    _ = eLpNorm h n volume * volume (tube x ω δ) ^ (-(1 / (n : ℝ))) := by
        rw [hsplit, mul_comm (volume (tube x ω δ)) _, ← mul_assoc,
          ENNReal.mul_div_cancel_right hT0 hTt]
    _ ≤ kd n δ * eLpNorm h n volume := by
        rw [mul_comm]; gcongr

/-- Sublinearity of a single tube average. -/
private lemma avg_le_add {n : ℕ} (δ : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : AEStronglyMeasurable g volume) (ω x : EuclideanSpace ℝ (Fin n)) :
    avg δ f ω x ≤ avg δ g ω x + avg δ (f - g) ω x := by
  unfold avg
  rw [← ENNReal.add_div]
  gcongr
  calc (∫⁻ y in tube x ω δ, ‖f y‖ₑ)
      ≤ ∫⁻ y in tube x ω δ, (‖g y‖ₑ + ‖(f - g) y‖ₑ) := by
        refine lintegral_mono fun y => ?_
        calc ‖f y‖ₑ = ‖g y + (f - g) y‖ₑ := by simp
          _ ≤ _ := enorm_add_le _ _
    _ = _ := lintegral_add_left' hg.enorm.restrict _

/-- `M_δ f ≤ M_δ g + |B_δ|^{-1/n} ‖f - g‖_n` pointwise. -/
private lemma mx_le_add {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : AEStronglyMeasurable g volume)
    (hfg : AEStronglyMeasurable (f - g) volume) (ω : EuclideanSpace ℝ (Fin n)) :
    mx δ f ω ≤ mx δ g ω + kd n δ * eLpNorm (f - g) n volume := by
  unfold mx
  exact iSup_le fun x => (avg_le_add δ f g hg ω x).trans
    (add_le_add (le_iSup (fun x => avg δ g ω x) x) (avg_le hn hδ _ hfg ω x))

private lemma mx_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : AEStronglyMeasurable f volume)
    (ω : EuclideanSpace ℝ (Fin n)) :
    mx δ f ω ≤ kd n δ * eLpNorm f n volume :=
  iSup_le fun x => avg_le hn hδ f hf ω x

private lemma tendsto_of_close {u c : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (hc : Tendsto c atTop (𝓝 0)) (h1 : ∀ k, a ≤ u k + c k) (h2 : ∀ k, u k ≤ a + c k) :
    Tendsto u atTop (𝓝 a) := by
  rw [ENNReal.tendsto_nhds ha]
  intro ε hε
  filter_upwards [(tendsto_order.1 hc).2 ε hε] with k hk
  refine ⟨tsub_le_iff_right.2 ((h1 k).trans ?_), (h2 k).trans ?_⟩ <;> gcongr

/-- Constant functions on the sphere. -/
private lemma eLpNorm_const_sph {n : ℕ} (hn : 1 ≤ n) (c : ℝ≥0∞) :
    eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => c) n (sph n) = c * sw n := by
  rw [eLpNorm_const' c (by exact_mod_cast (show n ≠ 0 by omega)) (ENNReal.natCast_ne_top n),
    enorm_eq_self, ENNReal.toReal_natCast]
  rfl

/-- The density step: measurability and the a priori bound pass from `C_c` to `L^n`. -/
private lemma density {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : MemLp f n volume)
    (hmeas : ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Continuous g → HasCompactSupport g →
      AEStronglyMeasurable (mx δ g) (sph n))
    (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hbd : (∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Continuous g → HasCompactSupport g →
      eLpNorm (mx δ g) n (sph n) ≤ A * eLpNorm g n volume) ∨
      kd n δ * sw n ≤ A) :
    AEStronglyMeasurable (mx δ f) (sph n) ∧
      eLpNorm (mx δ f) n (sph n) ≤ A * eLpNorm f n volume := by
  have hn1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  have hex : ∀ k : ℕ, ∃ g : EuclideanSpace ℝ (Fin n) → ℂ, HasCompactSupport g ∧
      eLpNorm (f - g) n volume ≤ (k : ℝ≥0∞)⁻¹ ∧ Continuous g ∧ MemLp g n volume :=
    fun k => hf.exists_hasCompactSupport_eLpNorm_sub_le (ENNReal.natCast_ne_top n)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  choose g hgc hgd hgcont hgm using hex
  have hfa := hf.aestronglyMeasurable
  have hga : ∀ k, AEStronglyMeasurable (g k) volume := fun k => (hgm k).aestronglyMeasurable
  have hkd := kd_ne_top (n := n) hδ
  have hc : Tendsto (fun k : ℕ => kd n δ * (k : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hkd)
  have hdk : ∀ k, kd n δ * eLpNorm (f - g k) n volume ≤ kd n δ * (k : ℝ≥0∞)⁻¹ :=
    fun k => by gcongr; exact hgd k
  have hdk' : ∀ k, kd n δ * eLpNorm (g k - f) n volume ≤ kd n δ * (k : ℝ≥0∞)⁻¹ :=
    fun k => by rw [eLpNorm_sub_comm]; exact hdk k
  have hfin : ∀ ω, mx δ f ω ≠ ⊤ := fun ω =>
    ((mx_le hn hδ f hfa ω).trans_lt
      (ENNReal.mul_lt_top hkd.lt_top hf.eLpNorm_lt_top)).ne
  have hmf : AEStronglyMeasurable (mx δ f) (sph n) := by
    refine (aemeasurable_of_tendsto_metrizable_ae'
      (fun k => (hmeas (g k) (hgcont k) (hgc k)).aemeasurable)
      (ae_of_all _ fun ω => ?_)).aestronglyMeasurable
    refine tendsto_of_close (hfin ω) hc (fun k => ?_) (fun k => ?_)
    · exact (mx_le_add hn hδ f (g k) (hga k) (hfa.sub (hga k)) ω).trans
        (by gcongr; exact hgd k)
    · exact (mx_le_add hn hδ (g k) f hfa ((hga k).sub hfa) ω).trans
        (by gcongr; rw [eLpNorm_sub_comm]; exact hgd k)
  refine ⟨hmf, ?_⟩
  rcases hbd with hbd | hbd
  · have hk : ∀ k : ℕ, eLpNorm (mx δ f) n (sph n) ≤
        A * eLpNorm f n volume + (A + kd n δ * sw n) * (k : ℝ≥0∞)⁻¹ := by
      intro k
      have hpt : ∀ ω, ‖mx δ f ω‖ₑ ≤
          ‖(mx δ (g k) + fun _ : EuclideanSpace ℝ (Fin n) =>
            kd n δ * eLpNorm (f - g k) n volume) ω‖ₑ := by
        intro ω
        simp only [enorm_eq_self, Pi.add_apply]
        exact mx_le_add hn hδ f (g k) (hga k) (hfa.sub (hga k)) ω
      have hg_le : eLpNorm (g k) n volume ≤ eLpNorm f n volume + (k : ℝ≥0∞)⁻¹ := by
        have h := eLpNorm_sub_le hfa (hfa.sub (hga k)) hn1
        rw [sub_sub_cancel] at h
        exact h.trans (by gcongr; exact hgd k)
      calc eLpNorm (mx δ f) n (sph n)
          ≤ eLpNorm (mx δ (g k) + fun _ : EuclideanSpace ℝ (Fin n) =>
              kd n δ * eLpNorm (f - g k) n volume) n (sph n) :=
            eLpNorm_mono_enorm hpt
        _ ≤ eLpNorm (mx δ (g k)) n (sph n) +
            eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) =>
              kd n δ * eLpNorm (f - g k) n volume) n (sph n) :=
            eLpNorm_add_le (hmeas (g k) (hgcont k) (hgc k)) aestronglyMeasurable_const hn1
        _ ≤ A * (eLpNorm f n volume + (k : ℝ≥0∞)⁻¹) + kd n δ * (k : ℝ≥0∞)⁻¹ * sw n := by
            rw [eLpNorm_const_sph hn]
            gcongr
            · exact (hbd (g k) (hgcont k) (hgc k)).trans (by gcongr)
            · exact hgd k
        _ = A * eLpNorm f n volume + (A + kd n δ * sw n) * (k : ℝ≥0∞)⁻¹ := by ring
    have hlim : Tendsto (fun k : ℕ => A * eLpNorm f n volume +
        (A + kd n δ * sw n) * (k : ℝ≥0∞)⁻¹) atTop (𝓝 (A * eLpNorm f n volume)) := by
      have := tendsto_const_nhds (x := A * eLpNorm f n volume) (f := (atTop : Filter ℕ)) |>.add
        (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
          (Or.inr (ENNReal.add_ne_top.2 ⟨hA, ENNReal.mul_ne_top hkd (sw_ne_top n)⟩)))
      simpa using this
    exact ge_of_tendsto' hlim hk
  · have hpt : ∀ ω, ‖mx δ f ω‖ₑ ≤
        ‖(fun _ : EuclideanSpace ℝ (Fin n) => kd n δ * eLpNorm f n volume) ω‖ₑ := by
      intro ω
      simp only [enorm_eq_self]
      exact mx_le hn hδ f hfa ω
    calc eLpNorm (mx δ f) n (sph n)
        ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => kd n δ * eLpNorm f n volume) n
            (sph n) := eLpNorm_mono_enorm hpt
      _ = kd n δ * sw n * eLpNorm f n volume := by
          rw [eLpNorm_const_sph hn]; ring
      _ ≤ A * eLpNorm f n volume := by gcongr

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Continuous f → HasCompactSupport f →
    AEStronglyMeasurable (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Continuous f → HasCompactSupport f →
    eLpNorm (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) n
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ≤
      ENNReal.ofReal (C * δ ^ (-ε)) * eLpNorm f n volume

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 n hn _ ε hε
  have hn1 : 1 ≤ n := by omega
  obtain ⟨C₀, hC₀, δ₀, hδ₀, hbd⟩ := h2 n hn ε hε
  refine ⟨C₀ + (kd n δ₀ * sw n).toReal, add_pos_of_pos_of_nonneg hC₀ ENNReal.toReal_nonneg, ?_⟩
  intro δ hδ hδ1 f hf
  have hpow : 1 ≤ δ ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hmeas : ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Continuous g → HasCompactSupport g →
      AEStronglyMeasurable (mx δ g) (sph n) :=
    fun g hg hgc => h1 n hn δ hδ hδ1 g hg hgc
  have hbd' : (∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Continuous g → HasCompactSupport g →
      eLpNorm (mx δ g) n (sph n) ≤
        ENNReal.ofReal ((C₀ + (kd n δ₀ * sw n).toReal) * δ ^ (-ε)) * eLpNorm g n volume) ∨
      kd n δ * sw n ≤ ENNReal.ofReal ((C₀ + (kd n δ₀ * sw n).toReal) * δ ^ (-ε)) := by
    rcases le_or_gt δ δ₀ with hle | hlt
    · left
      intro g hg hgc
      refine (hbd δ hδ hle g hg hgc).trans ?_
      gcongr
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · right
      calc kd n δ * sw n ≤ kd n δ₀ * sw n := by gcongr; exact kd_anti hlt.le
        _ = ENNReal.ofReal (kd n δ₀ * sw n).toReal :=
            (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (kd_ne_top hδ₀) (sw_ne_top n))).symm
        _ ≤ _ := by
            gcongr
            calc (kd n δ₀ * sw n).toReal ≤ C₀ + (kd n δ₀ * sw n).toReal := by linarith
              _ = (C₀ + (kd n δ₀ * sw n).toReal) * 1 := (mul_one _).symm
              _ ≤ _ := by gcongr
  obtain ⟨hm, hb⟩ := density hn1 hδ f hf hmeas _ ENNReal.ofReal_ne_top hbd'
  exact ⟨⟨hm, hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩, hb⟩

end OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1
