import OMAStatements.S_mo_477606

/-! The moment estimate and summability argument are from @Aryan-Poonacha (#85667).
The final step uses domination by the limit and Vitali convergence. -/

namespace OMA.Sol_mo_477606

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `x^(k+1) - y^(k+1) ≤ (k+1) (x - y) x^k` for `0 ≤ y ≤ x`. -/
theorem pow_sub_pow_le (k : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    x ^ (k + 1) - y ^ (k + 1) ≤ ((k : ℝ) + 1) * (x - y) * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : 0 ≤ x := hy.trans hxy
    have h1 : y ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ hy hxy _
    push_cast
    simp only [pow_succ] at ih h1 ⊢
    linarith only [mul_le_mul_of_nonneg_left ih hx, mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hxy)]

end OMA.Sol_mo_477606

open MeasureTheory Filter in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_477606.main := by
  intro Ω m μ _ ℱ X hX hpos hsum p hp1 hptop
  have hXm : ∀ n, StronglyMeasurable (X n) := fun n => ((hX n).mono (ℱ.le n) le_rfl).stronglyMeasurable
  have hgood : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ X (n + 1) ω) ∧ HasSum (fun n => X (n + 1) ω) 1 := by
    filter_upwards [ae_all_iff.2 hpos, hsum] with ω h1 h2 using ⟨h1, h2⟩
  have hX01 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X (n + 1) ω ∧ X (n + 1) ω ≤ 1 := fun n => by
    filter_upwards [hgood] with ω h
    exact ⟨h.1 n, le_hasSum h.2 n (fun j _ => h.1 j)⟩
  have ib : ∀ f : Ω → ℝ, StronglyMeasurable f → ∀ C : ℝ, (∀ᵐ ω ∂μ, |f ω| ≤ C) → Integrable f μ :=
    fun f hf C h => Integrable.of_bound hf.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using h)
  have hXint : ∀ n, Integrable (X (n + 1)) μ := fun n => ib _ (hXm _) 1 (by
    filter_upwards [hX01 n] with ω h
    rw [abs_of_nonneg h.1]; exact h.2)
  set a : ℕ → Ω → ℝ := fun n => μ[X (n + 1) | ℱ n] with ha
  have ha_meas : ∀ n, StronglyMeasurable[ℱ n] (a n) := fun n => stronglyMeasurable_condExp
  have ham : ∀ n, StronglyMeasurable (a n) := fun n => (ha_meas n).mono (ℱ.le n)
  have ha01 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ a n ω ∧ a n ω ≤ 1 := fun n => by
    have h0 : 0 ≤ᵐ[μ] a n := condExp_nonneg ((hX01 n).mono fun ω h => h.1)
    have h1 : a n ≤ᵐ[μ] μ[(fun _ => (1 : ℝ)) | ℱ n] :=
      condExp_mono (hXint n) (integrable_const 1) ((hX01 n).mono fun ω h => h.2)
    rw [condExp_const (ℱ.le n)] at h1
    filter_upwards [h0, h1] with ω h0 h1 using ⟨h0, h1⟩
  have hG : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ X (n + 1) ω) ∧ HasSum (fun n => X (n + 1) ω) 1 ∧
      ∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1 := by
    filter_upwards [hgood, ae_all_iff.2 ha01] with ω h1 h2 using ⟨h1.1, h1.2, h2⟩
  set A : ℕ → Ω → ℝ := fun N ω => ∑ n ∈ Finset.range N, a n ω with hA
  -- pointwise facts on the good set
  have A_nonneg : ∀ ω, (∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1) → ∀ N, 0 ≤ A N ω := fun ω h N =>
    Finset.sum_nonneg fun n _ => (h n).1
  have A_mono : ∀ ω, (∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1) → Monotone fun N => A N ω := fun ω h N M hNM =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun n _ _ => (h n).1
  have A_le : ∀ ω, (∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1) → ∀ N, A N ω ≤ N := fun ω h N => by
    have := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => (h n).2
    simpa using this
  have A_succ : ∀ j ω, A (j + 1) ω = A j ω + a j ω := fun j ω => Finset.sum_range_succ _ _
  have hAF : ∀ N j, N ≤ j + 1 → StronglyMeasurable[ℱ j] (A N) := fun N j hN => by
    have : StronglyMeasurable[ℱ j] (∑ n ∈ Finset.range N, a n) :=
      Finset.stronglyMeasurable_sum _ fun n hn =>
        (ha_meas n).mono (ℱ.mono (by simp at hn; omega))
    convert this using 1
    funext ω; simp [hA]
  have hAm : ∀ N, StronglyMeasurable (A N) := fun N => (hAF N N (by omega)).mono (ℱ.le N)
  -- integrability of the bounded functions used below
  have iA : ∀ N k, Integrable (fun ω => A N ω ^ k) μ := fun N k =>
    ib _ ((hAm N).pow k) ((N : ℝ) ^ k) (by
      filter_upwards [hG] with ω h
      rw [abs_of_nonneg (pow_nonneg (A_nonneg ω h.2.2 N) k)]
      exact pow_le_pow_left₀ (A_nonneg ω h.2.2 N) (A_le ω h.2.2 N) k)
  have iXA : ∀ j N k, Integrable (fun ω => X (j + 1) ω * A N ω ^ k) μ := fun j N k =>
    (iA N k).bdd_mul (c := 1) (hXm _).aestronglyMeasurable (by
      filter_upwards [hX01 j] with ω h
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  have iaA : ∀ j N k, Integrable (fun ω => a j ω * A N ω ^ k) μ := fun j N k =>
    (iA N k).bdd_mul (c := 1) (ham j).aestronglyMeasurable (by
      filter_upwards [ha01 j] with ω h
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  -- the moment bound
  have moment : ∀ k N, ∫ ω, A N ω ^ k ∂μ ≤ (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro N; simp
    | succ k ih =>
      intro N
      have swap : ∀ j, ∫ ω, a j ω * A (j + 1) ω ^ k ∂μ = ∫ ω, X (j + 1) ω * A (j + 1) ω ^ k ∂μ := by
        intro j
        have hg : StronglyMeasurable[ℱ j] (fun ω => A (j + 1) ω ^ k) := (hAF (j + 1) j le_rfl).pow k
        have hc := condExp_mul_of_stronglyMeasurable_right (μ := μ) hg (iXA j (j + 1) k) (hXint j)
        rw [← integral_condExp (ℱ.le j) (f := fun ω => X (j + 1) ω * A (j + 1) ω ^ k)]
        exact integral_congr_ae hc.symm
      have step : ∀ j ∈ Finset.range N, ∫ ω, (A (j + 1) ω ^ (k + 1) - A j ω ^ (k + 1)) ∂μ ≤
          ((k : ℝ) + 1) * ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ := by
        intro j hj
        have hjN : j + 1 ≤ N := by simp at hj; omega
        calc ∫ ω, (A (j + 1) ω ^ (k + 1) - A j ω ^ (k + 1)) ∂μ
            ≤ ∫ ω, ((k : ℝ) + 1) * (a j ω * A (j + 1) ω ^ k) ∂μ := by
              apply integral_mono_ae ((iA _ _).sub (iA _ _)) ((iaA j (j + 1) k).const_mul _)
              filter_upwards [hG] with ω h
              have hle : A j ω ≤ A (j + 1) ω := A_mono ω h.2.2 (Nat.le_succ j)
              have := OMA.Sol_mo_477606.pow_sub_pow_le k (x := A (j + 1) ω) (y := A j ω)
                (A_nonneg ω h.2.2 j) hle
              have e : A (j + 1) ω - A j ω = a j ω := by rw [A_succ]; ring
              rw [e] at this
              exact this.trans_eq (by ring)
          _ = ((k : ℝ) + 1) * ∫ ω, X (j + 1) ω * A (j + 1) ω ^ k ∂μ := by
              rw [integral_const_mul, swap j]
          _ ≤ ((k : ℝ) + 1) * ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply integral_mono_ae (iXA j (j + 1) k) (iXA j N k)
              filter_upwards [hG] with ω h
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (A_nonneg ω h.2.2 _) (A_mono ω h.2.2 hjN) k) (h.1 j)
      have tele : ∫ ω, A N ω ^ (k + 1) ∂μ =
          ∑ j ∈ Finset.range N, ∫ ω, (A (j + 1) ω ^ (k + 1) - A j ω ^ (k + 1)) ∂μ := by
        have hs := integral_finsetSum (μ := μ) (Finset.range N)
          (f := fun j ω => A (j + 1) ω ^ (k + 1) - A j ω ^ (k + 1)) (fun j _ => (iA _ _).sub (iA _ _))
        rw [← hs]
        congr 1
        funext ω
        rw [Finset.sum_range_sub (fun j => A j ω ^ (k + 1))]
        simp [hA]
      have hsumX : ∑ j ∈ Finset.range N, ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ ≤ ∫ ω, A N ω ^ k ∂μ := by
        rw [← integral_finsetSum _ fun j _ => iXA j N k]
        apply integral_mono_ae (integrable_finsetSum _ fun j _ => iXA j N k) (iA N k)
        filter_upwards [hG] with ω h
        rw [← Finset.sum_mul]
        have hs : ∑ j ∈ Finset.range N, X (j + 1) ω ≤ 1 :=
          sum_le_hasSum _ (fun i _ => h.1 i) h.2.1
        have := pow_nonneg (A_nonneg ω h.2.2 N) k
        nlinarith
      calc ∫ ω, A N ω ^ (k + 1) ∂μ
          ≤ ∑ j ∈ Finset.range N, ((k : ℝ) + 1) * ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ := by
            rw [tele]; exact Finset.sum_le_sum step
        _ = ((k : ℝ) + 1) * ∑ j ∈ Finset.range N, ∫ ω, X (j + 1) ω * A N ω ^ k ∂μ := by
            rw [Finset.mul_sum]
        _ ≤ ((k : ℝ) + 1) * (k.factorial : ℝ) := by
            apply mul_le_mul_of_nonneg_left (hsumX.trans (ih N)) (by positivity)
        _ = ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
  -- the supremum of the partial sums has finite moments
  have supmom : ∀ k : ℕ, ∫⁻ ω, ⨆ N, ENNReal.ofReal (A N ω) ^ k ∂μ ≤ (k.factorial : ℝ≥0∞) := by
    intro k
    rw [lintegral_iSup' (fun N => ((hAm N).measurable.ennreal_ofReal.pow_const k).aemeasurable)]
    · apply iSup_le
      intro N
      have e : ∫⁻ ω, ENNReal.ofReal (A N ω) ^ k ∂μ = ENNReal.ofReal (∫ ω, A N ω ^ k ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (iA N k)]
        · apply lintegral_congr_ae
          filter_upwards [hG] with ω h
          rw [ENNReal.ofReal_pow (A_nonneg ω h.2.2 N)]
        · filter_upwards [hG] with ω h
          exact pow_nonneg (A_nonneg ω h.2.2 N) k
      rw [e]
      calc ENNReal.ofReal (∫ ω, A N ω ^ k ∂μ) ≤ ENNReal.ofReal (k.factorial : ℝ) :=
            ENNReal.ofReal_le_ofReal (moment k N)
        _ = (k.factorial : ℝ≥0∞) := by simp
    · filter_upwards [hG] with ω h
      intro N M hNM
      exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal (A_mono ω h.2.2 hNM)) k
  -- almost sure summability
  have hfin : ∀ᵐ ω ∂μ, (⨆ N, ENNReal.ofReal (A N ω) ^ 1) < ∞ := by
    apply ae_lt_top' (AEMeasurable.iSup fun N =>
      ((hAm N).measurable.ennreal_ofReal.pow_const 1).aemeasurable)
    exact ne_top_of_le_ne_top (by simp) (supmom 1)
  set S : Ω → ℝ := fun ω => ∑' n, a n ω with hS
  have hconv : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ a n ω ∧ a n ω ≤ 1) ∧ HasSum (fun n => a n ω) (S ω) := by
    filter_upwards [hG, hfin] with ω h hf
    refine ⟨h.2.2, ?_⟩
    have hb : ∀ N, A N ω ≤ (⨆ N, ENNReal.ofReal (A N ω) ^ 1).toReal := fun N => by
      have : ENNReal.ofReal (A N ω) ^ 1 ≤ ⨆ N, ENNReal.ofReal (A N ω) ^ 1 :=
        le_iSup (fun N => ENNReal.ofReal (A N ω) ^ 1) N
      rw [pow_one] at this
      have := ENNReal.toReal_mono hf.ne this
      rwa [ENNReal.toReal_ofReal (A_nonneg ω h.2.2 N)] at this
    exact (summable_of_sum_range_le (fun n => (h.2.2 n).1) hb).hasSum
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N => A N ω) atTop (𝓝 (S ω)) := by
    filter_upwards [hconv] with ω h using h.2.tendsto_sum_nat
  have hSmeas : AEStronglyMeasurable S μ :=
    (aemeasurable_of_tendsto_metrizable_ae' (fun N => (hAm N).measurable.aemeasurable) hlim).aestronglyMeasurable
  -- The least integer moment at or above p controls the Lᵖ norm on a probability space.
  let k := ⌈p.toReal⌉₊
  have hpk : p ≤ (k : ℝ≥0∞) := by
    simpa [ENNReal.ofReal_toReal hptop, k] using ENNReal.ofReal_le_ofReal (Nat.le_ceil p.toReal)
  have hSk : MemLp S (k : ℝ≥0∞) μ := by
    have hk : (k : ℝ≥0∞) ≠ 0 := ne_of_gt (zero_lt_one.trans_le (hp1.trans hpk))
    refine ⟨hSmeas, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hk (by simp)).2 ?_⟩
    simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((supmom k).trans_lt (by simp))
    filter_upwards [hconv, hlim] with ω h hl
    have h0 : 0 ≤ S ω := ge_of_tendsto' hl fun N =>
      Finset.sum_nonneg fun i _ => (h.1 i).1
    rw [Real.enorm_eq_ofReal h0]
    have ht : Tendsto (fun N => ENNReal.ofReal (A N ω) ^ k) atTop (𝓝 (ENNReal.ofReal (S ω) ^ k)) :=
      ((ENNReal.continuous_pow k).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp hl)
    exact le_of_tendsto' ht fun N => le_iSup (fun N => ENNReal.ofReal (A N ω) ^ k) N
  -- Every partial sum lies between zero and S, so S witnesses uniform integrability.
  have hSp := hSk.mono_exponent hpk
  refine ⟨S, hSp, tendsto_Lp_finite_of_tendsto_ae hp1 hptop
    (fun N => (hAm N).aestronglyMeasurable) hSp ?_ hlim⟩
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := hSp.eLpNorm_indicator_le hp1 hptop hε
  refine ⟨δ, hδ, fun N s hsm hμs => le_trans ?_ (hs s hsm hμs)⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hsm, eLpNorm_indicator_eq_eLpNorm_restrict hsm]
  apply eLpNorm_mono_ae_real
  apply ae_restrict_of_ae
  filter_upwards [hconv] with ω h
  have h0 : 0 ≤ A N ω := Finset.sum_nonneg fun n _ => (h.1 n).1
  rw [Real.norm_of_nonneg h0]
  exact sum_le_hasSum _ (fun i _ => (h.1 i).1) h.2
