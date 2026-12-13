import OMAStatements.S_mo_500661

open MeasureTheory Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction

namespace WeakNormLaw

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def score (v x : H) : ℝ := Real.sqrt (2 * inner ℝ v x - ‖v‖ ^ 2)

theorem score_bound (v x : H) : score v x ≤ ‖x‖ := by
  apply (Real.sqrt_le_iff).2
  exact ⟨norm_nonneg _, by linarith [norm_sub_sq_real v x, sq_nonneg ‖v - x‖]⟩

theorem score_self (x : H) : score x x = ‖x‖ := by
  simp [score, two_mul, Real.sqrt_sq (norm_nonneg x)]

noncomputable def partialMax (d : ℕ → H) : ℕ → H → ℝ
  | 0, _ => 0
  | n+1, x => max (partialMax d n x) (score (d n) x)

theorem partial_bounds (d : ℕ → H) (n : ℕ) (x : H) :
    0 ≤ partialMax d n x ∧ partialMax d n x ≤ ‖x‖ := by
  induction n with
  | zero => exact ⟨le_rfl, norm_nonneg _⟩
  | succ n ih => exact ⟨ih.1.trans (le_max_left _ _), max_le ih.2 (score_bound _ _)⟩

theorem partial_weak (d : ℕ → H) (n : ℕ) :
    Continuous (fun x : WeakSpace ℝ H => partialMax d n ((toWeakSpace ℝ H).symm x)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hlin : Continuous (fun x : WeakSpace ℝ H => inner ℝ (d n) ((toWeakSpace ℝ H).symm x)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (d n))
    exact ih.max (Real.continuous_sqrt.comp ((continuous_const.mul hlin).sub continuous_const))

theorem partial_limit (d : ℕ → H) (hd : DenseRange d) (x : H) :
    Tendsto (fun n => partialMax d n x) atTop (𝓝 ‖x‖) := by
  have hb : BddAbove (Set.range fun n => partialMax d n x) :=
    ⟨‖x‖, fun y ⟨n, he⟩ => he ▸ (partial_bounds d n x).2⟩
  have hm : Monotone (fun n => partialMax d n x) :=
    monotone_nat_of_le_succ (fun n => le_max_left _ _)
  have he : (⨆ n, partialMax d n x) = ‖x‖ := by
    refine le_antisymm (ciSup_le fun n => (partial_bounds d n x).2) ?_
    rw [← score_self x]
    apply hd.induction_on (p := fun v => score v x ≤ ⨆ n, partialMax d n x) x
    · apply isClosed_le _ continuous_const
      unfold score
      fun_prop
    · intro i
      exact (le_max_right (partialMax d i x) _).trans (le_ciSup hb (i+1))
  simpa only [he] using tendsto_atTop_ciSup hm hb

noncomputable def approx (d : ℕ → H) (n : ℕ) : WeakSpace ℝ H →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (partialMax d n ((toWeakSpace ℝ H).symm x)) n,
      (partial_weak d n).min continuous_const⟩ n (by
        intro x y
        have hx := (partial_bounds d n ((toWeakSpace ℝ H).symm x)).1
        have hy := (partial_bounds d n ((toWeakSpace ℝ H).symm y)).1
        change |min _ (n : ℝ) - min _ (n : ℝ)| ≤ n
        simpa only [sub_zero] using abs_sub_le_of_le_of_le (le_min hx (Nat.cast_nonneg n)) (min_le_right _ _)
          (le_min hy (Nat.cast_nonneg n)) (min_le_right _ _))

theorem approx_bounds (d : ℕ → H) (n : ℕ) (x : H) :
    0 ≤ approx d n (toWeakSpace ℝ H x) ∧ approx d n (toWeakSpace ℝ H x) ≤ ‖x‖ :=
  ⟨le_min (partial_bounds d n x).1 (Nat.cast_nonneg _),
    (min_le_left _ _).trans (partial_bounds d n x).2⟩

theorem approx_limit (d : ℕ → H) (hd : DenseRange d) (x : H) :
    Tendsto (fun n => approx d n (toWeakSpace ℝ H x)) atTop (𝓝 ‖x‖) := by
  apply (partial_limit d hd x).congr'
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (min_eq_left ((partial_bounds d n x).2.trans (hN.le.trans (Nat.cast_le.mpr hn)))).symm

theorem modulus (g : ℝ →ᵇ ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℝ, 0 ≤ s → s ≤ r →
      |g r - g s| ≤ δ * (1 + r) + C * (r - s) := by
  let R := (2 * ‖g‖) / δ
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 R) g.continuous.continuousOn) δ hd
  refine ⟨(2 * ‖g‖) / η, by positivity, ?_⟩
  intro r s hs hsr
  have hb : |g r - g s| ≤ 2 * ‖g‖ := by
    calc _ ≤ |g r| + |g s| := abs_sub _ _
         _ ≤ _ := by linarith [g.norm_coe_le_norm r, g.norm_coe_le_norm s,
           Real.norm_eq_abs (g r), Real.norm_eq_abs (g s)]
  have hr := hs.trans hsr
  have hdiff : 0 ≤ r - s := sub_nonneg.mpr hsr
  have hc : 0 ≤ 2 * ‖g‖ / η * (r - s) := by positivity
  by_cases hR : r ≤ R
  · by_cases hdist : r - s < η
    · have h := hu r ⟨hr,hR⟩ s ⟨hs,hsr.trans hR⟩
        (by simpa [Real.dist_eq, abs_of_nonneg hdiff] using hdist)
      rw [Real.dist_eq] at h
      nlinarith [mul_nonneg hd.le hr]
    · have h := mul_le_mul_of_nonneg_left (le_of_not_gt hdist)
          (show 0 ≤ 2 * ‖g‖ / η by positivity)
      rw [div_mul_cancel₀ _ hη.ne'] at h
      nlinarith [mul_nonneg hd.le hr]
  · have h := (div_lt_iff₀ hd).mp (lt_of_not_ge hR)
    nlinarith

end WeakNormLaw
namespace WeakNormLaw

open MeasureTheory Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem estimate_integral (ν : Measure H) [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : H => ‖x‖) ν)
    (g : ℝ →ᵇ ℝ) (p : H →ᵇ ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ ‖x‖)
    (δ C : ℝ) (hmod : ∀ r s : ℝ, 0 ≤ s → s ≤ r →
      |g r - g s| ≤ δ * (1 + r) + C * (r - s)) :
    |(∫ x, g ‖x‖ ∂ν) - ∫ x, g (p x) ∂ν| ≤
      δ * (1 + ∫ x, ‖x‖ ∂ν) + C * ((∫ x, ‖x‖ ∂ν) - ∫ x, p x ∂ν) := by
  have hg : Integrable (fun x : H => g ‖x‖) ν :=
    (g.compContinuous ⟨_, continuous_norm⟩).integrable ν
  have hgp : Integrable (fun x => g (p x)) ν := (g.compContinuous p.toContinuousMap).integrable ν
  have h₁ : Integrable (fun x : H => 1 + ‖x‖) ν := (integrable_const _).add hi
  have h₂ : Integrable (fun x : H => ‖x‖ - p x) ν := hi.sub (p.integrable ν)
  rw [← integral_sub hg hgp]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, (δ * (1 + ‖x‖) + C * (‖x‖ - p x)) ∂ν :=
      integral_mono (hg.sub hgp).abs ((h₁.const_mul δ).add (h₂.const_mul C))
        (fun x => hmod _ _ (hp x).1 (hp x).2)
    _ = _ := by
      rw [integral_add (h₁.const_mul δ) (h₂.const_mul C)]
      simp only [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hi,
        integral_sub hi (p.integrable ν), integral_const, probReal_univ, one_smul]

end WeakNormLaw

open WeakNormLaw in
theorem OMA.solution : type_of% @OMA.S_mo_500661.main := by
  intro H _ _ _ _ _ _ _ ι _ _ _ μs _ μ _ hweak hi hiμ hmom g
  let d := denseSeq H
  let wk : C(H, WeakSpace ℝ H) := ⟨toWeakSpace ℝ H, (toWeakSpaceCLM ℝ H).continuous⟩
  let p (n : ℕ) := (approx d n).compContinuous wk
  have hb (n : ℕ) (x : H) : 0 ≤ p n x ∧ p n x ≤ ‖x‖ := approx_bounds d n x
  have hp (x : H) : Tendsto (fun n => p n x) atTop (𝓝 ‖x‖) :=
    approx_limit d (denseRange_denseSeq H) x
  let m := ∫ x, ‖x‖ ∂μ
  let v := ∫ x, g ‖x‖ ∂μ
  have hpint : Tendsto (fun n => ∫ x, p n x ∂μ) atTop (𝓝 m) :=
    tendsto_integral_of_dominated_convergence (fun x : H => ‖x‖)
      (fun n => (p n).continuous.aestronglyMeasurable) hiμ
      (fun n => ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb n x).1]
                                         using (hb n x).2)
      (ae_of_all _ hp)
  have hgint : Tendsto (fun n => ∫ x, g (p n x) ∂μ) atTop (𝓝 v) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => (g.continuous.comp (p n).continuous).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => g.norm_coe_le_norm _)
      (ae_of_all _ fun x => (g.continuous.tendsto _).comp (hp x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : 0 ≤ m := integral_nonneg (fun x => norm_nonneg _)
  let δ := (ε / 2) / (1 + m)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C, _, hmod⟩ := modulus g hd
  have hs : δ * (1 + m) < ε := by
    dsimp [δ]
    rw [div_mul_cancel₀ _ (by linarith : 1 + m ≠ 0)]
    linarith
  have hlim : Tendsto (fun n => δ * (1 + m) + C * (m - ∫ x, p n x ∂μ) +
      |(∫ x, g (p n x) ∂μ) - v|) atTop (𝓝 (δ * (1 + m))) := by
    simpa only [sub_self, mul_zero, add_zero, abs_zero] using
      ((tendsto_const_nhds (x := δ * (1 + m))).add ((tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := m)).sub hpint))).add
        (hgint.sub (tendsto_const_nhds (x := v))).abs
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hs).exists
  have wp : Tendsto (fun a => ∫ x, p n x ∂μs a) atTop (𝓝 (∫ x, p n x ∂μ)) := hweak (approx d n)
  have wg : Tendsto (fun a => ∫ x, g (p n x) ∂μs a) atTop (𝓝 (∫ x, g (p n x) ∂μ)) :=
    hweak (g.compContinuous (approx d n).toContinuousMap)
  have ha : Tendsto (fun a => δ * (1 + ∫ x, ‖x‖ ∂μs a) +
      C * ((∫ x, ‖x‖ ∂μs a) - ∫ x, p n x ∂μs a) + |(∫ x, g (p n x) ∂μs a) - v|)
      atTop (𝓝 (δ * (1 + m) + C * (m - ∫ x, p n x ∂μ) + |(∫ x, g (p n x) ∂μ) - v|)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add hmom)).add
       (tendsto_const_nhds.mul (hmom.sub wp))).add (wg.sub tendsto_const_nhds).abs
  filter_upwards [ha.eventually_lt_const hn] with a he
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((abs_sub_le _ (∫ x, g (p n x) ∂μs a) v).trans
    (add_le_add_left (estimate_integral (μs a) (hi a) g (p n) (hb n) δ C hmod) _)) he
