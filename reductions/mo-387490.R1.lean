import OMAStatements.S_mo_387490

/-!
# Reduction to compactly supported finite affine log-density envelopes

The optimized tilt is an infimum over all real tilt parameters. At each
point in the interior of the positive support, lower mass bounds on the
two sides localize the infimum for all sufficiently late approximants to
one compact parameter interval. Compactness exchanges the infimum and
increasing limit, so monotone convergence applies to the exact objective.
-/

section

open MeasureTheory Set

section

namespace LogConcaveTail

open MeasureTheory Set Filter

theorem log_density_concave (f : ℝ → ℝ)
    (hlog : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t)*x + t*y)) :
    ConcaveOn ℝ ({x : ℝ | 0 < f x} : Set ℝ) (fun x => Real.log (f x)) := by
  have hcomb (u v a b : ℝ) (hu : u ∈ ({x : ℝ | 0 < f x} : Set ℝ)) (hv : v ∈ ({x : ℝ | 0 < f x} : Set ℝ))
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      0 < f (a*u+b*v) ∧ a*Real.log (f u)+b*Real.log (f v) ≤ Real.log (f (a*u+b*v)) := by
    have ha' : a=1-b := by linarith
    have hum : 0 < f u := hu
    have hvm : 0 < f v := hv
    have hl := hlog u v b hb (show b≤1 by linarith)
    rw [←ha'] at hl
    have hp := mul_pos (Real.rpow_pos_of_pos hum a) (Real.rpow_pos_of_pos hvm b)
    have hpos := lt_of_lt_of_le hp hl
    refine ⟨hpos, ?_⟩
    have h := Real.log_le_log hp hl
    simpa only [Real.log_mul (Real.rpow_pos_of_pos hum a).ne'
      (Real.rpow_pos_of_pos hvm b).ne', Real.log_rpow hum, Real.log_rpow hvm] using h
  constructor
  · intro u hu v hv a b ha hb hab
    exact (hcomb u v a b hu hv ha hb hab).1
  · intro u hu v hv a b ha hb hab
    exact (hcomb u v a b hu hv ha hb hab).2

theorem ae_interior_or_zero {f : ℝ → ℝ} (hlog : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 →
    f x ^ (1-t) * f y ^ t ≤ f ((1-t)*x+t*y)) (hf : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ interior ({x : ℝ | 0 < f x} : Set ℝ) ∨ f x = 0 := by
  let D := ({x : ℝ | 0 < f x} : Set ℝ)
  let L := {x ∈ D | ∀ y ∈ D, x ≤ y}
  let R := {x ∈ D | ∀ y ∈ D, y ≤ x}
  have hL : L.Subsingleton := fun x hx y hy => le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hR : R.Subsingleton := fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hn : volume (L ∪ R) = 0 := (hL.countable.union hR.countable).measure_zero volume
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ L ∪ R := by
    rw [ae_iff]
    simp only [not_not]
    change volume (L ∪ R) = 0
    exact hn
  filter_upwards [hae] with x hx
  by_cases hp : x ∈ D
  · left
    have hl : ∃ l ∈ D, l < x := by
      by_contra! h
      exact hx (Or.inl ⟨hp, h⟩)
    have hr : ∃ r ∈ D, x < r := by
      by_contra! h
      exact hx (Or.inr ⟨hp, h⟩)
    obtain ⟨l, hl, hlx⟩ := hl
    obtain ⟨r, hr, hxr⟩ := hr
    have hD : Convex ℝ D := (log_density_concave f hlog).1
    have hsub : Ioo l r ⊆ D := Ioo_subset_Icc_self.trans (hD.ordConnected.out hl hr)
    exact interior_maximal hsub isOpen_Ioo ⟨hlx,hxr⟩
  · right
    exact le_antisymm (le_of_not_gt (show ¬0 < f x from hp)) (hf x)

end LogConcaveTail

end

section

namespace Mo387490DensityBridge

open MeasureTheory Set Real OMA.S_mo_387490
open scoped ENNReal

theorem densityTilt_factor (f : ℝ → ℝ) (x c : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * f y)) = ENNReal.ofReal (exp (-(c * x))) * (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - 0)) * f y)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [sub_zero, ← ENNReal.ofReal_mul (exp_nonneg _), ← mul_assoc, ← exp_add]
  congr 3
  ring

theorem continuous_densityTilt (f : ℝ → ℝ) (c : ℝ) : Continuous fun x => (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * f y)) := by
  have heq : (fun x => (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * f y))) =
      fun x => ENNReal.ofReal (exp (-(c * x))) * (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - 0)) * f y)) :=
    funext fun x => densityTilt_factor f x c
  rw [heq]
  by_cases ht : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - 0)) * f y)) = ⊤
  · simp only [ht, ENNReal.mul_top ((ENNReal.ofReal_ne_zero_iff).mpr (exp_pos _))]
    exact continuous_const
  · exact (ENNReal.continuous_mul_const ht).comp
      (ENNReal.continuous_ofReal.comp (continuous_exp.comp (by fun_prop)))

/-- The infimum of the continuous functions of the shift is Borel measurable. -/
theorem measurable_decay (f : ℝ → ℝ) : Measurable (phi f) := by
  apply measurable_of_Iio
  intro a
  have hset : (phi f) ⁻¹' Iio a = ⋃ c : ℝ, (fun x => (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * f y))) ⁻¹' Iio a := by
    ext x
    simp only [preimage, mem_ofPred_eq, mem_Iio, phi, iInf_lt_iff, mem_iUnion]
  rw [hset]
  exact (isOpen_iUnion fun c => isOpen_Iio.preimage (continuous_densityTilt f c)).measurableSet

end Mo387490DensityBridge

end

section

open Set

namespace Mo387490CompactMin

/-- A rising sequence of continuous functions has its supremum of minima equal to the
minimum of its pointwise supremum on a nonempty compact space. -/
theorem compact_minima {X L : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [CompleteLinearOrder L] [TopologicalSpace L] [OrderClosedTopology L]
    (h : ℕ → X → L) (hm : Monotone h) (hc : ∀ n, Continuous (h n)) :
    (⨆ n, ⨅ x, h n x) = ⨅ x, ⨆ n, h n x := by
  let a : L := ⨆ n, ⨅ x, h n x
  let C (n : ℕ) : Set X := {x | h n x ≤ a}
  have hstep (n : ℕ) : C (n + 1) ⊆ C n := fun x hx =>
    (hm (Nat.le_succ n) x).trans hx
  have hclosed (n : ℕ) : IsClosed (C n) := isClosed_le (hc n) continuous_const
  have hnon (n : ℕ) : (C n).Nonempty := by
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hc n).continuousOn
    have hxle : h n x ≤ ⨅ y, h n y := le_iInf fun y => hx (mem_univ y)
    exact ⟨x, hxle.trans (le_iSup (fun n => ⨅ y, h n y) n)⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hstep hnon (hclosed 0).isCompact hclosed
  apply le_antisymm
  · exact iSup_le fun n => le_iInf fun y =>
      (iInf_le (h n) y).trans (le_iSup (fun n => h n y) n)
  · exact (iInf_le (fun y => ⨆ n, h n y) x).trans <|
      iSup_le fun n => mem_iInter.mp hx n

/-- An infimum can be restricted to a set containing a point whose value bounds the
function below outside the set. -/
theorem inf_restrict {X L : Type*} [CompleteLattice L] (K : Set X) (h : X → L)
    {x₀ : X} (hx₀ : x₀ ∈ K) (hout : ∀ x ∉ K, h x₀ ≤ h x) :
    (⨅ x, h x) = ⨅ x : K, h x := by
  refine le_antisymm (le_iInf fun x => iInf_le h x.val) (le_iInf fun x => ?_)
  by_cases hx : x ∈ K
  · exact iInf_le (fun y : K => h y) ⟨x, hx⟩
  · exact (iInf_le (fun y : K => h y) ⟨x₀, hx₀⟩).trans (hout x hx)

/-- A common eventual cutoff for the minimizers is sufficient to pass their infima
through an increasing limit. -/
theorem minima_of_eventual_compact_cutoff {X L : Type*} [TopologicalSpace X]
    [CompleteLinearOrder L] [TopologicalSpace L] [OrderClosedTopology L]
    (h : ℕ → X → L) (hm : Monotone h) {K : Set X} (hK : IsCompact K)
    {x₀ : X} (hx₀ : x₀ ∈ K) (N : ℕ) (hc : ∀ n, N ≤ n → ContinuousOn (h n) K)
    (hout : ∀ n, N ≤ n → ∀ x ∉ K, h n x₀ ≤ h n x) :
    (⨆ n, ⨅ x, h n x) = ⨅ x, ⨆ n, h n x := by
  let hcompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let hnonempty : Nonempty K := ⟨⟨x₀, hx₀⟩⟩
  have cofinal {g : ℕ → L} (hg : Monotone g) : (⨆ n, g n) = ⨆ n, g (N + n) := by
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => le_iSup g (N + n))
    exact (hg (Nat.le_add_left n N)).trans (le_iSup (fun n => g (N + n)) n)
  have hinf : Monotone (fun n => ⨅ x, h n x) := fun _ _ hij =>
    iInf_mono fun x => hm hij x
  have hrestrict (n : ℕ) : (⨅ x, h (N + n) x) = ⨅ x : K, h (N + n) x :=
    inf_restrict K _ hx₀ (hout _ (Nat.le_add_right N n))
  have hcomp := @compact_minima K L _ hcompact hnonempty _ _ _ (fun n (x : K) => h (N + n) x)
    (fun _ _ hij x => hm (Nat.add_le_add_left hij N) x)
    (fun n => continuousOn_iff_continuous_domRestrict.mp (hc _ (Nat.le_add_right N n)))
  have houtSup (x : X) (hx : x ∉ K) :
      (⨆ n, h (N + n) x₀) ≤ ⨆ n, h (N + n) x :=
    iSup_mono fun n => hout _ (Nat.le_add_right N n) x hx
  calc
    (⨆ n, ⨅ x, h n x) = ⨆ n, ⨅ x, h (N + n) x := cofinal hinf
    _ = ⨆ n, ⨅ x : K, h (N + n) x := congrArg iSup (funext hrestrict)
    _ = ⨅ x : K, ⨆ n, h (N + n) x := hcomp
    _ = ⨅ x, ⨆ n, h (N + n) x :=
      (inf_restrict K (fun x => ⨆ n, h (N + n) x) hx₀ houtSup).symm
    _ = ⨅ x, ⨆ n, h n x := congrArg iInf (funext fun x =>
      (cofinal (fun _ _ hij => hm hij x)).symm)


end Mo387490CompactMin

end

section

namespace Mo387490TiltLimit

open MeasureTheory Set OMA.S_mo_387490
open scoped ENNReal

theorem densityTilt_mono_ae {f g : ℝ → ℝ} (hfg : f ≤ᵐ[volume] g) (x c : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * f y)) ≤ (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * g y)) := by
  apply lintegral_mono_ae
  filter_upwards [hfg] with y hy
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hy (Real.exp_nonneg _))

/-- The tilt at a fixed parameter commutes with an increasing limit, including when the
limiting moment is infinite. -/
theorem iSup_densityTilt {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hgm : ∀ n, AEMeasurable (g n) volume)
    (hgmono : ∀ᵐ y : ℝ ∂volume, Monotone fun n => g n y)
    (hgsup : ∀ᵐ y : ℝ ∂volume, (⨆ n, ENNReal.ofReal (g n y)) = ENNReal.ofReal (f y))
    (x c : ℝ) : (⨆ n, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * (g n) y))) = (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * f y)) := by
  let F (n : ℕ) (y : ℝ) := ENNReal.ofReal (Real.exp (c * (y - x)) * g n y)
  have hFmeas (n : ℕ) : AEMeasurable (F n) volume :=
    (by fun_prop : Measurable fun y : ℝ => Real.exp (c * (y - x))).aemeasurable.mul
      (hgm n) |>.ennreal_ofReal
  have hFmono : ∀ᵐ y : ℝ ∂volume, Monotone fun n => F n y := by
    filter_upwards [hgmono] with y hy
    exact fun i j hij => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hy hij) (Real.exp_nonneg _))
  change (⨆ n, ∫⁻ y, F n y) = (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * f y))
  rw [← lintegral_iSup' hFmeas hFmono]
  apply lintegral_congr_ae
  filter_upwards [hgsup] with y hy
  simp only [F, ENNReal.ofReal_mul (Real.exp_nonneg (c * (y - x))), ← ENNReal.mul_iSup, hy]

/-- Tilt continuity on a bounded parameter interval follows by dominated convergence when
the density has essentially bounded support. -/
theorem continuousOn_densityTilt_of_bounded_support {g : ℝ → ℝ} (hg : Integrable g)
    (hgn : 0 ≤ᵐ[volume] g) {B : ℝ} (hsupp : ∀ᵐ y : ℝ ∂volume, B < |y| → g y = 0)
    (x K : ℝ) (hK : 0 ≤ K) : ContinuousOn ((fun t : ℝ => ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (t * (y - x)) * g y))) (Icc (-K) K) := by
  let F (c y : ℝ) := Real.exp (c * (y - x)) * g y
  let A := Real.exp (K * (B + |x|))
  have hFmeas (c : ℝ) : AEStronglyMeasurable (F c) volume :=
    ((by fun_prop : Measurable fun y : ℝ => Real.exp (c * (y - x))).aemeasurable.mul
      hg.aemeasurable).aestronglyMeasurable
  have hFnonneg (c : ℝ) : 0 ≤ᵐ[volume] F c := by
    filter_upwards [hgn] with y hy
    exact mul_nonneg (Real.exp_nonneg _) hy
  have hFbound (c : ℝ) (hc : c ∈ Icc (-K) K) :
      ∀ᵐ y : ℝ ∂volume, ‖F c y‖ ≤ A * g y := by
    filter_upwards [hsupp, hgn] with y hysupp hy
    obtain hyB | hyB := le_or_gt |y| B
    · have hcK : |c| ≤ K := abs_le.mpr hc
      have hyx : |y - x| ≤ B + |x| := (abs_sub _ _).trans (add_le_add hyB le_rfl)
      have hprod : c * (y - x) ≤ K * (B + |x|) := calc
        _ ≤ |c * (y - x)| := le_abs_self _
        _ = |c| * |y - x| := abs_mul _ _
        _ ≤ _ := mul_le_mul hcK hyx (abs_nonneg _) hK
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hy)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hprod) hy
    · simp [F, hysupp hyB]
  have hB : Integrable (fun y => A * g y) := hg.const_mul A
  have hcont : ContinuousOn (fun c => ∫ y, F c y) (Icc (-K) K) :=
    continuousOn_of_dominated (fun c _ => hFmeas c) hFbound hB
      (Filter.Eventually.of_forall fun y =>
        (by fun_prop : Continuous fun c => F c y).continuousOn)
  refine (ENNReal.continuous_ofReal.comp_continuousOn hcont).congr fun c hc => ?_
  exact (ofReal_integral_eq_lintegral_ofReal (hB.mono' (hFmeas c) (hFbound c hc))
    (hFnonneg c)).symm

/-- Common compact localization reduces the increasing-limit statement for optimized tilts
to pointwise monotone convergence and continuity of the approximating tilts. -/
theorem iSup_decay_of_cutoff {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hgm : ∀ n, AEMeasurable (g n) volume)
    (hgmono : ∀ᵐ y : ℝ ∂volume, Monotone fun n => g n y)
    (hgsup : ∀ᵐ y : ℝ ∂volume, (⨆ n, ENNReal.ofReal (g n y)) = ENNReal.ofReal (f y))
    (x : ℝ) (K : Set ℝ) (hK : IsCompact K) (hzero : 0 ∈ K) (N : ℕ)
    (hcont : ∀ n, N ≤ n → ContinuousOn ((fun t : ℝ => ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (t * (y - x)) * (g n) y))) K)
    (hcut : ∀ n, N ≤ n → ∀ c ∉ K, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (0 * (y - x)) * (g n) y)) ≤ (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * (g n) y))) :
    (⨆ n, phi (g n) x) = phi f x := by
  have hmono : Monotone fun n => (fun t : ℝ => ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (t * (y - x)) * (g n) y)) := by
    intro i j hij c
    exact densityTilt_mono_ae (hgmono.mono fun _ hy => hy hij) x c
  unfold phi
  rw [Mo387490CompactMin.minima_of_eventual_compact_cutoff _ hmono hK hzero N hcont hcut]
  simp_rw [iSup_densityTilt hgm hgmono hgsup x]


end Mo387490TiltLimit

end

section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mo387490TiltCoercivity


private theorem finite_mass_lower {m : ℝ≥0∞} (hm : 0 < m) :
    ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ m := by
  by_cases h : m = ∞
  · exact ⟨1, zero_lt_one, by rw [h]; exact le_top⟩
  · exact ⟨m.toReal, ENNReal.toReal_pos hm.ne' h, (ENNReal.ofReal_toReal h).le⟩

private theorem tilt_tail_lower {g h : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hgh : g ≤ᵐ[volume] h) {x c t : ℝ} (ht : ∀ y ∈ s, t ≤ c*(y-x)) :
    ENNReal.ofReal (Real.exp t) * (∫⁻ y in s, ENNReal.ofReal (g y)) ≤ (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * h y)) := by
  calc
    _ = ∫⁻ y in s, ENNReal.ofReal (Real.exp t)*ENNReal.ofReal (g y) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ y in s, ENNReal.ofReal (Real.exp (c*(y-x))*h y) := by
      apply setLIntegral_mono_ae' hs
      filter_upwards [hgh] with y hy hys
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (ht y hys)))
        (ENNReal.ofReal_le_ofReal hy)
    _ ≤ (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * h y)) := lintegral_mono' Measure.restrict_le_self le_rfl

private theorem exp_mul_mass_gt_one {d e c : ℝ} (hd : 0 < d) (he : 0 < e)
    (hc : 1/(d*e) < c) : 1 < ENNReal.ofReal (Real.exp (c*d))*ENNReal.ofReal e := by
  have hprod : 1 < c*(d*e) := (div_lt_iff₀ (mul_pos hd he)).mp hc
  have hlin : c*d ≤ Real.exp (c*d) := by linarith [Real.add_one_le_exp (c*d)]
  have hp : 1 < Real.exp (c*d)*e := by
    calc
      1 < (c*d)*e := by simpa only [mul_assoc] using hprod
      _ ≤ Real.exp (c*d)*e := mul_le_mul_of_nonneg_right hlin he.le
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hp

/-- Positive mass on both sides gives a common bounded interval for candidate tilts. -/
theorem exists_tilt_cutoff {g : ℝ → ℝ} {l x r : ℝ} (hl : l < x) (hr : x < r)
    (hleft : 0 < ∫⁻ y in Iic l, ENNReal.ofReal (g y))
    (hright : 0 < ∫⁻ y in Ici r, ENNReal.ofReal (g y)) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ → ℝ, g ≤ᵐ[volume] h →
      ∀ c ∉ Icc (-K) K, 1 < (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * h y)) := by
  obtain ⟨el, hel, hml⟩ := finite_mass_lower hleft
  obtain ⟨er, her, hmr⟩ := finite_mass_lower hright
  let L := 1/((x-l)*el)
  let R := 1/((r-x)*er)
  have hL : 0 < L := by
    dsimp [L]
    exact one_div_pos.mpr (mul_pos (sub_pos.mpr hl) hel)
  let K := max L R
  have hK : 0 < K := hL.trans_le (le_max_left _ _)
  refine ⟨K, hK, fun h hgh c hc => ?_⟩
  by_cases hc' : c < -K
  · have hneg : K < -c := by linarith
    have hcz : 0 ≤ -c := (hK.trans hneg).le
    have ht (y : ℝ) (hy : y ∈ Iic l) : (-c)*(x-l) ≤ c*(y-x) := by
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left (show y ≤ l from hy) x) hcz
      calc
        (-c)*(x-l) ≤ (-c)*(x-y) := hm
        _ = c*(y-x) := by ring
    calc
      1 < ENNReal.ofReal (Real.exp ((-c)*(x-l)))*ENNReal.ofReal el :=
        exp_mul_mass_gt_one (sub_pos.mpr hl) hel ((le_max_left L R).trans_lt hneg)
      _ ≤ ENNReal.ofReal (Real.exp ((-c)*(x-l)))*(∫⁻ y in Iic l, ENNReal.ofReal (g y)) :=
        mul_le_mul' le_rfl hml
      _ ≤ (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * h y)) := tilt_tail_lower measurableSet_Iic hgh ht
  · have hpos : K < c := lt_of_not_ge fun hcK => hc ⟨le_of_not_gt hc', hcK⟩
    have hcz : 0 ≤ c := (hK.trans hpos).le
    have ht (y : ℝ) (hy : y ∈ Ici r) : c*(r-x) ≤ c*(y-x) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (show r ≤ y from hy) x) hcz
    calc
      1 < ENNReal.ofReal (Real.exp (c*(r-x)))*ENNReal.ofReal er :=
        exp_mul_mass_gt_one (sub_pos.mpr hr) her ((le_max_right L R).trans_lt hpos)
      _ ≤ ENNReal.ofReal (Real.exp (c*(r-x)))*(∫⁻ y in Ici r, ENNReal.ofReal (g y)) :=
        mul_le_mul' le_rfl hmr
      _ ≤ (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * h y)) := tilt_tail_lower measurableSet_Ici hgh ht


/-- One term of a rising approximation has positive mass a fixed distance to each side
of every interior point of the positive set of the limit. -/
theorem exists_positive_approximation_tails_ae {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {x : ℝ}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n)) (hmono : Monotone g)
    (hsup : ∀ᵐ y ∂volume, (⨆ n, ENNReal.ofReal (g n y)) = ENNReal.ofReal (f y))
    (hx : x ∈ interior {y | 0 < f y}) :
    ∃ n : ℕ, ∃ l r : ℝ, l < x ∧ x < r ∧
      (0 < ∫⁻ y in Iic l, ENNReal.ofReal (g n y)) ∧
      (0 < ∫⁻ y in Ici r, ENNReal.ofReal (g n y)) := by
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let l := x-d/2
  let r := x+d/2
  have hl : l < x := by dsimp [l]; linarith
  have hr : x < r := by dsimp [r]; linarith
  have hmassL : 0 < ∫⁻ y in Iic l, ENNReal.ofReal (f y) := by
    rw [setLIntegral_pos_iff hf.ennreal_ofReal]
    have hvol : 0 < volume (Ioo (x-d) l) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      dsimp [l]
      linarith
    refine hvol.trans_le (measure_mono fun y hy => ⟨?_, hy.2.le⟩)
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by dsimp [l] at hy; linarith [hy.2]⟩
  have hmassR : 0 < ∫⁻ y in Ici r, ENNReal.ofReal (f y) := by
    rw [setLIntegral_pos_iff hf.ennreal_ofReal]
    have hvol : 0 < volume (Ioo r (x+d)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      dsimp [r]
      linarith
    refine hvol.trans_le (measure_mono fun y hy => ⟨?_, hy.1.le⟩)
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [r] at hy; linarith [hy.1], by linarith [hy.2]⟩
  have hmono' : Monotone (fun n y => ENNReal.ofReal (g n y)) :=
    fun _ _ hij y => ENNReal.ofReal_le_ofReal (hmono hij y)
  have happ (s : Set ℝ) (hmass : 0 < ∫⁻ y in s, ENNReal.ofReal (f y)) :
      ∃ n, 0 < ∫⁻ y in s, ENNReal.ofReal (g n y) := by
    have heq : (∫⁻ y in s, ENNReal.ofReal (f y)) =
        ⨆ n, ∫⁻ y in s, ENNReal.ofReal (g n y) := by
      calc
        _ = ∫⁻ y in s, ⨆ n, ENNReal.ofReal (g n y) :=
          lintegral_congr_ae (ae_restrict_of_ae (hsup.mono fun _ hy => hy.symm))
        _ = _ := lintegral_iSup (fun n => (hg n).ennreal_ofReal) hmono'
    by_contra! hzero
    rw [heq] at hmass
    exact (not_lt_of_ge (iSup_le hzero)) hmass
  obtain ⟨nL, hL⟩ := happ (Iic l) hmassL
  obtain ⟨nR, hR⟩ := happ (Ici r) hmassR
  let n := max nL nR
  exact ⟨n, l, r, hl, hr,
    hL.trans_le (lintegral_mono (hmono' (le_max_left nL nR))),
    hR.trans_le (lintegral_mono (hmono' (le_max_right nL nR)))⟩

/-- The entire tail of an increasing approximation and its limit share a tilt cutoff. -/
theorem exists_eventual_cutoff_of_iSup {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {x : ℝ}
    (hf : Measurable f) (hf0 : 0 ≤ᵐ[volume] f) (hg : ∀ n, Measurable (g n))
    (hmono : Monotone g)
    (hsup : ∀ᵐ y ∂volume, (⨆ n, ENNReal.ofReal (g n y)) = ENNReal.ofReal (f y))
    (hx : x ∈ interior {y | 0 < f y}) :
    ∃ N : ℕ, ∃ K : ℝ, 0 < K ∧
      (∀ n, N ≤ n → ∀ c ∉ Icc (-K) K, 1 < (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * (g n) y))) ∧
      ∀ c ∉ Icc (-K) K, 1 < (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - x)) * f y)) := by
  obtain ⟨N, l, r, hl, hr, hL, hR⟩ :=
    exists_positive_approximation_tails_ae hf hg hmono hsup hx
  obtain ⟨K, hK, hcut⟩ := exists_tilt_cutoff hl hr hL hR
  refine ⟨N, K, hK, fun n hn => hcut (g n) (Eventually.of_forall (hmono hn)), ?_⟩
  apply hcut f
  exact (hf0.and hsup).mono fun y hy => (ENNReal.ofReal_le_ofReal_iff hy.1).mp
    ((le_iSup (fun n => ENNReal.ofReal (g n y)) N).trans_eq hy.2)


end Mo387490TiltCoercivity

end

section

namespace Mo387490Approximation

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_387490

theorem phi_mono {f g : ℝ → ℝ} (hfg : ∀ y, f y ≤ g y) (x : ℝ) :
    phi f x ≤ phi g x := by
  unfold phi
  exact iInf_mono (fun c => lintegral_mono (fun y => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hfg y) (Real.exp_pos _).le)))

theorem iSup_mul_same_index {p q : ℕ → ℝ≥0∞} (hp : Monotone p) (hq : Monotone q) :
    (⨆ n, p n * q n) = (⨆ n, p n) * (⨆ n, q n) := by
  apply le_antisymm
  · exact iSup_le (fun n => mul_le_mul' (le_iSup p n) (le_iSup q n))
  · rw [ENNReal.iSup_mul]
    refine iSup_le (fun i => ?_)
    rw [ENNReal.mul_iSup]
    refine iSup_le (fun j => ?_)
    exact (mul_le_mul' (hp (le_max_left i j)) (hq (le_max_right i j))).trans
      (le_iSup (fun n => p n*q n) (max i j))

theorem bConst_eq_iSup_of_approximation (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ)
    (hf : IsLogConcaveDensity f) (hmeas : ∀ n, Measurable (g n))
    (hmon : ∀ x, Monotone (fun n => g n x))
    (hdensity : ∀ᵐ x ∂(volume : Measure ℝ), (⨆ n, ENNReal.ofReal (g n x)) = ENNReal.ofReal (f x))
    (hphi : ∀ x ∈ interior ({x : ℝ | 0 < f x} : Set ℝ), (⨆ n, phi (g n) x) = phi f x) :
    bConst f = ⨆ n, bConst (g n) := by
  let h (n : ℕ) (x : ℝ) := phi (g n) x * ENNReal.ofReal (g n x)
  have hm (n : ℕ) : Measurable (h n) :=
    (Mo387490DensityBridge.measurable_decay (g n)).mul (hmeas n).ennreal_ofReal
  have hmon' (x : ℝ) : Monotone (fun n => phi (g n) x) :=
    fun i j hij => phi_mono (fun y => hmon y hij) x
  have hmon'' (x : ℝ) : Monotone (fun n => ENNReal.ofReal (g n x)) :=
    fun _ _ hij => ENNReal.ofReal_le_ofReal (hmon x hij)
  have hmh : Monotone h :=
    fun _ _ hij x => mul_le_mul' (hmon' x hij) (hmon'' x hij)
  have heq : ∀ᵐ x ∂(volume : Measure ℝ), (⨆ n, h n x) = phi f x * ENNReal.ofReal (f x) := by
    filter_upwards [hdensity, LogConcaveTail.ae_interior_or_zero hf.2.2.1 hf.2.1] with x hx hd
    simp only [h, iSup_mul_same_index (hmon' x) (hmon'' x), hx]
    rcases hd with hd|hd
    · rw [hphi x hd]
    · simp only [hd, ENNReal.ofReal_zero, mul_zero]
  unfold bConst
  rw [← lintegral_congr_ae heq, lintegral_iSup hm hmh]

end Mo387490Approximation

end

section

namespace OMA.R_mo_387490_R1

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_387490

/-- The comparison for compactly supported densities whose logarithm is the
minimum of finitely many affine functions on the support interval. -/
def H1 : Prop :=
  ∀ (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m b : ι → ℝ), l < u →
    let g : ℝ → ℝ := fun x => if x ∈ Icc l u then Real.exp (⨅ i, m i*x+b i) else 0
    bConst g ≤ (∫⁻ x, ENNReal.ofReal (g x))^2 * bConst laplace

/-- Monotone approximation of a log-concave density by compactly supported
finite affine envelopes on the logarithmic scale. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, IsLogConcaveDensity f →
    ∃ g : ℕ → ℝ → ℝ,
      (∀ x, Monotone (fun n => g n x)) ∧ (∀ n x, g n x ≤ f x) ∧
      (∀ᵐ x ∂(volume : Measure ℝ),
        (⨆ n, ENNReal.ofReal (g n x)) = ENNReal.ofReal (f x)) ∧
      ∀ n, ∃ (l u : ℝ) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (m b : ι → ℝ),
        l < u ∧ ∀ x, g n x = if x ∈ Icc l u then Real.exp (⨅ i, m i*x+b i) else 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_387490.main := by
  classical
  intro h1 h2 f hf
  obtain ⟨g, hgmono, hbelow, hlim, hdesc⟩ := h2 f hf
  have hg_meas (n : ℕ) : Measurable (g n) := by
    obtain ⟨l,u,ι,hfin,hne,m,b,_,h⟩ := hdesc n
    let : Fintype ι := hfin
    let : Nonempty ι := hne
    have hm : Measurable (fun x : ℝ => ⨅ i : ι, m i*x+b i) :=
      Measurable.iInf (fun _ => by fun_prop)
    rw [show g n = _ from funext h]
    exact hm.exp.ite measurableSet_Icc measurable_const
  have hg_nonneg (n : ℕ) (x : ℝ) : 0 ≤ g n x := by
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := hdesc n
    rw [h x]
    split_ifs
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hg_support (n : ℕ) : ∃ B : ℝ, ∀ x, B < |x| → g n x = 0 := by
    obtain ⟨l,u,_,_,_,_,_,_,h⟩ := hdesc n
    refine ⟨max |l| |u|, fun x hx => ?_⟩
    rw [h x, if_neg]
    intro hi
    exact (not_le_of_gt hx) (abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hi.1),
       hi.2.trans ((le_abs_self u).trans (le_max_right _ _))⟩)
  have hg_mass (n : ℕ) : (∫⁻ x, ENNReal.ofReal (g n x)) ≤ 1 :=
    (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hbelow n x))).trans_eq hf.2.2.2
  have hg_int (n : ℕ) : Integrable (g n) :=
    (lintegral_ofReal_ne_top_iff_integrable (hg_meas n).aestronglyMeasurable
      (Filter.Eventually.of_forall (hg_nonneg n))).mp ((hg_mass n).trans_lt ENNReal.one_lt_top).ne
  have htilt (x : ℝ) (hx : x ∈ interior ({x : ℝ | 0 < f x} : Set ℝ)) :
      (⨆ n, phi (g n) x) = phi f x := by
    obtain ⟨N,K,hK,hcut,_⟩ := Mo387490TiltCoercivity.exists_eventual_cutoff_of_iSup hf.1
      (Filter.Eventually.of_forall hf.2.1) hg_meas (fun _ _ h y => hgmono y h) hlim hx
    refine Mo387490TiltLimit.iSup_decay_of_cutoff (fun n => (hg_meas n).aemeasurable)
      (Filter.Eventually.of_forall hgmono) hlim x (Icc (-K) K) isCompact_Icc
      ⟨by linarith, hK.le⟩ N ?_ ?_
    · intro n _
      obtain ⟨B,hB⟩ := hg_support n
      exact Mo387490TiltLimit.continuousOn_densityTilt_of_bounded_support (hg_int n)
        (Filter.Eventually.of_forall (hg_nonneg n)) (Filter.Eventually.of_forall hB) x K hK.le
    · intro n hn c hc
      have h := hcut n hn c hc
      have hzero : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (0 * (y - x)) * (g n) y)) ≤ 1 := by
        simpa using hg_mass n
      exact hzero.trans h.le
  rw [Mo387490Approximation.bConst_eq_iSup_of_approximation f g hf hg_meas hgmono hlim htilt]
  refine iSup_le (fun n => ?_)
  obtain ⟨l,u,ι,hfin,hne,m,b,hu,h⟩ := hdesc n
  let : Fintype ι := hfin
  let : Nonempty ι := hne
  have hgn : bConst (g n) ≤ (∫⁻ x, ENNReal.ofReal (g n x))^2 * bConst laplace := by
    rw [show g n = _ from funext h]
    exact h1 l u ι m b hu
  calc
    _ ≤ (∫⁻ x, ENNReal.ofReal (g n x))^2 * bConst laplace := hgn
    _ ≤ 1^2 * bConst laplace := mul_le_mul' (pow_le_pow_left' (hg_mass n) 2) le_rfl
    _ = _ := by simp

end OMA.R_mo_387490_R1

end

end
