import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2

/-!
# Two sparse power bounds for the central order

Write G(z) = L(z)/(z - 1) ^ r at the arithmetic rank r. The upper test
allows |G| to grow like the inverse square root of the distance to 1.
The lower test allows it to shrink like the square root of that distance.
The samples can approach from different directions, and neither bound
needs to hold eventually. A pole or zero of G has integer order and
therefore violates one of the tests. This also rules out a zero germ.

The logarithmic derivative calculation and the real embedding below
are from the parent reduction by @ijohanne.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R2

open Filter Topology

/-- A sparse upper estimate on the rank-normalized central values. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let r := Module.finrank ℤ E.Point
    ∃ B : ℝ, ∃ᶠ z in 𝓝[≠] (1 : ℂ), ‖(z - 1) * (L z / (z - 1) ^ r) ^ 2‖ ≤ B

/-- A sparse lower estimate, possibly on an entirely different set of points. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let r := Module.finrank ℤ E.Point
    ∃ b : ℝ, 0 < b ∧ ∃ᶠ z in 𝓝[≠] (1 : ℂ), b ≤ ‖(L z / (z - 1) ^ r) ^ 2 / (z - 1)‖

/-- Independent observations with half a power of slack on either side
force a meromorphic germ to have order zero. -/
theorem order_zero_of_sparse_bounds {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a)
    (upper : ∃ B : ℝ, ∃ᶠ z in 𝓝[≠] a, ‖(z - a) * (g z) ^ 2‖ ≤ B)
    (lower : ∃ b : ℝ, 0 < b ∧ ∃ᶠ z in 𝓝[≠] a, b ≤ ‖(g z) ^ 2 / (z - a)‖) :
    meromorphicOrderAt g a = 0 := by
  obtain ⟨B, hB⟩ := upper
  obtain ⟨b, hb, hfreq⟩ := lower
  let t : ℂ → ℂ := (· - a)
  have ht : MeromorphicAt t a := by
    dsimp [t]
    fun_prop
  have hot : meromorphicOrderAt t a = 1 := meromorphicOrderAt_id_sub_const
  have hup : 0 ≤ meromorphicOrderAt (t * g ^ 2) a := by
    by_contra! hn
    have h := tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hn)
    exact hB ((h.eventually_gt_atTop B).mono fun _ hlt => not_le.mpr hlt)
  have hlo : meromorphicOrderAt (g ^ 2 / t) a ≤ 0 := by
    by_contra! hp
    have h := (tendsto_zero_of_meromorphicOrderAt_pos hp).norm
    exact hfreq ((h.eventually_lt_const (by simpa using hb)).mono fun _ hlt => not_le.mpr hlt)
  rw [meromorphicOrderAt_mul ht (hg.pow 2), hot, meromorphicOrderAt_pow hg] at hup
  rw [meromorphicOrderAt_div (hg.pow 2) ht, hot, meromorphicOrderAt_pow hg] at hlo
  cases ho : meromorphicOrderAt g a with
  | top => simp [ho] at hlo
  | coe k =>
    rw [ho] at hup hlo
    simp only [Nat.cast_ofNat] at hup hlo
    have hu : 0 ≤ 1 + 2 * k := by
      apply WithTop.coe_le_coe.mp
      simpa only [WithTop.coe_zero, WithTop.coe_one, WithTop.coe_add, WithTop.coe_mul, WithTop.coe_ofNat] using hup
    have hl : 2 * k - 1 ≤ 0 := by
      apply WithTop.coe_le_coe.mp
      simpa only [WithTop.coe_zero, WithTop.coe_one, WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_mul, WithTop.coe_ofNat] using hlo
    have hk : k = 0 := by omega
    simp [hk]

/-- Recover the order of L after normalizing at an arbitrary proposed rank. -/
theorem recover_order {L : ℂ → ℂ} {a : ℂ} {r : ℕ} (hL : MeromorphicAt L a)
    (hu : ∃ B : ℝ, ∃ᶠ z in 𝓝[≠] a, ‖(z - a) * (L z / (z - a) ^ r) ^ 2‖ ≤ B)
    (hl : ∃ b : ℝ, 0 < b ∧ ∃ᶠ z in 𝓝[≠] a, b ≤ ‖(L z / (z - a) ^ r) ^ 2 / (z - a)‖) :
    meromorphicOrderAt L a = r := by
  let g : ℂ → ℂ := L / ((· - a) ^ r)
  have hg : MeromorphicAt g a := hL.div (by fun_prop)
  have ho := order_zero_of_sparse_bounds hg hu hl
  change meromorphicOrderAt (L / ((· - a) ^ r)) a = 0 at ho
  rw [meromorphicOrderAt_div hL (by fun_prop), meromorphicOrderAt_pow_id_sub_const] at ho
  cases hh : meromorphicOrderAt L a with
  | top => simp [hh] at ho
  | coe k =>
    rw [hh] at ho
    exact_mod_cast (show k = (r : ℤ) by exact sub_eq_zero.mp (by exact_mod_cast ho))

private theorem log_derivative_residue (f : ℂ → ℂ) (hm : MeromorphicAt f 1)
    (hf : meromorphicOrderAt f 1 ≠ ⊤) :
    Tendsto (fun z : ℂ => (z - 1) * logDeriv f z) (𝓝[≠] 1)
      (𝓝 ((meromorphicOrderAt f 1).untop₀ : ℂ)) := by
  let m := (meromorphicOrderAt f 1).untop₀
  obtain ⟨g, hg, hne, hfac⟩ := (meromorphicOrderAt_ne_top_iff hm).mp hf
  have hlog : ContinuousAt (logDeriv g) 1 := hg.deriv.continuousAt.div hg.continuousAt hne
  have hlim : Tendsto (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z)
      (𝓝[≠] 1) (𝓝 (m : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z) 1 :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    simpa only [sub_self, zero_mul, add_zero] using ht
  apply hlim.congr'
  have hfac' : f =ᶠ[𝓝[≠] 1] fun z => (z-1)^m * g z := hfac
  filter_upwards [logDeriv_congr_nhdsNE hfac', self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hne)] with z he hz ha hn
  have hbase : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hd : DifferentiableAt ℂ (fun u : ℂ => u - 1) z := by fun_prop
  rw [he, logDeriv_mul (f := fun u : ℂ => (u - 1)^m) (g := g) z (zpow_ne_zero _ hbase) hn
    (hd.zpow (Or.inl hbase)) ha.differentiableAt,
    logDeriv_fun_zpow hd m]
  have deriv_sub : deriv (fun u : ℂ => u - 1) z = 1 := by simp
  rw [logDeriv_apply (fun u : ℂ => u - 1), deriv_sub]
  field_simp [hbase]

private theorem real_approach :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hx)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H2 := by
  intro upper lower K _ _ _ E _ L hL
  let r := Module.finrank ℤ E.Point
  have ho : meromorphicOrderAt L 1 = r := recover_order (hL.1 1) (upper K E L hL) (lower K E L hL)
  have hf : meromorphicOrderAt L 1 ≠ ⊤ := by simp [ho]
  have ht := (log_derivative_residue L (hL.1 1) hf).comp real_approach
  have hr : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L x).re) (𝓝[>] 1) (𝓝 (r : ℝ)) := by
    simpa [ho, Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp ht)
  have hclose := (Metric.tendsto_nhds.mp hr) (1/2) (by norm_num)
  have hn := real_approach.eventually ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hL.1 1)).mp hf)
  apply Filter.Eventually.frequently
  filter_upwards [hn, hclose] with x hx hdist
  exact ⟨hx, by simpa only [Real.dist_eq] using hdist.le⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R2
