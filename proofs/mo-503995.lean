import OMAStatements.S_mo_503995


/-!
# MO 503995 — disproof of the analytic formulation

The proposition quantifies over every order between 1 and 2. We prove uniqueness
at order 3/2, which suffices to refute it. The regularity index ⊤ means analytic
regularity here, including at the initial boundary.

The proof combines a weighted heat kernel representation on a positive time
interval with a contour argument. Local propagation and the shifted moment
identity are proved below, then used together in HeatCheck.disproof.
The final theorem negates the exact type imported from the project.

The kernel and the proposition come from lefttosolve2/open-math-agents,
statements/mo-503995.lean, Git blob f5ca6b7a94a99a56e09e44c7c1d5d48ee2f6024a.
The original statement credits @deepqntm.
-/

section
open MeasureTheory OMA.S_mo_503995
open scoped ContDiff

namespace HeatCheck

/-- Domain used by the submitted statement. -/
abbrev halfPlane : Set (ℝ × ℝ) :=
  Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)

theorem top_iff_analytic (u : ℝ → ℝ → ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) halfPlane ↔
      AnalyticOn ℝ (fun p : ℝ × ℝ => u p.1 p.2) halfPlane :=
  contDiffOn_omega_iff_analyticOn ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)

theorem time_analytic (u : ℝ → ℝ → ℝ)
    (h : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) halfPlane) (x : ℝ) :
    AnalyticOn ℝ (fun t => u t x) (Set.Ici 0) := by
  exact ((top_iff_analytic u).mp h).comp₂ analyticOn_id
    (analyticOn_const (v := x)) (fun _ ht => ⟨ht, Set.mem_univ _⟩)

theorem continuous_slice (u : ℝ → ℝ → ℝ)
    (h : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) halfPlane)
    (t : ℝ) (ht : 0 < t) : Continuous (u t) :=
  h.continuousOn.comp_continuous (f := fun x : ℝ => (t,x))
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht.le, Set.mem_univ _⟩)

/-- Equation and absolute integrability at every positive time. -/
def Equation (α : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, ∀ x, Integrable (fractionalKernel α (u t) x) ∧
    deriv (fun s => u s x) t + (∫ h, fractionalKernel α (u t) x h) = 0

/-- The full proposition, copied from the project as a definition without its placeholder. -/
def Claim : Prop :=
    ∀ α : ℝ, 1 < α → α < 2 →
      ∃ u : ℝ → ℝ → ℝ,
        ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
        (∀ x, u 0 x = 0) ∧
        (∃ t > 0, ∃ x, u t x ≠ 0) ∧
        ∀ t > 0, ∀ x,
          Integrable (fractionalKernel α (u t) x) ∧
          deriv (fun s => u s x) t + (∫ h, fractionalKernel α (u t) x h) = 0

end HeatCheck
end


section
open MeasureTheory OMA.S_mo_503995

namespace HeatCheck

/-- The even part about a center a, in the original time units. -/
noncomputable def evenPart (u : ℝ → ℝ → ℝ) (a t x : ℝ) : ℝ :=
  (u t (a + x) + u t (a - x)) / 2

theorem evenPart_center (u : ℝ → ℝ → ℝ) (a t : ℝ) :
    evenPart u a t 0 = u t a := by
  simp only [evenPart, add_zero, sub_zero]
  ring

theorem evenPart_even (u : ℝ → ℝ → ℝ) (a t x : ℝ) :
    evenPart u a t (-x) = evenPart u a t x := by
  rw [evenPart, evenPart, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (u t (a - x))]

theorem evenPart_zero (u : ℝ → ℝ → ℝ) (a : ℝ) (hzero : ∀ x, u 0 x = 0) :
    ∀ x, evenPart u a 0 x = 0 := by
  intro x
  simp [evenPart, hzero]

theorem evenPart_reg (u : ℝ → ℝ → ℝ) (a : ℝ)
    (hreg : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => evenPart u a p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
  have plus : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.1, a + p.2)) :=
    contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  have minus : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.1, a - p.2)) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have mapplus : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 (a + p.2))
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    hreg.comp plus.contDiffOn (fun _ hp => ⟨hp.1, Set.mem_univ _⟩)
  have mapminus : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 (a - p.2))
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    hreg.comp minus.contDiffOn (fun _ hp => ⟨hp.1, Set.mem_univ _⟩)
  exact (mapplus.add mapminus).div_const 2

/-- Reflection exchanges the two shifted terms of the kernel. -/
theorem evenPart_kernel (α : ℝ) (u : ℝ → ℝ → ℝ) (a t x : ℝ) :
    fractionalKernel α (evenPart u a t) x =
      fun h => (fractionalKernel α (u t) (a + x) h +
        fractionalKernel α (u t) (a - x) h) / 2 := by
  funext h
  simp only [fractionalKernel, evenPart]
  rw [show a + (x + h) = a + x + h by ring,
      show a - (x + h) = a - x - h by ring,
      show a + (x - h) = a + x - h by ring,
      show a - (x - h) = a - x + h by ring]
  ring

theorem evenPart_eq (α : ℝ) (u : ℝ → ℝ → ℝ) (a : ℝ)
    (hreg : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
    (heq : ∀ t > 0, ∀ x, Integrable (fractionalKernel α (u t) x) ∧
      deriv (fun s => u s x) t + (∫ h, fractionalKernel α (u t) x h) = 0) :
    ∀ t > 0, ∀ x, Integrable (fractionalKernel α (evenPart u a t) x) ∧
      deriv (fun s => evenPart u a s x) t +
        (∫ h, fractionalKernel α (evenPart u a t) x h) = 0 := by
  intro t ht x
  have hd (y : ℝ) : DifferentiableAt ℝ (fun s => u s y) t := by
    have hc : ContDiff ℝ ⊤ (fun s : ℝ => (s, y)) :=
      contDiff_id.prodMk contDiff_const
    have hu : ContDiffOn ℝ ⊤ (fun s => u s y) (Set.Ici (0 : ℝ)) :=
      hreg.comp hc.contDiffOn (fun _ hs => ⟨hs, Set.mem_univ _⟩)
    exact (hu.differentiableOn (by simp)).differentiableAt (Ici_mem_nhds ht)
  have hd' : deriv (fun s => evenPart u a s x) t =
      (deriv (fun s => u s (a + x)) t + deriv (fun s => u s (a - x)) t) / 2 :=
    (((hd (a + x)).hasDerivAt.add (hd (a - x)).hasDerivAt).div_const 2).deriv
  obtain ⟨hp, ep⟩ := heq t ht (a + x)
  obtain ⟨hm, em⟩ := heq t ht (a - x)
  rw [evenPart_kernel]
  refine ⟨(hp.add hm).div_const 2, ?_⟩
  rw [hd', integral_div, integral_add hp hm]
  linarith only [ep, em]

end HeatCheck
end


section
open MeasureTheory OMA.S_mo_503995

namespace HeatCheck

/-- For an even spatial profile the absolute integrability of the kernel at
the center controls the entire slice in the natural weighted space. -/
theorem weighted (α : ℝ) (hα : 0 < α) (v : ℝ → ℝ) (hv : Continuous v)
    (heven : ∀ x, v (-x) = v x) (hk : Integrable (fractionalKernel α v 0)) :
    Integrable (fun x : ℝ => v x / (1 + |x|) ^ (1 + α)) := by
  have hw : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1 + α))) := by
    apply integrable_one_add_norm
    simpa using hα
  have hd : Integrable (fun x : ℝ => (v 0 - v x) / (1 + |x|) ^ (1 + α)) := by
    refine (hk.div_const 2).mono (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x => ?_)
    have heq : fractionalKernel α v 0 x / 2 = (v 0 - v x) / |x| ^ (1 + α) := by
      simp only [fractionalKernel, zero_add, zero_sub, heven, div_eq_mul_inv]
      ring
    rw [heq]
    by_cases hx : x = 0
    · simp [hx]
    have hp : 0 < |x| ^ (1 + α) := Real.rpow_pos_of_pos (abs_pos.mpr hx) _
    have hq : 0 < (1 + |x|) ^ (1 + α) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hp, abs_of_pos hq]
    apply div_le_div_of_nonneg_left (abs_nonneg _) hp
    exact Real.rpow_le_rpow (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine ((hw.const_mul (v 0)).sub hd).congr (Filter.Eventually.of_forall fun x => ?_)
  change v 0 * (1 + ‖x‖) ^ (-(1 + α)) - (v 0 - v x) / (1 + |x|) ^ (1 + α) =
    v x / (1 + |x|) ^ (1 + α)
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity)]
  simp only [div_eq_mul_inv]
  ring

end HeatCheck
end


section
open Filter MeasureTheory OMA.S_mo_503995
open scoped Topology

namespace HeatCheck

/-- A one-sided power series with vanishing constant and higher coefficients
agrees with its linear term on a right neighborhood of zero. -/
theorem germ_of_coeff (f : ℝ → ℝ) (p : FormalMultilinearSeries ℝ ℝ ℝ)
    (h : HasFPowerSeriesWithinAt f p (Set.Ici 0) 0) (h0 : f 0 = 0)
    (hp : ∀ n : ℕ, 2 ≤ n → p.coeff n = 0) :
    ∃ m : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, f t = t * m := by
  obtain ⟨r, hr⟩ := h
  refine ⟨p.coeff 1, ?_⟩
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hpos, mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds (0 : ℝ) hr.r_pos)]
    with t ht ht'
  have hmem : 0 + t ∈ insert (0 : ℝ) (Set.Ici 0) := by
    rw [zero_add]
    exact Set.mem_insert_of_mem _ ht.le
  have hvan : ∀ n : ℕ, n ≠ 1 → (p n fun _ => t) = 0 := by
    intro n hn
    by_cases hzero : n = 0
    · subst n
      exact (hr.coeff_zero _).trans h0
    · rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hp n (by omega), smul_zero]
  have hsum := (hr.hasSum hmem ht').unique (hasSum_single 1 hvan)
  simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, pow_one,
    smul_eq_mul] using hsum

/-- Analytic continuation on the positive real axis propagates linearity near zero.
Both the slope and the size of the initial interval may depend on the spatial point. -/
theorem linear_of_germ (u : ℝ → ℝ → ℝ)
    (ha : ∀ x, AnalyticOn ℝ (fun t => u t x) (Set.Ici 0))
    (hg : ∀ x, ∃ m : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, u t x = t * m) :
    ∀ t > 0, ∀ x, u t x = t * u 1 x := by
  intro t ht x
  obtain ⟨m, hm⟩ := hg x
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
  obtain ⟨s, hs, hms⟩ := (hpos.and (eventually_eventually_nhdsWithin.2 hm)).exists
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hs)] at hms
  have hf : AnalyticOnNhd ℝ (fun r => u r x) (Set.Ioi 0) :=
    fun _ hr => (ha x).analyticAt (Ici_mem_nhds hr)
  have hl : AnalyticOnNhd ℝ (fun r => r * m) (Set.Ioi 0) :=
    analyticOnNhd_id.mul analyticOnNhd_const
  have hel := hf.eqOn_of_preconnected_of_eventuallyEq hl isPreconnected_Ioi
    (show s ∈ Set.Ioi 0 from hs) hms
  have hone : u 1 x = m := by
    simpa only [one_mul] using hel (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
  rw [hone]
  exact hel ht

/-- A solution of the stated equation which is linear in positive time must vanish.
The comparison uses the equation at times one and two only. -/
theorem linear_zero (α : ℝ) (u : ℝ → ℝ → ℝ)
    (heq : ∀ t > 0, ∀ x, Integrable (fractionalKernel α (u t) x) ∧
      deriv (fun s => u s x) t + (∫ h, fractionalKernel α (u t) x h) = 0)
    (hlin : ∀ t > 0, ∀ x, u t x = t * u 1 x) :
    ∀ t > 0, ∀ x, u t x = 0 := by
  intro t ht x
  have balance (r : ℝ) (hr : 0 < r) :
      u 1 x + r * (∫ h, fractionalKernel α (u 1) x h) = 0 := by
    have hd : deriv (fun s => u s x) r = u 1 x := by
      apply HasDerivAt.deriv
      apply (hasDerivAt_mul_const (x := r) (u 1 x)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with s hs using hlin s hs x
    have hk : fractionalKernel α (u r) x =
        fun h => r * fractionalKernel α (u 1) x h := by
      funext h
      simp only [fractionalKernel, hlin r hr, div_eq_mul_inv]
      ring
    have h := (heq r hr x).2
    rw [hd, hk, integral_const_mul] at h
    exact h
  have hzero : u 1 x = 0 := by
    linarith only [balance 1 one_pos, balance 2 (by norm_num)]
  rw [hlin t ht x, hzero, mul_zero]

end HeatCheck
end


section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace HeatCheck

/-- A continuous family with integrable positive-time slices has arbitrarily early
nondegenerate time intervals with a uniform spatial L¹ bound. -/
theorem baire_bound (h : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun z : ℝ × ℝ => h z.1 z.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)))
    (hi : ∀ t > 0, Integrable (h t)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r b C : ℝ, 0 < r ∧ r < b ∧ b < ε ∧ 0 ≤ C ∧ ∀ t ∈ Icc r b, (∫ x, ‖h t x‖) ≤ C := by
  let U := Ioo (0 : ℝ) ε
  have ho : IsOpen U := isOpen_Ioo
  let _ : BaireSpace U := ho.baireSpace
  let _ : Nonempty U := ⟨⟨ε/2, half_pos hε, half_lt_self hε⟩⟩
  let S (n : ℕ) := {t : U | (∫ x, ‖h t x‖) ≤ (n : ℝ)}
  -- Fatou's lemma puts the limit of any converging sequence in the same sublevel.
  have closedS (n : ℕ) : IsClosed (S n) := by
    refine IsSeqClosed.isClosed ?_
    intro u t hu hut
    have hcont (x : ℝ) : Continuous (fun s : U => h s x) :=
      hc.comp_continuous (f := fun s : U => ((s : ℝ), x))
        (continuous_subtype_val.prodMk continuous_const) fun s => ⟨s.property.1.le, mem_univ _⟩
    have hfat := lintegral_enorm_le_liminf_of_tendsto
      (μ := volume) (G := fun i => h (u i)) (f := h t)
      (ae_of_all _ fun x => ((hcont x).tendsto t).comp hut)
      (fun i => (hi (u i) (u i).property.1).aemeasurable.enorm)
    change (∫ x, ‖h t x‖) ≤ (n : ℝ)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (n : ℝ)),
      ofReal_integral_norm_eq_lintegral_enorm (hi t t.property.1)]
    refine hfat.trans (liminf_le_of_frequently_le' (.of_forall fun i => ?_))
    change (∫⁻ x, ‖h (u i) x‖ₑ) ≤ ENNReal.ofReal (n : ℝ)
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi (u i) (u i).property.1)]
    exact ENNReal.ofReal_le_ofReal (hu i)
  have cover : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (∫ x, ‖h t x‖)
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  obtain ⟨n, t, ht⟩ := nonempty_interior_of_iUnion_of_closed closedS cover
  -- Map the relatively open neighborhood into the ambient real line.
  have hv := ho.isOpenMap_subtype_val _ (isOpen_interior (s := S n))
  have hmem : (t : ℝ) ∈ Subtype.val '' interior (S n) := ⟨t, ht, rfl⟩
  obtain ⟨b, htb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (hv.mem_nhds hmem))
  have hb : b < ε := by
    obtain ⟨s, _, rfl⟩ := hsub (right_mem_Icc.mpr htb.le)
    exact s.property.2
  refine ⟨t, b, n, t.property.1, htb, hb, Nat.cast_nonneg _, ?_⟩
  intro r hr
  obtain ⟨s, hs, rfl⟩ := hsub hr
  change s ∈ S n
  exact interior_subset hs

/-- The preceding interval bound for the precise weight of the fractional kernel. -/
theorem weighted_baire_bound (α : ℝ) (w : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)))
    (hi : ∀ t > 0, Integrable (fun x : ℝ => w t x / (1 + |x|) ^ (1 + α)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r b C : ℝ, 0 < r ∧ r < b ∧ b < ε ∧ 0 ≤ C ∧
      ∀ t ∈ Icc r b, (∫ x, ‖w t x / (1 + |x|) ^ (1 + α)‖) ≤ C := by
  have hden : Continuous (fun z : ℝ × ℝ => (1 + |z.2|) ^ (1 + α)) :=
    Continuous.rpow_const (f := fun z : ℝ × ℝ => 1 + |z.2|)
      (continuous_const.add continuous_snd.abs) fun z => Or.inl (by positivity)
  exact baire_bound (fun t x => w t x / (1 + |x|) ^ (1 + α))
    (hc.div hden.continuousOn (fun _ _ => by positivity)) hi ε hε

end HeatCheck
end


section
open MeasureTheory OMA.S_mo_503995
open scoped Topology

namespace HeatCheck

/-- All of the hypotheses obtained for the even problem, in original time units. -/
structure EvenData (α : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  regular : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => w p.1 p.2) halfPlane
  analytic : AnalyticOn ℝ (fun p : ℝ × ℝ => w p.1 p.2) halfPlane
  zero : ∀ y, w 0 y = 0
  even : ∀ t y, w t (-y) = w t y
  equation : Equation α w
  slices : ∀ t > 0, Integrable (fun y : ℝ => w t y / (1 + |y|) ^ (1 + α))
  intervals : ∀ ε : ℝ, 0 < ε → ∃ r b C : ℝ, 0 < r ∧ r < b ∧ b < ε ∧ 0 ≤ C ∧
    ∀ t ∈ Set.Icc r b, (∫ y, ‖w t y / (1 + |y|) ^ (1 + α)‖) ≤ C

theorem prepare_even (α : ℝ) (hα : 0 < α) (u : ℝ → ℝ → ℝ)
    (hr : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) halfPlane)
    (hz : ∀ x, u 0 x = 0) (heq : Equation α u) (a : ℝ) :
    EvenData α (evenPart u a) := by
  have hr' := evenPart_reg u a hr
  have he' := evenPart_eq α u a hr heq
  have hi (t : ℝ) (ht : 0 < t) : Integrable
      (fun y : ℝ => evenPart u a t y / (1 + |y|) ^ (1 + α)) :=
    weighted α hα (evenPart u a t) (continuous_slice _ hr' t ht)
      (evenPart_even u a t) (he' t ht 0).1
  exact ⟨hr', (top_iff_analytic _).mp hr', evenPart_zero u a hz, evenPart_even u a,
    he', hi, weighted_baire_bound α _ hr'.continuousOn hi⟩

/-- A necessary obstruction at the center of a spatially even solution. -/
def HigherTerm (α : ℝ) : Prop :=
  ∃ (w : ℝ → ℝ → ℝ) (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ),
    EvenData α w ∧ HasFPowerSeriesWithinAt (fun t => w t 0) p (Set.Ici 0) 0 ∧
      2 ≤ n ∧ p.coeff n ≠ 0

/-- An unconditional consequence of a nonzero solution.  No estimate is
assumed on the behavior of its weighted norm as time tends to zero. -/
theorem nonzero_requires_higher (α : ℝ) (hα : 0 < α) (u : ℝ → ℝ → ℝ)
    (hr : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) halfPlane)
    (hz : ∀ x, u 0 x = 0) (hne : ∃ t > 0, ∃ x, u t x ≠ 0)
    (heq : Equation α u) : HigherTerm α := by
  by_contra h
  have ha := time_analytic u hr
  have hg : ∀ x, ∃ m : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, u t x = t * m := by
    intro x
    obtain ⟨p, hp⟩ := ha x 0 Set.self_mem_Ici
    apply germ_of_coeff (fun t => u t x) p hp (hz x)
    intro n hn
    by_contra hne'
    apply h
    refine ⟨evenPart u x, p, n, prepare_even α hα u hr hz heq x, ?_, hn, hne'⟩
    simp only [evenPart_center]
    exact hp
  obtain ⟨t, ht, x, hx⟩ := hne
  exact hx (linear_zero α u heq (linear_of_germ u ha hg) t ht x)

/-- It suffices to examine order 3/2. This direction uses the universal
quantifier in the project's statement. -/
theorem required_at_three_halves (h : Claim) : HigherTerm (3/2) := by
  obtain ⟨u, hr, hz, hne, heq⟩ := h (3/2) (by norm_num) (by norm_num)
  exact nonzero_requires_higher (3/2) (by norm_num) u hr hz hne heq

/-- Conditional reduction only. The coefficient vanishing theorem is
a hypothesis here. This declaration does not prove the disproof. -/
theorem reduction
    (vanishing : ∀ (w : ℝ → ℝ → ℝ), EvenData (3/2) w →
      ∀ p : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesWithinAt (fun t => w t 0) p (Set.Ici 0) 0 →
      ∀ n : ℕ, 2 ≤ n → p.coeff n = 0) : ¬ Claim := by
  intro h
  obtain ⟨w,p,n,hw,hp,hn,hc⟩ := required_at_three_halves h
  exact hc (vanishing w hw p hp n hn)

end HeatCheck
end


section
open Filter
open scoped Topology

namespace HeatCheck

/-- Division by a holomorphic function with simple zeros, when the numerator
also vanishes at those zeros. At a zero use the ratio of the derivatives. -/
theorem analytic_quotient_simple {U : Set ℂ} (hU : IsOpen U) (B g : ℂ → ℂ)
    (hB : AnalyticOnNhd ℂ B U) (hg : AnalyticOnNhd ℂ g U)
    (hz : ∀ z ∈ U, g z = 0 → B z = 0 ∧ deriv g z ≠ 0) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J U ∧ ∀ z ∈ U, B z = J z * g z := by
  classical
  let J : ℂ → ℂ := fun z => if g z = 0 then deriv B z / deriv g z else B z / g z
  refine ⟨J, ?_, ?_⟩
  · intro z hzu
    have hu := hU.mem_nhds hzu
    by_cases h : g z = 0
    · obtain ⟨hBz, hd⟩ := hz z hzu h
      have h1 := ((Complex.differentiableOn_dslope (c := z) hu).2
        hB.differentiableOn).analyticOnNhd hU z hzu
      have h2 := ((Complex.differentiableOn_dslope (c := z) hu).2
        hg.differentiableOn).analyticOnNhd hU z hzu
      have hne : dslope g z z ≠ 0 := by rwa [dslope_same]
      apply (h1.div h2 hne).congr
      filter_upwards [h2.continuousAt.eventually_ne hne] with w hw
      by_cases hwz : w = z
      · subst w
        simp only [J, h, if_true, dslope_same, Pi.div_apply]
      · have hb : B w = (w - z) * dslope B z w := by
          simpa only [smul_eq_mul, hBz, sub_zero] using (sub_smul_dslope B z w).symm
        have hgw : g w = (w - z) * dslope g z w := by
          simpa only [smul_eq_mul, h, sub_zero] using (sub_smul_dslope g z w).symm
        have hgw' : g w ≠ 0 := hgw.symm ▸ mul_ne_zero (sub_ne_zero.mpr hwz) hw
        simp only [J, hgw', if_false, Pi.div_apply]
        rw [hb, hgw, mul_div_mul_left _ _ (sub_ne_zero.mpr hwz)]
    · apply ((hB z hzu).div (hg z hzu) h).congr
      filter_upwards [(hg z hzu).continuousAt.eventually_ne h] with w hw
      simp only [J, hw, if_false, Pi.div_apply]
  · intro z hzu
    by_cases h : g z = 0
    · rw [h, mul_zero]
      exact (hz z hzu h).1
    · simp only [J, h, if_false, div_mul_cancel₀ _ h]

/-- The zeros of the sine in the open right half-plane are simple and
located precisely at the positive integers. -/
theorem sine_quotient (B : ℂ → ℂ)
    (hB : AnalyticOnNhd ℂ B {z | 0 < z.re})
    (hn : ∀ n : ℕ, 0 < n → B (n : ℂ) = 0) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J {z | 0 < z.re} ∧
      ∀ z : ℂ, 0 < z.re → B z = J z * Complex.sin (Real.pi * z) := by
  let g : ℂ → ℂ := fun z => Complex.sin (Real.pi * z)
  have hopen : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd (z : ℂ) : HasDerivAt g (Complex.cos (Real.pi * z) * Real.pi) z :=
    (Complex.hasDerivAt_sin _).comp z (hasDerivAt_const_mul (x := z) (Real.pi : ℂ))
  refine analytic_quotient_simple hopen B g hB
    ((show Differentiable ℂ g from fun z => (hd z).differentiableAt).differentiableOn.analyticOnNhd
      hopen) ?_
  intro z hz h
  change 0 < z.re at hz
  change Complex.sin (Real.pi * z) = 0 at h
  constructor
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    rw [mul_comm] at hk
    have heq : z = (k : ℂ) := mul_right_cancel₀ hpi hk
    rw [heq, Complex.intCast_re] at hz
    have hkpos : 0 < k := by exact_mod_cast hz
    have hkc : (k : ℂ) = (k.toNat : ℂ) := by
      exact_mod_cast (Int.toNat_of_nonneg hkpos.le).symm
    rw [heq, hkc]
    exact hn _ (by omega)
  · rw [(hd z).deriv]
    apply mul_ne_zero _ hpi
    rcases Complex.sin_eq_zero_iff_cos_eq.mp h with h' | h' <;> simp [h']

end HeatCheck
end


section
namespace HeatCheck

/-- The reverse triangle inequality applied to the two exponentials of sine. -/
theorem sin_exp_difference (z : ℂ) :
    Real.exp |z.im| - Real.exp (-|z.im|) ≤ 2 * ‖Complex.sin z‖ := by
  have h := abs_norm_sub_norm_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.neg_im,
    neg_neg, Complex.mul_I_re] at h
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rcases le_total 0 z.im with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact (le_abs_self _).trans h
  · rw [abs_of_nonpos hneg, neg_neg]
    rw [abs_sub_comm] at h
    exact (le_abs_self _).trans h

/-- On the vertical sides of the rectangles the sine norm is exactly cosh. -/
theorem sin_norm_half_integer (z : ℂ) (n : ℕ) (hn : z.re = (n : ℝ) + 1/2) :
    ‖Complex.sin (Real.pi * z)‖ = Real.cosh (Real.pi * |z.im|) := by
  have hre : ((Real.pi : ℂ) * z).re = n * Real.pi + Real.pi / 2 := by
    rw [Complex.re_ofReal_mul, hn]
    ring
  rw [Complex.sin_eq, hre, Complex.im_ofReal_mul, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_cosh, Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  simp only [neg_zero, Complex.ofReal_zero, zero_mul, add_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.cosh_pos _)]
  rw [← Real.cosh_abs (x := Real.pi * z.im), abs_mul, abs_of_pos Real.pi_pos]

/-- Uniform lower bound on all vertical half-integer lines and horizontal lines
at height at least one in absolute value, as needed for the rectangle argument. -/
theorem sin_lower_exists : ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ,
    ((∃ n : ℕ, z.re = (n : ℝ) + 1/2) ∨ 1 ≤ |z.im|) →
    c * Real.exp (Real.pi * |z.im|) ≤ ‖Complex.sin (Real.pi * z)‖ := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro z hz
  rcases hz with ⟨n, hn⟩ | hh
  · rw [sin_norm_half_integer z n hn, Real.cosh_eq]
    linarith only [Real.exp_pos (Real.pi * |z.im|), Real.exp_pos (-(Real.pi * |z.im|))]
  · have h := sin_exp_difference (Real.pi * z)
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos] at h
    have hl : 1 ≤ Real.pi * |z.im| := by
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) hh
    have hu : Real.exp (-(Real.pi * |z.im|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith only [h, hl, hu, Real.add_one_le_exp (Real.pi * |z.im|)]

end HeatCheck
end


section
namespace HeatCheck

/-- The logarithmic multiplier used in the half-plane uniqueness argument. -/
noncomputable def tilt (k a : ℝ) (z : ℂ) : ℂ :=
  (z - ((1 / 2 : ℝ) : ℂ)) * ((k : ℂ) - a * Complex.log z)

theorem tilt_real (k a : ℝ) (z : ℂ) :
    (tilt k a z).re = (z.re - 1 / 2) * (k - a * Real.log ‖z‖) +
      a * (z.im * z.arg) := by
  simp only [tilt, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, Complex.log_im]
  ring

theorem tilt_aux (k a : ℝ) (ha : 0 < a) (w : ℂ)
    (hw : 1/2 ≤ w.re) (hsize : w.re = 1/2 ∨ Real.exp (k/a) ≤ ‖w‖) :
    (tilt k a w).re ≤ a * Real.pi * |w.im| := by
  rw [tilt_real]
  have hf : (w.re - 1/2) * (k - a * Real.log ‖w‖) ≤ 0 := by
    rcases hsize with h | h
    · rw [h, sub_self, zero_mul]
    · have hlog := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp, div_le_iff₀ ha, mul_comm] at hlog
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw) (sub_nonpos.mpr hlog)
  have hi : w.im * w.arg ≤ |w.im| * Real.pi := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) (abs_nonneg _)
  linarith only [hf, mul_le_mul_of_nonneg_left hi ha.le]

theorem tilt_differentiable (J : ℂ → ℂ)
    (hj : AnalyticOnNhd ℂ J {z : ℂ | 0 < z.re}) (k a : ℝ) (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => J w * Complex.exp (tilt k a w)) z := by
  have hl : DifferentiableAt ℂ Complex.log z := Complex.differentiableAt_log (Or.inl hz)
  exact (hj z hz).differentiableAt.mul (((differentiableAt_id.sub_const
    ((1 / 2 : ℝ) : ℂ)).mul (differentiableAt_const _ |>.sub (hl.const_mul (a : ℂ)))).cexp)

theorem tilt_forces_zero (J : ℂ → ℂ) (a C : ℝ) (z : ℂ) (hz : 1/2 < z.re)
    (hb : ∀ k : ℝ, ‖J z * Complex.exp (tilt k a z)‖ ≤ C) : J z = 0 := by
  by_contra hne
  have hp := norm_pos_iff.mpr hne
  let L := C / ‖J z‖
  let k := (L - a * (z.im * z.arg)) / (z.re - 1/2) + a * Real.log ‖z‖
  have ht : (tilt k a z).re = L := by
    rw [tilt_real]
    dsimp only [k]
    rw [add_sub_cancel_right, mul_div_cancel₀ _ (sub_pos.mpr hz).ne', sub_add_cancel]
  have h := hb k
  rw [norm_mul, Complex.norm_exp, ht, mul_comm, ← le_div_iff₀ hp] at h
  exact (not_lt.mpr h) (lt_of_lt_of_le (lt_add_one L) (Real.add_one_le_exp L))

end HeatCheck
end


section
open Set Complex Bornology Metric

namespace HeatCheck

/-- Propagate the boundary estimate to the whole closed rectangle by
the complex maximum modulus principle. -/
theorem rectangle_max (g : ℂ → ℂ) (C : ℝ)
    (hg : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (n : ℕ) (hn : 0 < n)
    (hb : ∀ z : ℂ, 1/2 ≤ z.re →
      (z.re = 1/2 ∨ z.re = (n:ℝ) + 1/2 ∨ |z.im| = (n:ℝ) + 1) → ‖g z‖ ≤ C)
    (z : ℂ) (hx : 1/2 ≤ z.re) (hx' : z.re ≤ (n:ℝ) + 1/2)
    (hy : |z.im| ≤ (n:ℝ) + 1) : ‖g z‖ ≤ C := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : (1:ℝ)/2 < (n:ℝ) + 1/2 := lt_add_of_pos_left _ hn'
  have hr : 0 < (n:ℝ) + 1 := add_pos hn' one_pos
  have hv := neg_lt_self hr
  have hc : closure (Ioo (1/2) ((n:ℝ) + 1/2) ×ℂ Ioo (-((n:ℝ) + 1)) ((n:ℝ) + 1)) =
      Icc (1/2) ((n:ℝ) + 1/2) ×ℂ Icc (-((n:ℝ) + 1)) ((n:ℝ) + 1) := by
    rw [closure_reProdIm, closure_Ioo ha.ne, closure_Ioo hv.ne]
  have hd : DiffContOnCl ℂ g
      (Ioo (1/2) ((n:ℝ) + 1/2) ×ℂ Ioo (-((n:ℝ) + 1)) ((n:ℝ) + 1)) := by
    apply DifferentiableOn.diffContOnCl
    rw [hc]
    intro w hw
    exact (hg w ((half_pos zero_lt_one).trans_le hw.1.1)).differentiableWithinAt
  refine norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hd ?_ ?_
  · intro w hw
    rw [frontier_reProdIm, closure_Ioo ha.ne, closure_Ioo hv.ne,
      frontier_Ioo ha, frontier_Ioo hv] at hw
    rcases hw with h | h
    · have hi : w.im = -((n:ℝ) + 1) ∨ w.im = (n:ℝ) + 1 := h.2
      exact hb w h.1.1 (Or.inr (Or.inr ((abs_eq hr.le).2 hi.symm)))
    · have hw' : w.re = 1/2 ∨ w.re = (n:ℝ) + 1/2 := h.1
      rcases hw' with hw' | hw'
      · exact hb w hw'.ge (Or.inl hw')
      · exact hb w (ha.le.trans hw'.ge) (Or.inr (Or.inl hw'))
  · rw [hc]
    exact ⟨⟨hx, hx'⟩, abs_le.mp hy⟩

end HeatCheck
end


section
namespace HeatCheck

/-- A half-plane uniqueness theorem. A uniform strict gap below π in the
exponential type suffices. We use only the bound on the right of 1/2. -/
theorem carlson (B : ℂ → ℂ) (hB : AnalyticOnNhd ℂ B {z : ℂ | 0 < z.re})
    (hn : ∀ n : ℕ, 0 < n → B (n : ℂ) = 0)
    (C a : ℝ) (ha : 0 < a)
    (hb : ∀ w : ℂ, 1/2 ≤ w.re →
      ‖B w‖ ≤ C * Real.exp ((Real.pi - a * Real.pi) * |w.im|))
    (z : ℂ) (hz : 1/2 < z.re) : B z = 0 := by
  obtain ⟨J,hJ,hBJ⟩ := sine_quotient B hB hn
  obtain ⟨c,hc,hsin⟩ := sin_lower_exists
  have he : J z = 0 := by
    apply tilt_forces_zero J a (C / c) z hz
    intro k
    obtain ⟨n,hn'⟩ := exists_nat_gt (max (Real.exp (k/a)) (max z.re |z.im|))
    obtain ⟨hnk,hnz⟩ := max_lt_iff.mp hn'
    obtain ⟨hnx,hny⟩ := max_lt_iff.mp hnz
    have hpos : (0:ℝ) < n := (Real.exp_pos _).trans hnk
    refine rectangle_max _ _ (tilt_differentiable J hJ k a) n (Nat.cast_pos.mp hpos)
      ?_ z hz.le (by linarith) (by linarith)
    intro w hw hside
    have hsmall : w.re = 1/2 ∨ Real.exp (k/a) ≤ ‖w‖ := by
      rcases hside with h | h | h
      · exact Or.inl h
      · right
        have := Complex.re_le_norm w
        linarith
      · right
        have := Complex.abs_im_le_norm w
        linarith
    have hsin' : c * Real.exp (Real.pi * |w.im|) ≤ ‖Complex.sin (Real.pi * w)‖ := by
      apply hsin
      rcases hside with h | h | h
      · exact Or.inl ⟨0, by simpa using h⟩
      · exact Or.inl ⟨n,h⟩
      · exact Or.inr (by linarith)
    have hex := Real.exp_le_exp.mpr (tilt_aux k a ha w hw hsmall)
    rw [norm_mul, Complex.norm_exp, le_div_iff₀ hc]
    apply le_of_mul_le_mul_right _ (Real.exp_pos ((Real.pi - a * Real.pi) * |w.im|))
    calc
      _ ≤ ‖J w‖ * Real.exp (a * Real.pi * |w.im|) * c *
          Real.exp ((Real.pi - a * Real.pi) * |w.im|) := by gcongr
      _ = ‖J w‖ * (c * Real.exp (Real.pi * |w.im|)) := by
        rw [show Real.pi * |w.im| = a * Real.pi * |w.im| +
          (Real.pi - a * Real.pi) * |w.im| by ring, Real.exp_add]
        ring
      _ ≤ ‖J w‖ * ‖Complex.sin (Real.pi * w)‖ :=
        mul_le_mul_of_nonneg_left hsin' (norm_nonneg _)
      _ = ‖B w‖ := by rw [hBJ w (by linarith), norm_mul]
      _ ≤ _ := hb w hw
  rw [hBJ z (by linarith), he, zero_mul]

end HeatCheck
end


section
open Filter Topology

namespace HeatCheck

/-- Specializing the uniqueness theorem to step size 4/3 and sector angle π/3.
The growth exponent becomes 8π/9, strictly below π. -/
theorem grid_unique (G : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ G {s : ℂ | 1 < s.re})
    (hc : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re →
      ‖G s‖ ≤ C * Real.exp (2 * Real.pi / 3 * |s.im|))
    (hz : ∀ k : ℕ, 0 < k → G (4/3 * (k : ℂ)) = 0)
    (s : ℂ) (hs : 1 < s.re) : G s = 0 := by
  let D : ℂ → ℂ := fun z => 4/3 * (1+z)
  let B := G ∘ D
  have hre (z : ℂ) : (D z).re = 4/3 * (1+z.re) := by
    simp [D, Complex.mul_re]
  have him (z : ℂ) : |(D z).im| = 4/3 * |z.im| := by
    have h : (D z).im = 4/3 * z.im := by
      simp [D, Complex.mul_im]
    rw [h, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4/3)]
  have hb : AnalyticOnNhd ℂ B {z : ℂ | 0 < z.re} := by
    intro z h
    change 0 < z.re at h
    have hd : AnalyticAt ℂ D z :=
      analyticAt_const.mul (analyticAt_const.add analyticAt_id)
    exact (ha (D z) (show 1 < (D z).re by rw [hre]; linarith)).comp hd
  have hn (n : ℕ) (_ : 0 < n) : B (n : ℂ) = 0 := by
    simpa only [B, D, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_comm (n : ℂ)]
      using hz (n+1) (Nat.succ_pos n)
  obtain ⟨C,hC⟩ := hc
  have hbound (z : ℂ) (h : 1/2 ≤ z.re) :
      ‖B z‖ ≤ C * Real.exp ((Real.pi - (1/9) * Real.pi) * |z.im|) := by
    have hl := hC (D z) (by rw [hre]; linarith)
    rw [him, show 2 * Real.pi / 3 * (4/3 * |z.im|) =
      (Real.pi - 1/9 * Real.pi) * |z.im| by ring] at hl
    exact hl
  have he : G =ᶠ[𝓝 (3 : ℂ)] (fun _ => (0 : ℂ)) := by
    have h3 : 2 < (3 : ℂ).re := by norm_num
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h3)] with q hq
    change 2 < q.re at hq
    let z := (3 / 4 : ℂ) * q - 1
    have hq' : D z = q := by dsimp only [D,z]; ring
    have hy := hre z
    rw [hq'] at hy
    have h := carlson B hb hn C (1/9) (by norm_num) hbound z (by linarith)
    simpa only [B, Function.comp_apply, hq'] using h
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_re_gt 1).isPreconnected
    (show (3 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num) he hs

/-- Interpolation data for the normalized transform G(s) = -2 R^s sin(πs) M(s).
Existence is proved below from explicit contour conditions. -/
def MellinData (p : FormalMultilinearSeries ℝ ℝ ℝ) : Prop :=
  ∃ (G : ℂ → ℂ) (R : ℝ), 0 < R ∧
    AnalyticOnNhd ℂ G {s : ℂ | 1 < s.re} ∧
    (∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re →
       ‖G s‖ ≤ C * Real.exp (2 * Real.pi / 3 * |s.im|)) ∧
    (∀ k : ℕ, 0 < k → G (4/3 * (k : ℂ)) = 0) ∧
    ∀ n : ℕ, 2 ≤ n →
      G (n : ℂ) = (2 * Real.pi : ℂ) * ((p.coeff n : ℂ) * (-R : ℂ)^n)

theorem mellin_coeff_zero (p : FormalMultilinearSeries ℝ ℝ ℝ) (h : MellinData p)
    (n : ℕ) (hn : 2 ≤ n) : p.coeff n = 0 := by
  obtain ⟨G,R,hR,ha,hc,hz,hp⟩ := h
  have hs : 1 < (n : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < n by omega)
  have hx := grid_unique G ha hc hz n hs
  rw [hp n hn] at hx
  have h1 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simpa [h1,h2,hR.ne',Real.pi_ne_zero] using hx

/-- The implication from the spatial equation to the transform used in the reduction. -/
def TransformBridge : Prop :=
  ∀ (w : ℝ → ℝ → ℝ), EvenData (3/2) w →
  ∀ p : FormalMultilinearSeries ℝ ℝ ℝ,
    HasFPowerSeriesWithinAt (fun t => w t 0) p (Set.Ici 0) 0 → MellinData p

theorem conditional_result (h : TransformBridge) : ¬ Claim := by
  exact reduction (fun w hw p hp => mellin_coeff_zero p (h w hw p hp))

end HeatCheck
end


section
open Filter Topology MeasureTheory

namespace HeatCheck

private theorem laplace_estimate (p q s : ℂ) (b B : ℝ) (hr : 0 ≤ p.re)
    (hi : |p.im| ≤ 2 * Real.pi / 3) (hs : b ≤ s.re) (hB : |s.im| ≤ B) :
    ‖q * Complex.exp (-s * p)‖ ≤
      (‖q‖ * Real.exp (-b * p.re)) * Real.exp (2 * Real.pi / 3 * B) := by
  rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg q)
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hs hr
  have h₂ : p.im * s.im ≤ 2 * Real.pi / 3 * B :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hi hB (abs_nonneg _) ((abs_nonneg _).trans hi))
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im]
  linarith

private theorem laplace_factor (p : ℂ) (d : ℝ) (hd : 0 < d) (hr : 0 ≤ p.re)
    (hi : |p.im| ≤ 2 * Real.pi / 3) :
    ‖p‖ ≤ (d⁻¹ + 2 * Real.pi / 3) * Real.exp (d * p.re) := by
  have hπ : 0 ≤ 2 * Real.pi / 3 := (abs_nonneg _).trans hi
  calc
    ‖p‖ ≤ p.re + 2 * Real.pi / 3 := by
      apply (Complex.norm_le_abs_re_add_abs_im p).trans
      rw [abs_of_nonneg hr]
      exact add_le_add le_rfl hi
    _ ≤ (d⁻¹ + 2 * Real.pi / 3) * (d * p.re + 1) := by
      rw [mul_add, mul_one, add_mul, ← mul_assoc d⁻¹ d, inv_mul_cancel₀ hd.ne', one_mul]
      linarith only [mul_nonneg hπ (mul_nonneg hd.le hr), (inv_pos.mpr hd).le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

/-- The transform integral converges absolutely at every interior point. -/
theorem laplace_integrable (p q : ℝ → ℂ) (hp : Measurable p) (hq : Measurable q)
    (hre : ∀ t, 0 ≤ (p t).re) (him : ∀ t, |(p t).im| ≤ 2*Real.pi/3)
    (hi : ∀ b : ℝ, 1 < b → Integrable (fun t => ‖q t‖ * Real.exp (-b * (p t).re)))
    (s : ℂ) (hs : 1 < s.re) :
    Integrable (fun t => q t * Complex.exp (-s * p t)) := by
  have hm : Measurable (fun t => Complex.exp (-s * p t)) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul hp)
  exact ((hi s.re hs).mul_const (Real.exp (2 * Real.pi / 3 * |s.im|))).mono'
    (hq.mul hm).aestronglyMeasurable (ae_of_all _ fun t =>
      laplace_estimate (p t) (q t) s s.re |s.im| (hre t) (him t) le_rfl le_rfl)

/-- A Laplace transform with bounded imaginary phase is analytic on the half-plane
of absolute convergence. A small horizontal loss absorbs the derivative factor. -/
theorem laplace_analytic (p q : ℝ → ℂ) (hp : Measurable p) (hq : Measurable q)
    (hre : ∀ t, 0 ≤ (p t).re) (him : ∀ t, |(p t).im| ≤ 2*Real.pi/3)
    (hi : ∀ b : ℝ, 1 < b → Integrable (fun t => ‖q t‖ * Real.exp (-b * (p t).re))) :
    AnalyticOnNhd ℂ (fun s => ∫ t : ℝ, q t * Complex.exp (-s * p t)) {s : ℂ | 1 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  change 1 < s.re at hs
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  obtain ⟨c, hbc, hcs⟩ := exists_between hbs
  let B := |s.im| + 1
  let E := Real.exp (2 * Real.pi / 3 * B)
  let K := (c-b)⁻¹ + 2 * Real.pi / 3
  let U := {z : ℂ | c < z.re ∧ |z.im| < B}
  have hB : |s.im| < B := lt_add_one _
  have hU : U ∈ 𝓝 s :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)).mem_nhds ⟨hcs,hB⟩
  let F := fun z t => q t * Complex.exp (-z * p t)
  let F' := fun z t => q t * (Complex.exp (-z * p t) * (-1 * p t))
  have hm (z : ℂ) : Measurable (fun t => Complex.exp (-z * p t)) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul hp)
  have hmF (z : ℂ) : AEStronglyMeasurable (F z) volume := (hq.mul (hm z)).aestronglyMeasurable
  have hiF : Integrable (F s) :=
    laplace_integrable p q hp hq hre him hi s hs
  have hmF' : AEStronglyMeasurable (F' s) volume :=
    (hq.mul ((hm s).mul (measurable_const.mul hp))).aestronglyMeasurable
  have hbound (t : ℝ) (z : ℂ) (hz : z ∈ U) :
      ‖F' z t‖ ≤ (‖q t‖ * Real.exp (-b * (p t).re)) * (E*K) := by
    have h₁ := laplace_estimate (p t) (q t) z c B (hre t) (him t) hz.1.le hz.2.le
    have h₂ := laplace_factor (p t) (c-b) (sub_pos.mpr hbc) (hre t) (him t)
    dsimp only [F']
    rw [← mul_assoc, norm_mul, norm_mul (-1 : ℂ), norm_neg, norm_one, one_mul]
    refine le_trans (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)) ?_
    have hx : Real.exp (-c * (p t).re) * Real.exp ((c-b) * (p t).re) =
        Real.exp (-b * (p t).re) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [E,K]
    rw [← hx]
    exact le_of_eq (by ring)
  have hdiff (t : ℝ) (z : ℂ) :
      HasDerivAt (fun v => F v t) (F' z t) z :=
    (((hasDerivAt_id' z).neg.mul_const (p t)).cexp).const_mul (q t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun t => (‖q t‖ * Real.exp (-b * (p t).re)) * (E*K))
    hU (Eventually.of_forall hmF) hiF hmF' (ae_of_all _ hbound) ((hi b hb).mul_const (E*K))
    (ae_of_all _ fun t z _ => hdiff t z)).2.differentiableAt.differentiableWithinAt

end HeatCheck
end


section
open MeasureTheory

namespace HeatCheck

/-- A horizontal half-line, held at its initial point for negative parameters. -/
noncomputable def rayP (y x : ℝ) : ℂ := (max x 0 : ℝ) + y * Complex.I

/-- The restriction to the open half-line, extended by zero. -/
noncomputable def rayQ (F : ℂ → ℂ) (y : ℝ) :=
  Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ => F (x + y * Complex.I))

theorem ray_properties (F : ℂ → ℂ) (y : ℝ) (hy : |y| ≤ 2 * Real.pi / 3)
    (hc : ContinuousOn (fun x : ℝ => F (x + y * Complex.I)) (Set.Ici 0))
    (hg : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ‖F (x + y * Complex.I)‖ ≤ C * Real.exp x) :
    Measurable (rayP y) ∧ Measurable (rayQ F y) ∧
    (∀ t, 0 ≤ (rayP y t).re) ∧
    (∀ t, |(rayP y t).im| ≤ 2 * Real.pi / 3) ∧
    (∀ b : ℝ, 1 < b → Integrable (fun t => ‖rayQ F y t‖ * Real.exp (-b * (rayP y t).re))) := by
  have hp : Continuous (rayP y) := by unfold rayP; fun_prop
  have hq : Measurable (rayQ F y) := by
    have hfc : Continuous (fun t => F (rayP y t)) :=
      hc.comp_continuous (f := fun t : ℝ => max t 0) (by fun_prop) (fun x => Set.mem_Ici.mpr (le_max_right x 0))
    have he : rayQ F y = Set.indicator (Set.Ioi (0 : ℝ)) (fun t => F (rayP y t)) := by
      funext t
      by_cases ht : t ∈ Set.Ioi (0 : ℝ)
      · rw [rayQ, Set.indicator_of_mem ht, Set.indicator_of_mem ht, rayP,
          max_eq_left (Set.mem_Ioi.mp ht).le]
      · rw [rayQ, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    rw [he]
    exact hfc.measurable.indicator measurableSet_Ioi
  refine ⟨hp.measurable, hq, ?_, ?_, ?_⟩
  · intro t
    simp [rayP]
  · intro t
    simpa [rayP] using hy
  · intro b hb
    obtain ⟨C, hC⟩ := hg
    have hi : IntegrableOn (fun t : ℝ => C * Real.exp ((1 - b) * t)) (Set.Ioi 0) :=
      Integrable.const_mul (integrableOn_exp_mul_Ioi (sub_neg.mpr hb) 0) C
    have hm : Continuous (fun t => Real.exp (-b * (rayP y t).re)) := by fun_prop
    refine (hi.integrable_indicator measurableSet_Ioi).mono'
      (hq.norm.mul hm.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    change ‖‖rayQ F y t‖ * Real.exp (-b * (rayP y t).re)‖ ≤ _
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · have ht0 := (Set.mem_Ioi.mp ht).le
      rw [rayQ, Set.indicator_of_mem ht, Set.indicator_of_mem ht, rayP, max_eq_left ht0]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      rw [show (1-b)*t = t + -b*t by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC t ht0) (Real.exp_pos _).le
    · rw [rayQ, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      simp

/-- The extended-ray transform is the original half-line integral. -/
theorem ray_transform (F : ℂ → ℂ) (y : ℝ) (s : ℂ) :
    (∫ t : ℝ, rayQ F y t * Complex.exp (-s * rayP y t)) =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), F (t + y * Complex.I) * Complex.exp (-s * (t + y * Complex.I)) := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [rayQ, Set.indicator_of_mem ht, Set.indicator_of_mem ht, rayP,
      max_eq_left (Set.mem_Ioi.mp ht).le]
  · rw [rayQ, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]

end HeatCheck
end


section
open MeasureTheory

namespace HeatCheck

/-- Extend the imaginary coordinate off the arc by clipping both ends. -/
noncomputable def arcP (b y : ℝ) : ℂ :=
  ((max (-b) (min b y) : ℝ) : ℂ) * Complex.I

/-- Extend the data on the arc by zero. -/
noncomputable def arcQ (F : ℂ → ℂ) (b : ℝ) :=
  Set.indicator (Set.Ioc (-b) b) (fun y : ℝ => F (y * Complex.I))

theorem arc_bounds (F : ℂ → ℂ) (b : ℝ) (hb : 0 < b) (hπ : b ≤ 2*Real.pi/3)
    (hF : ContinuousOn (fun y : ℝ => F (y * Complex.I)) (Set.Icc (-b) b)) :
    Measurable (arcP b) ∧ Measurable (arcQ F b) ∧
    (∀ t, 0 ≤ (arcP b t).re) ∧ (∀ t, |(arcP b t).im| ≤ 2*Real.pi/3) ∧
    (∀ a : ℝ, 1 < a → Integrable
      (fun t => ‖arcQ F b t‖ * Real.exp (-a * (arcP b t).re))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun y : ℝ => max (-b) (min b y)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact ((Complex.continuous_ofReal.comp hc).mul continuous_const).measurable
  · classical
    rw [arcQ, ← Set.piecewise_eq_indicator]
    exact (hF.mono Set.Ioc_subset_Icc_self).measurable_piecewise
      continuous_zero.continuousOn measurableSet_Ioc
  · intro t
    simp [arcP]
  · intro t
    rw [arcP, Complex.mul_I_im, Complex.ofReal_re]
    apply le_trans _ hπ
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hb.le) (min_le_left _ _)⟩
  · intro a _
    have hq : Integrable (arcQ F b) :=
      (hF.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc
    simpa [arcP] using hq.norm

theorem arc_transform (F : ℂ → ℂ) (b : ℝ) (hb : 0 < b) (s : ℂ) :
    (∫ t : ℝ, arcQ F b t * Complex.exp (-s * arcP b t)) =
      (∫ y : ℝ in -b..b, F (y * Complex.I) * Complex.exp (-s * (y * Complex.I))) := by
  rw [intervalIntegral.integral_of_le (neg_le_self hb.le),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases h : y ∈ Set.Ioc (-b) b
  · have he : arcP b y = y * Complex.I := by
      rw [arcP, min_eq_right h.2, max_eq_right h.1.le]
    simp only [arcQ, Set.indicator_of_mem h, he]
  · simp only [arcQ, Set.indicator_of_notMem h, zero_mul]

end HeatCheck
end


section
open MeasureTheory

namespace HeatCheck

/-- A bound for the Laplace integral uniform on the closed half-plane
where the real part is at least two. -/
theorem laplace_bound (p q : ℝ → ℂ) (hp : Measurable p) (hq : Measurable q)
    (hre : ∀ t, 0 ≤ (p t).re) (him : ∀ t, |(p t).im| ≤ 2*Real.pi/3)
    (hi : ∀ b : ℝ, 1 < b → Integrable (fun t => ‖q t‖ * Real.exp (-b * (p t).re))) :
    ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re →
      ‖∫ t : ℝ, q t * Complex.exp (-s * p t)‖ ≤ C * Real.exp (2*Real.pi/3 * |s.im|) := by
  refine ⟨∫ t : ℝ, ‖q t‖ * Real.exp (-2 * (p t).re), ?_⟩
  intro s hs
  have hbound (t : ℝ) : ‖q t * Complex.exp (-s * p t)‖ ≤
      ‖q t‖ * Real.exp (-2 * (p t).re) * Real.exp (2*Real.pi/3 * |s.im|) := by
    rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.exp_le_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        neg_mul s.im, sub_neg_eq_add]
    apply add_le_add (mul_le_mul_of_nonneg_right (neg_le_neg hs) (hre t))
    calc
      s.im * (p t).im ≤ |s.im * (p t).im| := le_abs_self _
      _ = |(p t).im| * |s.im| := by rw [abs_mul, mul_comm]
      _ ≤ 2*Real.pi/3 * |s.im| := mul_le_mul_of_nonneg_right (him t) (abs_nonneg _)
  have hm : Measurable (fun t => q t * Complex.exp (-s * p t)) :=
    hq.mul ((measurable_const.mul hp).cexp)
  have hg := (hi 2 one_lt_two).mul_const (Real.exp (2*Real.pi/3 * |s.im|))
  have hf := hg.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  rw [← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hf.norm hg hbound)

end HeatCheck
end


section
open MeasureTheory

namespace HeatCheck

/-- The absolutely convergent boundary series on the circle of radius R,
parametrized from the positive real axis via the negative real axis. -/
noncomputable def logSeries (p : FormalMultilinearSeries ℝ ℝ ℝ) (R θ : ℝ) : ℂ :=
  ∑' j : ℕ, ((p.coeff j : ℂ) * (-R : ℂ)^j) * Complex.exp ((j : ℂ) * θ * Complex.I)

/-- Any strictly interior radius gives an absolutely summable majorant. -/
theorem summable_coeff_of_radius (p : FormalMultilinearSeries ℝ ℝ ℝ) (R : ℝ)
    (hR : 0 < R) (hrad : ENNReal.ofReal R < p.radius) :
    Summable (fun j : ℕ => |p.coeff j| * R^j) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hR.le] at hrad
  simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef, Real.norm_eq_abs]
    using! p.summable_norm_mul_pow hrad

/-- Uniform convergence around the entire circle gives continuity in the angle. -/
theorem continuous_logSeries (p : FormalMultilinearSeries ℝ ℝ ℝ) (R : ℝ)
    (hR : 0 < R) (hs : Summable (fun j : ℕ => |p.coeff j| * R^j)) :
    Continuous (logSeries p R) := by
  unfold logSeries
  refine continuous_tsum
    (f := fun (j : ℕ) (θ : ℝ) => ((p.coeff j : ℂ) * (-R : ℂ)^j) *
      Complex.exp ((j : ℂ) * θ * Complex.I)) ?_ hs ?_
  · intro j
    fun_prop
  · intro j θ
    simp [norm_pow, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Real.norm_eq_abs, abs_of_pos hR]

/-- The exponential modes for distinct integer frequencies are orthogonal. -/
theorem logArc_orthogonal (j n : ℕ) (hne : j ≠ n) :
    (∫ θ in -Real.pi..Real.pi, Complex.exp (((j : ℂ) - n) * Complex.I * θ)) = 0 := by
  have hc : ((j : ℂ) - n) * Complex.I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) Complex.I_ne_zero
  have he : Complex.exp (((j : ℂ) - n) * Complex.I * Real.pi) =
      Complex.exp (((j : ℂ) - n) * Complex.I * -(Real.pi : ℂ)) := by
    calc
      _ = Complex.exp (((j : ℂ) - n) * Complex.I * -(Real.pi : ℂ) +
          (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        congr 1
        push_cast
        ring
      _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [integral_exp_mul_complex hc, Complex.ofReal_neg, he, sub_self, zero_div]

/-- Fourier extraction of the n-th Taylor coefficient from a circular integral. -/
theorem logSeries_integral (p : FormalMultilinearSeries ℝ ℝ ℝ) (R : ℝ)
    (hR : 0 < R) (hs : Summable (fun j : ℕ => |p.coeff j| * R^j)) (n : ℕ) :
    (∫ θ in -Real.pi..Real.pi, logSeries p R θ * Complex.exp (-(n : ℂ) * θ * Complex.I)) =
    (2 * Real.pi : ℂ) * ((p.coeff n : ℂ) * (-R : ℂ)^n) := by
  let F (j : ℕ) (θ : ℝ) : ℂ :=
    ((p.coeff j : ℂ) * (-R : ℂ)^j) * Complex.exp (((j : ℂ) - n) * Complex.I * θ)
  have hfun (θ : ℝ) :
      logSeries p R θ * Complex.exp (-(n : ℂ) * θ * Complex.I) = ∑' j : ℕ, F j θ := by
    rw [logSeries, ← tsum_mul_right]
    apply tsum_congr
    intro j
    dsimp only [F]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hnorm (j : ℕ) (θ : ℝ) : ‖F j θ‖ = |p.coeff j| * R^j := by
    simp [F, norm_pow, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Real.norm_eq_abs, abs_of_pos hR]
  have hInt (j : ℕ) : IntegrableOn (F j) (Set.Ioc (-Real.pi) Real.pi) := by
    have hc : Continuous (F j) := by unfold F; fun_prop
    exact hc.integrableOn_Ioc
  have hSum : Summable (fun j : ℕ => ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F j θ‖) := by
    simp_rw [hnorm, setIntegral_const, smul_eq_mul]
    exact hs.mul_left _
  have hle : -Real.pi ≤ Real.pi := neg_le_self Real.pi_pos.le
  simp_rw [hfun]
  rw [intervalIntegral.integral_of_le hle,
    ← integral_tsum_of_summable_integral_norm (F := F) hInt hSum, tsum_eq_single n]
  · rw [← intervalIntegral.integral_of_le hle]
    simp only [F, sub_self, zero_mul, Complex.exp_zero, mul_one, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast
    ring
  · intro j hj
    rw [← intervalIntegral.integral_of_le hle]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, logArc_orthogonal j n hj, mul_zero]

/-- Complexification of the real time expansion at the initial point. -/
noncomputable def complexSeries (p : FormalMultilinearSeries ℝ ℝ ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (p.coeff j : ℂ) * z^j

theorem complexSeries_analytic (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    AnalyticOnNhd ℂ (complexSeries p) (Metric.eball 0 p.radius) := by
  let q := FormalMultilinearSeries.ofScalars ℂ (fun j => (p.coeff j : ℂ))
  have hr : q.radius = p.radius := by
    simp only [q, FormalMultilinearSeries.radius, FormalMultilinearSeries.norm_apply_eq_norm_coef,
      FormalMultilinearSeries.coeff_ofScalars, Complex.norm_real]
  have he : q.sum = complexSeries p := by
    funext z
    simpa only [FormalMultilinearSeries.ofScalarsSum, smul_eq_mul]
      using! FormalMultilinearSeries.ofScalars_sum_eq (fun j => (p.coeff j : ℂ)) z
  rw [← hr, ← he]
  exact q.analyticOnNhd

theorem complexSeries_ofReal (p : FormalMultilinearSeries ℝ ℝ ℝ) (t : ℝ) :
    complexSeries p t = (p.sum t : ℂ) := by
  rw [complexSeries, FormalMultilinearSeries.sum, Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm,
    Complex.ofReal_mul, Complex.ofReal_pow]

theorem logSeries_eq_complexSeries (p : FormalMultilinearSeries ℝ ℝ ℝ) (R θ : ℝ) :
    logSeries p R θ = complexSeries p ((-R : ℂ) * Complex.exp (θ * Complex.I)) := by
  unfold logSeries complexSeries
  apply tsum_congr
  intro j
  rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc (j : ℂ), mul_assoc (p.coeff j : ℂ)]

theorem complexSeries_agrees (f : ℝ → ℝ) (p : FormalMultilinearSeries ℝ ℝ ℝ)
    (r : ENNReal) (hf : HasFPowerSeriesWithinOnBall f p (Set.Ici 0) 0 r)
    (t : ℝ) (ht : 0 ≤ t) (htr : ENNReal.ofReal t < r) :
    complexSeries p t = (f t : ℂ) := by
  have ht' : t ∈ Metric.eball (0 : ℝ) r := by
    rw [mem_eball_zero_iff, Real.enorm_eq_ofReal ht]
    exact htr
  have hmem : 0 + t ∈ insert (0 : ℝ) (Set.Ici 0) := by
    rw [zero_add]
    exact Set.mem_insert_of_mem _ ht
  have h := hf.sum hmem ht'
  rw [zero_add] at h
  rw [complexSeries_ofReal, h]

end HeatCheck
end


section
open Filter Topology MeasureTheory

namespace HeatCheck

noncomputable def edge : ℝ := 2 * Real.pi / 3

theorem edge_pos : 0 < edge := by unfold edge; positivity

theorem edge_lt : edge < Real.pi := by unfold edge; linarith [Real.pi_pos]

/-- Regularity required of the centered solution after the change of variables
t = -R exp(z). The two horizontal strips map into |arg t| ≤ π/3. -/
structure StripData (F : ℂ → ℂ) : Prop where
  diff : ∀ x y : ℝ, 0 ≤ x → edge ≤ |y| → |y| ≤ Real.pi →
    DifferentiableAt ℂ F ((x : ℂ) + y * Complex.I)
  growth : ∃ C : ℝ, ∀ x y : ℝ, 0 ≤ x → edge ≤ |y| → |y| ≤ Real.pi →
    ‖F ((x : ℂ) + y * Complex.I)‖ ≤ C * Real.exp x
  seam : ∀ x : ℝ, 0 ≤ x → F ((x : ℂ) + Real.pi * Complex.I) =
    F ((x : ℂ) + (-Real.pi : ℂ) * Complex.I)
  arc : ContinuousOn (fun y : ℝ => F (y * Complex.I)) (Set.Icc (-Real.pi) Real.pi)

noncomputable def twist (F : ℂ → ℂ) (s z : ℂ) : ℂ :=
  F z * Complex.exp (-s * z)

theorem strip_ray_cont (F : ℂ → ℂ) (hf : StripData F)
    (y : ℝ) (hy : edge ≤ |y|) (hπ : |y| ≤ Real.pi) :
    ContinuousOn (fun x : ℝ => F (x + y * Complex.I)) (Set.Ici 0) := by
  intro x hx
  have hc : Continuous (fun x : ℝ => (x : ℂ) + y * Complex.I) := by fun_prop
  exact ((hf.diff x y hx hy hπ).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + y * Complex.I) hc.continuousAt).continuousWithinAt

theorem twist_diff (F : ℂ → ℂ) (hf : StripData F) (s : ℂ)
    (x y : ℝ) (hx : 0 ≤ x) (hy : edge ≤ |y|) (hπ : |y| ≤ Real.pi) :
    DifferentiableAt ℂ (twist F s) ((x : ℂ) + y * Complex.I) :=
  (hf.diff x y hx hy hπ).mul ((differentiableAt_id.const_mul (-s)).cexp)

theorem twist_arc (F : ℂ → ℂ) (hf : StripData F) (s : ℂ) :
    ContinuousOn (fun y : ℝ => twist F s (y * Complex.I)) (Set.Icc (-Real.pi) Real.pi) := by
  unfold twist
  exact hf.arc.mul (by fun_prop)

theorem twist_seam (F : ℂ → ℂ) (hf : StripData F) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    twist F n ((x : ℂ) + Real.pi * Complex.I) =
    twist F n ((x : ℂ) + (-Real.pi : ℂ) * Complex.I) := by
  unfold twist
  rw [hf.seam x hx]
  congr 1
  have h : -(n : ℂ) * (x + Real.pi * Complex.I) =
      -(n : ℂ) * (x + (-Real.pi : ℂ) * Complex.I) +
      ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem twist_bound (F : ℂ → ℂ) (hf : StripData F) (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, ∀ x y : ℝ, 0 ≤ x → edge ≤ |y| → |y| ≤ Real.pi →
      ‖twist F n ((x : ℂ) + y * Complex.I)‖ ≤ C * Real.exp (-x) := by
  obtain ⟨C,hC⟩ := hf.growth
  refine ⟨C, fun x y hx hy hπ => ?_⟩
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  simp only [twist, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.natCast_re, Complex.neg_im, Complex.natCast_im, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, neg_zero, add_zero,
    zero_mul, sub_zero]
  calc
    _ ≤ C * Real.exp x * Real.exp (-(2:ℝ)*x) :=
      mul_le_mul (hC x y hx hy hπ)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h2) hx))
        (Real.exp_pos _).le ((norm_nonneg _).trans (hC x y hx hy hπ))
    _ = C * Real.exp (-x) := by rw [mul_assoc, ← Real.exp_add, show x + -2 * x = -x by ring]

theorem twist_decay (F : ℂ → ℂ) (hf : StripData F) (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, edge ≤ |y| → |y| ≤ Real.pi →
      ‖twist F n ((x : ℂ) + y * Complex.I)‖ ≤ ε := by
  obtain ⟨C,hC⟩ := twist_bound F hf n hn
  have hh : Tendsto (fun x : ℝ => C * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  filter_upwards [eventually_ge_atTop (0:ℝ), hh.eventually (gt_mem_nhds hε)]
    with x hx h using fun y hy hπ => (hC x y hx hy hπ).trans (le_of_lt h)

theorem twist_integrable (F : ℂ → ℂ) (hf : StripData F) (n : ℕ) (hn : 2 ≤ n)
    (y : ℝ) (hy : edge ≤ |y|) (hπ : |y| ≤ Real.pi) :
    IntegrableOn (fun x : ℝ => twist F n ((x : ℂ) + y * Complex.I)) (Set.Ioi 0) := by
  obtain ⟨C,hC⟩ := twist_bound F hf n hn
  have hc : ContinuousOn (fun x : ℝ => twist F n ((x : ℂ) + y * Complex.I))
      (Set.Ioi 0) := by
    unfold twist
    exact ((strip_ray_cont F hf y hy hπ).mono Set.Ioi_subset_Ici_self).mul (by fun_prop)
  refine ((integrableOn_exp_neg_Ioi 0).const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun x hx =>
    hC x y (le_of_lt hx) hy hπ)

end HeatCheck
end


section
open Filter MeasureTheory Set
open scoped Topology

namespace HeatCheck

/-- Cauchy–Goursat on a horizontal half-strip, with its right edge taken to infinity. -/
theorem strip_deformation (H : ℂ → ℂ) (a c : ℝ) (hac : a ≤ c)
    (hd : ∀ x y : ℝ, 0 ≤ x → y ∈ Icc a c →
      DifferentiableAt ℂ H ((x : ℂ) + y * Complex.I))
    (ha : IntegrableOn (fun x : ℝ => H ((x : ℂ) + a * Complex.I)) (Ioi 0))
    (hc : IntegrableOn (fun x : ℝ => H ((x : ℂ) + c * Complex.I)) (Ioi 0))
    (hv : Tendsto (fun x : ℝ => ∫ y : ℝ in a..c, H ((x : ℂ) + y * Complex.I))
      atTop (𝓝 0)) :
    (∫ y : ℝ in a..c, H (y * Complex.I)) =
      Complex.I * (∫ x : ℝ in Ioi 0, H ((x : ℂ) + c * Complex.I)) -
      Complex.I * (∫ x : ℝ in Ioi 0, H ((x : ℂ) + a * Complex.I)) := by
  have hlim := (((intervalIntegral_tendsto_integral_Ioi 0 hc tendsto_id).const_mul Complex.I).sub
    ((intervalIntegral_tendsto_integral_Ioi 0 ha tendsto_id).const_mul Complex.I)).add hv
  rw [add_zero] at hlim
  refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H ⟨0, a⟩ ⟨R, c⟩
    (by
      intro z hz
      change z.re ∈ uIcc (0 : ℝ) R ∧ z.im ∈ uIcc a c at hz
      rw [uIcc_of_le hR, uIcc_of_le hac] at hz
      have h := hd z.re z.im hz.1.1 hz.2
      rw [Complex.re_add_im] at h
      exact h.differentiableWithinAt)
  simp only [Complex.ofReal_zero, zero_add, smul_eq_mul] at hh
  have hm := congrArg (fun u : ℂ => Complex.I * u) hh
  simp only [mul_zero, mul_sub, mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I,
    neg_one_mul] at hm
  simp only [id_eq]
  linear_combination -hm

/-- Join the upper and lower half-strips along the periodic seam.
The middle segment stays on the imaginary axis. -/
theorem deform (H : ℂ → ℂ) (b : ℝ) (hb : 0 < b) (hbp : b < Real.pi)
    (hd : ∀ x y : ℝ, 0 ≤ x → b ≤ |y| → |y| ≤ Real.pi →
      DifferentiableAt ℂ H ((x : ℂ) + y * Complex.I))
    (hi : ∀ y : ℝ, b ≤ |y| → |y| ≤ Real.pi →
      IntegrableOn (fun x : ℝ => H ((x : ℂ) + y * Complex.I)) (Ioi 0))
    (hp : ∀ x : ℝ, 0 ≤ x → H ((x : ℂ) + Real.pi * Complex.I) =
      H ((x : ℂ) + (-Real.pi : ℂ) * Complex.I))
    (hc : ContinuousOn (fun y : ℝ => H (y * Complex.I)) (Icc (-Real.pi) Real.pi))
    (hl : Tendsto (fun x : ℝ => ∫ y : ℝ in -Real.pi..-b, H ((x : ℂ) + y * Complex.I))
      atTop (𝓝 0))
    (hu : Tendsto (fun x : ℝ => ∫ y : ℝ in b..Real.pi, H ((x : ℂ) + y * Complex.I))
      atTop (𝓝 0)) :
    Complex.I * (∫ x : ℝ in Ioi 0, H ((x : ℂ) + (-b : ℂ) * Complex.I)) +
      (∫ y : ℝ in -b..b, H (y * Complex.I)) -
      Complex.I * (∫ x : ℝ in Ioi 0, H ((x : ℂ) + b * Complex.I)) =
      ∫ y : ℝ in -Real.pi..Real.pi, H (y * Complex.I) := by
  have hlo := strip_deformation H (-Real.pi) (-b) (neg_le_neg hbp.le)
    (fun x y hx hy => hd x y hx ((le_neg.mpr hy.2).trans (neg_le_abs y))
      (abs_le.mpr ⟨hy.1, hy.2.trans ((neg_le_self hb.le).trans hbp.le)⟩))
    (hi _ (by rw [abs_neg, abs_of_pos Real.pi_pos]; exact hbp.le)
      (by rw [abs_neg, abs_of_pos Real.pi_pos]))
    (hi _ (by rw [abs_neg, abs_of_pos hb]) (by rw [abs_neg, abs_of_pos hb]; exact hbp.le)) hl
  have hup := strip_deformation H b Real.pi hbp.le
    (fun x y hx hy => hd x y hx (hy.1.trans (le_abs_self y))
      (abs_le.mpr ⟨(neg_le_neg hbp.le).trans ((neg_le_self hb.le).trans hy.1), hy.2⟩))
    (hi _ (by rw [abs_of_pos hb]) (by rw [abs_of_pos hb]; exact hbp.le))
    (hi _ (by rw [abs_of_pos Real.pi_pos]; exact hbp.le)
      (by rw [abs_of_pos Real.pi_pos])) hu
  have hemp : (∫ x : ℝ in Ioi 0, H ((x : ℂ) + Real.pi * Complex.I)) =
      ∫ x : ℝ in Ioi 0, H ((x : ℂ) + (-Real.pi : ℂ) * Complex.I) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => hp x (le_of_lt hx))
  have hseg (p q : ℝ) (h₁ : -Real.pi ≤ p) (h₂ : p ≤ q) (h₃ : q ≤ Real.pi) :
      IntervalIntegrable (fun y : ℝ => H (y * Complex.I)) volume p q :=
    (hc.mono (Icc_subset_Icc h₁ h₃)).intervalIntegrable_of_Icc h₂
  have hlb := (neg_le_neg hbp.le).trans (neg_le_self hb.le)
  have hub := (neg_le_self hb.le).trans hbp.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hseg (-Real.pi) b le_rfl hlb hbp.le) (hseg b Real.pi hlb hbp.le le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hseg _ _ le_rfl (neg_le_neg hbp.le) hub)
    (hseg _ _ (neg_le_neg hbp.le) (neg_le_self hb.le) hbp.le)]
  simp only [Complex.ofReal_neg] at hlo
  rw [hlo, hup, hemp]
  ring

/-- Uniform decay on both horizontal bands suffices to discard the right edges. -/
theorem deform_decay (H : ℂ → ℂ) (b : ℝ) (hb : 0 < b) (hbp : b < Real.pi)
    (hd : ∀ x y : ℝ, 0 ≤ x → b ≤ |y| → |y| ≤ Real.pi →
      DifferentiableAt ℂ H ((x : ℂ) + y * Complex.I))
    (hi : ∀ y : ℝ, b ≤ |y| → |y| ≤ Real.pi →
      IntegrableOn (fun x : ℝ => H ((x : ℂ) + y * Complex.I)) (Ioi 0))
    (hp : ∀ x : ℝ, 0 ≤ x → H ((x : ℂ) + Real.pi * Complex.I) =
      H ((x : ℂ) + (-Real.pi : ℂ) * Complex.I))
    (hc : ContinuousOn (fun y : ℝ => H (y * Complex.I)) (Icc (-Real.pi) Real.pi))
    (hdecay : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      b ≤ |y| → |y| ≤ Real.pi → ‖H ((x : ℂ) + y * Complex.I)‖ ≤ ε) :
    Complex.I * (∫ x : ℝ in Ioi 0, H ((x : ℂ) + (-b : ℂ) * Complex.I)) +
      (∫ y : ℝ in -b..b, H (y * Complex.I)) -
      Complex.I * (∫ x : ℝ in Ioi 0, H ((x : ℂ) + b * Complex.I)) =
      ∫ y : ℝ in -Real.pi..Real.pi, H (y * Complex.I) := by
  have edge (a c : ℝ) (hac : a < c)
      (hs : ∀ y ∈ Icc a c, b ≤ |y| ∧ |y| ≤ Real.pi) :
      Tendsto (fun x : ℝ => ∫ y : ℝ in a..c, H ((x : ℂ) + y * Complex.I)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε he
    have hlen := sub_pos.mpr hac
    have hdlt := div_pos (half_pos he) hlen
    filter_upwards [hdecay _ hdlt] with x hx
    rw [dist_zero_right]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε / 2 / (c - a)) ?_) ?_
    · intro y hy
      rw [uIoc_of_le hac.le] at hy
      have hh := hs y ⟨hy.1.le, hy.2⟩
      exact hx y hh.1 hh.2
    · rw [abs_of_pos hlen, div_mul_cancel₀ _ hlen.ne']
      exact half_lt_self he
  apply deform H b hb hbp hd hi hp hc
  · apply edge _ _ (neg_lt_neg hbp)
    intro y hy
    exact ⟨(le_neg.mpr hy.2).trans (neg_le_abs y),
      abs_le.mpr ⟨hy.1, hy.2.trans ((neg_le_self hb.le).trans hbp.le)⟩⟩
  · apply edge _ _ hbp
    intro y hy
    exact ⟨hy.1.trans (le_abs_self y),
      abs_le.mpr ⟨(neg_le_neg hbp.le).trans ((neg_le_self hb.le).trans hy.1), hy.2⟩⟩

end HeatCheck
end


section
open MeasureTheory

namespace HeatCheck

/-- The growth and holomorphy required in the half-plane argument. -/
def Controlled (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f {s : ℂ | 1 < s.re} ∧
  ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖f s‖ ≤ C * Real.exp (2*Real.pi/3 * |s.im|)

theorem controlled_laplace (p q : ℝ → ℂ)
    (h : Measurable p ∧ Measurable q ∧
      (∀ t, 0 ≤ (p t).re) ∧ (∀ t, |(p t).im| ≤ 2*Real.pi/3) ∧
      (∀ b : ℝ, 1 < b → Integrable (fun t => ‖q t‖ * Real.exp (-b * (p t).re)))) :
    Controlled (fun s => ∫ t : ℝ, q t * Complex.exp (-s * p t)) := by
  obtain ⟨hp,hq,hr,hi,hb⟩ := h
  exact ⟨laplace_analytic p q hp hq hr hi hb, laplace_bound p q hp hq hr hi hb⟩

noncomputable def horizontal (F : ℂ → ℂ) (y : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Ioi 0, twist F s (x + y * Complex.I)

noncomputable def vertical (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  ∫ y : ℝ in -edge..edge, twist F s (y * Complex.I)

/-- The logarithmic Hankel integral divided by i. -/
noncomputable def contour (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.I * horizontal F (-edge) s + vertical F s - Complex.I * horizontal F edge s

theorem horizontal_controlled (F : ℂ → ℂ) (hf : StripData F) (y : ℝ)
    (hy : |y| = edge) : Controlled (horizontal F y) := by
  have hπ := hy.le.trans edge_lt.le
  obtain ⟨C,hC⟩ := hf.growth
  have h := controlled_laplace _ _ (ray_properties F y hy.le
    (strip_ray_cont F hf y hy.ge hπ) ⟨C, fun x hx => hC x y hx hy.ge hπ⟩)
  simp only [ray_transform] at h
  exact h

theorem vertical_controlled (F : ℂ → ℂ) (hf : StripData F) : Controlled (vertical F) := by
  have h := controlled_laplace _ _ (arc_bounds F edge edge_pos le_rfl
    (hf.arc.mono (Set.Icc_subset_Icc (neg_le_neg edge_lt.le) edge_lt.le)))
  simp only [arc_transform F edge edge_pos] at h
  exact h

theorem contour_controlled (F : ℂ → ℂ) (hf : StripData F) : Controlled (contour F) := by
  obtain ⟨hl,L,hL⟩ := horizontal_controlled F hf (-edge) (abs_of_neg (neg_neg_of_pos edge_pos) |>.trans (neg_neg edge))
  obtain ⟨hr,R,hR⟩ := horizontal_controlled F hf edge (abs_of_pos edge_pos)
  obtain ⟨hv,V,hV⟩ := vertical_controlled F hf
  constructor
  · intro z hz
    exact (((analyticAt_const.mul (hl z hz)).add (hv z hz)).sub
      (analyticAt_const.mul (hr z hz)))
  refine ⟨L+V+R,fun s hs => ?_⟩
  unfold contour
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul, add_mul, add_mul]
  exact add_le_add (add_le_add (hL s hs) (hV s hs)) (hR s hs)

/-- At integer orders the two outside rays cancel after contour deformation.
The remaining full circle extracts a single Taylor coefficient. -/
theorem contour_integer (F : ℂ → ℂ) (hf : StripData F)
    (p : FormalMultilinearSeries ℝ ℝ ℝ) (R : ℝ) (hR : 0 < R)
    (hs : Summable (fun j : ℕ => |p.coeff j| * R^j))
    (he : Set.EqOn (fun y : ℝ => F (y * Complex.I)) (logSeries p R)
      (Set.Icc (-Real.pi) Real.pi)) (n : ℕ) (hn : 2 ≤ n) :
    contour F n = (2 * Real.pi : ℂ) * ((p.coeff n : ℂ) * (-R : ℂ)^n) := by
  have hh := deform_decay (twist F n) edge edge_pos edge_lt (twist_diff F hf n)
    (twist_integrable F hf n hn) (twist_seam F hf n) (twist_arc F hf n)
    (twist_decay F hf n hn)
  unfold contour horizontal vertical
  rw [Complex.ofReal_neg, hh]
  rw [← logSeries_integral p R hR hs n]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (neg_le_self Real.pi_pos.le)] at hy
  unfold twist
  have ha : F (y * Complex.I) = logSeries p R y := he hy
  dsimp only
  rw [ha, mul_assoc (-(n : ℂ))]

theorem mellin_of_contour (F : ℂ → ℂ) (hf : StripData F)
    (p : FormalMultilinearSeries ℝ ℝ ℝ) (R : ℝ) (hR : 0 < R)
    (hrad : ENNReal.ofReal R < p.radius)
    (he : Set.EqOn (fun y : ℝ => F (y * Complex.I)) (logSeries p R)
      (Set.Icc (-Real.pi) Real.pi))
    (hz : ∀ k : ℕ, 0 < k → contour F (4/3 * (k : ℂ)) = 0) : MellinData p := by
  obtain ⟨ha,hc⟩ := contour_controlled F hf
  exact ⟨contour F, R, hR, ha, hc, hz, contour_integer F hf p R hR
    (summable_coeff_of_radius p R hR hrad) he⟩

end HeatCheck
end


section
namespace HeatCheck

/-- Logarithmic time parametrization with the positive axis as its seam. -/
noncomputable def logTime (R : ℝ) (z : ℂ) := (-R : ℂ) * Complex.exp z

theorem logTime_norm (R : ℝ) (hR : 0 < R) (x y : ℝ) :
    ‖logTime R (x + y * Complex.I)‖ = R * Real.exp x := by
  rw [logTime, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, Complex.norm_exp]
  simp

theorem logTime_re (R : ℝ) (hR : 0 < R) (x y : ℝ)
    (hy : edge ≤ |y|) (hπ : |y| ≤ Real.pi) :
    ‖logTime R (x + y * Complex.I)‖ ≤
      2 * (logTime R (x + y * Complex.I)).re := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi edge_pos.le hπ hy
  rw [Real.cos_abs, show edge = Real.pi - Real.pi / 3 by unfold edge; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hcos
  rw [logTime_norm R hR x y, logTime, Complex.mul_re, Complex.exp_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero,
    add_zero, zero_add, zero_mul, sub_zero]
  have h := mul_le_mul_of_nonneg_left hcos (mul_pos hR (Real.exp_pos x)).le
  linarith only [h]

theorem logTime_seam (R x : ℝ) :
    logTime R ((x:ℂ) + Real.pi * Complex.I) =
      logTime R ((x:ℂ) + (-Real.pi:ℂ) * Complex.I) := by
  unfold logTime
  rw [Complex.exp_add, Complex.exp_add, neg_mul (Real.pi:ℂ) Complex.I,
    Complex.exp_neg_pi_mul_I,
    Complex.exp_pi_mul_I]

end HeatCheck
end


section
open Filter
open scoped Topology

namespace HeatCheck

/-- The right half-plane extension agrees with the complexified Taylor expansion
on a half-disk around the origin. Agreement on a positive real interval suffices
by the identity theorem at an interior positive point. -/
theorem germ_complex (f : ℝ → ℝ) (p : FormalMultilinearSeries ℝ ℝ ℝ)
    (hf : HasFPowerSeriesWithinAt f p (Set.Ici 0) 0) (W : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ W {z : ℂ | 0 < z.re})
    (hw : ∀ t : ℝ, 0 < t → W t = (f t : ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R < p.radius ∧
      ∀ z : ℂ, ‖z‖ ≤ 2*R → 0 < z.re → W z = complexSeries p z := by
  obtain ⟨ρ, hρ⟩ := hf
  obtain ⟨r, _, hr, hrρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hρ.r_pos
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp hr
  let R := r / 3
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRr : R < r := by dsimp only [R]; linarith
  have hrad : ENNReal.ofReal r < p.radius := hrρ.trans_le hρ.r_le
  refine ⟨R, hR, lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr0).mpr hRr) hrad, ?_⟩
  let D := {z : ℂ | 0 < z.re} ∩ Metric.ball (0 : ℂ) r
  have hD : IsPreconnected D :=
    ((convex_halfSpace_re_gt 0).inter (convex_ball (0 : ℂ) r)).isPreconnected
  have haD : AnalyticOnNhd ℂ W D := ha.mono Set.inter_subset_left
  have hpD : AnalyticOnNhd ℂ (complexSeries p) D := by
    apply (complexSeries_analytic p).mono
    have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.eball 0 p.radius := by
      rw [← Metric.eball_ofReal]
      exact Metric.eball_subset_eball hrad.le
    exact Set.inter_subset_right.trans hsub
  have hmem : (R : ℂ) ∈ D := by
    refine ⟨hR, ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR] using hRr
  have htend : Tendsto Complex.ofReal (𝓝[≠] R) (𝓝[≠] (R : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun t ht => by simpa using ht)
  have heq : Set.EqOn W (complexSeries p) D := by
    apply haD.eqOn_of_preconnected_of_frequently_eq hpD hD hmem
    apply htend.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hR hRr)] with t ht
    exact (hw t ht.1).trans (complexSeries_agrees f p ρ hρ t ht.1.le
      (lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr0).mpr ht.2) hrρ)).symm
  intro z hz hpos
  apply heq
  refine ⟨hpos, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact hz.trans_lt (by dsimp only [R]; linarith)

/-- Extend to a small closed disk by using the Taylor expansion on the left.
On a neighborhood of the disk the two formulas agree wherever both apply. -/
theorem patch_complex (f : ℝ → ℝ) (p : FormalMultilinearSeries ℝ ℝ ℝ)
    (hf : HasFPowerSeriesWithinAt f p (Set.Ici 0) 0) (W : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ W {z : ℂ | 0 < z.re})
    (hw : ∀ t : ℝ, 0 < t → W t = (f t : ℂ)) :
    ∃ (V : ℂ → ℂ) (R : ℝ), 0 < R ∧ ENNReal.ofReal R < p.radius ∧
      (∀ z : ℂ, 0 < z.re → V z = W z) ∧
      (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ V z) ∧
      (∀ z : ℂ, ‖z‖ ≤ 2*R → V z = complexSeries p z) ∧
      (∀ z : ℂ, ‖z‖ ≤ 2*R → ContinuousAt V z) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖V z‖ ≤ C) := by
  obtain ⟨r, hr, hrp, he⟩ := germ_complex f p hf W ha hw
  let V (z : ℂ) := if 0 < z.re then W z else complexSeries p z
  let R := r / 3
  have hR : 0 < R := by dsimp only [R]; positivity
  have hsub : 2*R < r := by dsimp only [R]; linarith
  have hrad := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (show R ≤ r by linarith)) hrp
  have hw' (z : ℂ) (hz : 0 < z.re) : V z = W z := if_pos hz
  have he' (z : ℂ) (hz : ‖z‖ < r) : V z = complexSeries p z := by
    by_cases hx : 0 < z.re
    · exact (hw' z hx).trans (he z (by linarith) hx)
    · exact if_neg hx
  have hc (z : ℂ) (hz : ‖z‖ ≤ 2*R) : ContinuousAt V z := by
    have hzr := hz.trans_lt hsub
    have hmem : z ∈ Metric.eball (0 : ℂ) p.radius := by
      apply Metric.eball_subset_eball hrp.le
      rwa [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    apply ((complexSeries_analytic p z hmem).continuousAt).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hzr)]
      with w hw using he' w hw
  refine ⟨V, R, hR, hrad, hw', ?_, fun z hz => he' z (hz.trans_lt hsub), hc, ?_⟩
  · intro z hz
    apply (ha z hz).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)]
      with w hw using hw' w hw
  · have hcont : ContinuousOn V (Metric.closedBall (0 : ℂ) (2*R)) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact (hc z hz).continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
    exact (hC z (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left _ _)

end HeatCheck
end


section
open Filter Topology MeasureTheory

namespace HeatCheck

/-- A fixed complex frequency costs a constant on the vertical side and
gives exponential decay on the horizontal sides of the logarithmic contour. -/
private theorem twist_estimate (g : ℂ → ℂ) (s z : ℂ) (C : ℝ)
    (hz : |z.im| ≤ edge) (h : ‖g z‖ ≤ C * Real.exp z.re) :
    ‖twist g s z‖ ≤ C * Real.exp (edge * |s.im|) * Real.exp ((1 - s.re) * z.re) := by
  have h₁ : s.im * z.im ≤ edge * |s.im| := by
    apply (le_abs_self _).trans
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.exp_pos _)
  rw [twist, norm_mul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im]
  linarith only [h₁]

/-- The pointwise convergence hypothesis is needed only on the three sides. -/
theorem contour_limit (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (hf : ∀ n, StripData (F n))
    (_hg : StripData G) (hlim : ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ edge → (z.re = 0 ∨ |z.im| = edge) →
      Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    (hbound : ∃ C : ℝ, ∀ n : ℕ, ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ edge →
      (z.re = 0 ∨ |z.im| = edge) → ‖F n z‖ ≤ C * Real.exp z.re)
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun n => contour (F n) s) atTop (𝓝 (contour G s)) := by
  obtain ⟨C,hC⟩ := hbound
  let K := C * Real.exp (edge * |s.im|)
  have hhor (y : ℝ) (hy : |y| = edge) :
      Tendsto (fun n => horizontal (F n) y s) atTop (𝓝 (horizontal G y s)) := by
    have hπ := hy.le.trans edge_lt.le
    unfold horizontal
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ => K * Real.exp ((1 - s.re) * x)) ?_
      ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).const_mul K) ?_ ?_
    · intro n
      have hc : ContinuousOn (fun x : ℝ => twist (F n) s (x + y * Complex.I))
          (Set.Ioi 0) := by
        unfold twist
        exact ((strip_ray_cont _ (hf n) y hy.ge hπ).mono Set.Ioi_subset_Ici_self).mul
          (by fun_prop)
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · intro n
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
      have hr : ((x : ℂ) + y * Complex.I).re = x := by simp
      have hi : |((x : ℂ) + y * Complex.I).im| = edge := by simpa using hy
      have h := hC n _ (hr.symm ▸ (Set.mem_Ioi.mp hx).le) hi.le (Or.inr hi)
      simpa only [hr] using twist_estimate _ s _ C hi.le h
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
      have hr : 0 ≤ ((x : ℂ) + y * Complex.I).re := by simpa using (Set.mem_Ioi.mp hx).le
      have hi : |((x : ℂ) + y * Complex.I).im| = edge := by simpa using hy
      exact (hlim _ hr hi.le (Or.inr hi)).mul_const _
  have hver : Tendsto (fun n => vertical (F n) s) atTop (𝓝 (vertical G s)) := by
    simp only [vertical, intervalIntegral.integral_of_le (neg_le_self edge_pos.le)]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => K) ?_
      (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne) ?_ ?_
    · intro n
      exact ((twist_arc (F n) (hf n) s).mono
        (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc (neg_le_neg edge_lt.le) edge_lt.le))).aestronglyMeasurable
          measurableSet_Ioc
    · intro n
      refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_
      have hr : ((y : ℂ) * Complex.I).re = 0 := by simp
      have hi : |((y : ℂ) * Complex.I).im| ≤ edge := by
        simpa using (abs_le.mpr ⟨hy.1.le, hy.2⟩ : |y| ≤ edge)
      have h := hC n _ hr.ge hi (Or.inl hr)
      simpa only [hr, mul_zero, Real.exp_zero, mul_one] using twist_estimate _ s _ C hi h
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_
      have hr : ((y : ℂ) * Complex.I).re = 0 := by simp
      have hi : |((y : ℂ) * Complex.I).im| ≤ edge := by
        simpa using (abs_le.mpr ⟨hy.1.le, hy.2⟩ : |y| ≤ edge)
      exact (hlim _ hr.ge hi (Or.inl hr)).mul_const _
  have hneg : |(-edge)| = edge := by rw [abs_neg, abs_of_pos edge_pos]
  exact (((hhor (-edge) hneg).const_mul Complex.I).add hver).sub
    ((hhor edge (abs_of_pos edge_pos)).const_mul Complex.I)

end HeatCheck
end


section
open Filter Topology

namespace HeatCheck

/-- Size and regularity used on the logarithmic path. -/
structure PathData (V : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  diff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ V z
  arc : ∀ z : ℂ, ‖z‖ ≤ 2*R → ContinuousAt V z
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, R/2 ≤ z.re → ‖z‖ ≤ 2*z.re →
    ‖V z‖ ≤ C * (1 + ‖z‖)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖V z‖ ≤ C

noncomputable def lifted (V : ℂ → ℂ) (R t : ℝ) (z : ℂ) := V ((t : ℂ) + logTime R z)

theorem logTime_size (R : ℝ) (hR : 0 < R) (z : ℂ) :
    ‖logTime R z‖ = R * Real.exp z.re := by
  rw [logTime, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, Complex.norm_exp]

theorem logTime_sector (R : ℝ) (hR : 0 < R) (z : ℂ)
    (hx : 0 ≤ z.re) (hy : edge ≤ |z.im|) (hπ : |z.im| ≤ Real.pi)
    (t : ℝ) (ht : 0 ≤ t) :
    R/2 ≤ ((t : ℂ) + logTime R z).re ∧
    ‖(t : ℂ) + logTime R z‖ ≤ 2 * ((t : ℂ) + logTime R z).re := by
  have h := logTime_re R hR z.re z.im hy hπ
  rw [Complex.re_add_im] at h
  rw [Complex.add_re, Complex.ofReal_re]
  have he : R ≤ ‖logTime R z‖ := by
    rw [logTime_size R hR z]
    exact le_mul_of_one_le_right hR.le (Real.one_le_exp_iff.mpr hx)
  constructor
  · linarith
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    linarith

theorem logTime_circle (R : ℝ) (hR : 0 < R) (z : ℂ) (hz : z.re = 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ R) : ‖(t : ℂ) + logTime R z‖ ≤ 2*R := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, logTime_size R hR, hz, Real.exp_zero]
  linarith

theorem lift_growth (V : ℂ → ℂ) (R : ℝ) (hv : PathData V R) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ R → ∀ z : ℂ, 0 ≤ z.re →
     (z.re = 0 ∨ (edge ≤ |z.im| ∧ |z.im| ≤ Real.pi)) →
     ‖lifted V R t z‖ ≤ C * Real.exp z.re := by
  obtain ⟨A,hA,ha⟩ := hv.growth
  obtain ⟨B,hB,hb⟩ := hv.bound
  refine ⟨max B (A*(1+2*R)), fun t ht ht' z hx hz => ?_⟩
  unfold lifted
  rcases hz with h|h
  · rw [h, Real.exp_zero, mul_one]
    exact (hb _ (logTime_circle R hv.pos z h t ht ht')).trans (le_max_left _ _)
  obtain ⟨hr,hn⟩ := logTime_sector R hv.pos z hx h.1 h.2 t ht
  refine (ha _ hr hn).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  have hz' := norm_add_le (t : ℂ) (logTime R z)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, logTime_size R hv.pos] at hz'
  have he := Real.one_le_exp_iff.mpr hx
  nlinarith [mul_le_mul_of_nonneg_left he hv.pos.le]

theorem lifted_strip (V : ℂ → ℂ) (R : ℝ) (hv : PathData V R)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ R) : StripData (lifted V R t) := by
  have hr := hv.pos
  constructor
  · intro x y hx hy hπ
    have h := logTime_sector R hr (x + y*Complex.I) (by simpa using hx)
      (by simpa using hy) (by simpa using hπ) t ht
    have hc : Differentiable ℂ (fun z => (t : ℂ) + logTime R z) := by
      unfold logTime
      fun_prop
    exact (hv.diff _ ((half_pos hr).trans_le h.1)).comp (f := fun z => (t : ℂ) + logTime R z) _ (hc _)
  · obtain ⟨C,hC⟩ := lift_growth V R hv
    refine ⟨C,fun x y hx hy hπ => ?_⟩
    simpa using hC t ht ht' (x+y*Complex.I) (by simpa using hx)
      (.inr (by simpa using And.intro hy hπ))
  · intro x _
    unfold lifted
    rw [logTime_seam R x]
  · intro y _
    have hc : Continuous (fun y : ℝ => (t : ℂ) + logTime R (y * Complex.I)) := by
      unfold logTime
      fun_prop
    exact ((hv.arc _ (logTime_circle R hr (y * Complex.I) (by simp) t ht ht')).comp
      (f := fun y : ℝ => (t : ℂ) + logTime R (y * Complex.I)) hc.continuousAt).continuousWithinAt

theorem lifted_limit (V : ℂ → ℂ) (R : ℝ) (hv : PathData V R)
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (ht' : ∀ n, t n ≤ R)
    (hlim : Tendsto t atTop (𝓝 0)) (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun n => contour (lifted V R (t n)) s) atTop (𝓝 (contour (lifted V R 0) s)) := by
  have hr := hv.pos
  apply contour_limit (fun n => lifted V R (t n)) (lifted V R 0)
    (fun n => lifted_strip V R hv (t n) (ht n) (ht' n)) (lifted_strip V R hv 0 le_rfl hr.le)
    _ _ s hs
  · intro z hx _ hz
    have hc : ContinuousAt V (logTime R z) := by
      rcases hz with h|h
      · apply hv.arc
        rw [logTime_size R hr, h, Real.exp_zero]
        linarith
      · have hh := (logTime_sector R hr z hx h.ge (h.le.trans edge_lt.le) 0 le_rfl).1
        simp only [Complex.ofReal_zero, zero_add] at hh
        exact (hv.diff _ ((half_pos hr).trans_le hh)).continuousAt
    have h' := ((Complex.continuous_ofReal.tendsto 0).comp hlim).add_const (logTime R z)
    unfold lifted
    simp only [Complex.ofReal_zero, zero_add] at h' ⊢
    exact hc.tendsto.comp h'
  · obtain ⟨C,hC⟩ := lift_growth V R hv
    refine ⟨C,fun n z hx _ hz => hC _ (ht n) (ht' n) z hx ?_⟩
    exact hz.imp_right (fun h => ⟨h.ge,h.le.trans edge_lt.le⟩)

end HeatCheck
end


section
open Filter Topology

namespace HeatCheck

/-- Repeated spatial differentiation preserves regularity on the closed half-plane.
The spatial tangent line stays inside the domain even when the time coordinate is zero. -/
theorem spatial_regular (w : ℝ → ℝ → ℝ)
    (hw : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => w p.1 p.2) halfPlane) (k : ℕ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => iteratedDeriv k (w p.1) p.2) halfPlane := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hw
  | succ k ih =>
    have hu : UniqueDiffOn ℝ halfPlane := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
    have hd := (ih.fderivWithin (m := ⊤) hu le_top).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))
    apply hd.congr
    rintro ⟨t, x⟩ hx
    have hline : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
    have hstay : ∀ᶠ y in 𝓝 x, (t, y) ∈ halfPlane :=
      Eventually.of_forall fun y => ⟨hx.1, Set.mem_univ y⟩
    have h := (ih.differentiableOn (by simp) (t,x) hx).hasFDerivWithinAt
    rw [iteratedDeriv_succ]
    exact (h.comp_hasDerivAt_of_eq x hline hstay rfl).deriv

/-- The vanishing initial trace forces every spatial derivative at the center
to approach zero as the time shift decreases to zero. -/
theorem shift_derivs (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w) (k : ℕ) :
    Tendsto (fun t : ℝ => iteratedDeriv k (w t) 0) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousOn (fun t : ℝ => iteratedDeriv k (w t) 0) (Set.Ici 0) :=
    (spatial_regular w hw.regular k).continuousOn.comp (f := fun t : ℝ => (t, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, Set.mem_univ _⟩)
  have h := ((hcont 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self).tendsto
  have hz : w 0 = fun _ => 0 := funext hw.zero
  simpa only [hz, iteratedDeriv_fun_const_zero] using h

end HeatCheck
end


section
open Filter Set
open scoped Topology

namespace HeatCheck

/-- Two analytic extensions agreeing on a real ray agree on their common half-plane. -/
theorem extension_eq (f : ℝ → ℝ) (r s : ℝ) (F G : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F {z : ℂ | r < z.re})
    (hG : AnalyticOnNhd ℂ G {z : ℂ | s < z.re})
    (hf : ∀ t : ℝ, r < t → F t = (f t : ℂ))
    (hg : ∀ t : ℝ, s < t → G t = (f t : ℂ)) :
    EqOn F G {z : ℂ | max r s < z.re} := by
  let t : ℝ := max r s + 1
  have ht : max r s < t := lt_add_one _
  have hlim : Tendsto Complex.ofReal (𝓝[>] t) (𝓝[≠] (t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun h => (show t < u from hu).ne' (Complex.ofReal_injective h)
  refine (hF.mono (show {z : ℂ | max r s < z.re} ⊆ {z : ℂ | r < z.re}
    from fun _ hz => (le_max_left r s).trans_lt hz)).eqOn_of_preconnected_of_frequently_eq
    (hG.mono (show {z : ℂ | max r s < z.re} ⊆ {z : ℂ | s < z.re}
      from fun _ hz => (le_max_right r s).trans_lt hz)) (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := (t : ℂ)) ht ?_
  apply hlim.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨hr, hs⟩ := max_lt_iff.mp (ht.trans (show t < u from hu))
  exact (hf u hr).trans (hg u hs).symm

/-- Patch extensions from arbitrarily early anchor times, retaining the growth
bound on every truncated sector. -/
theorem glue_scalar (f : ℝ → ℝ)
    (hr : ∀ ε : ℝ, 0 < ε → ∃ (r : ℝ) (W : ℂ → ℂ), 0 < r ∧ r < ε ∧
      AnalyticOnNhd ℂ W {z : ℂ | r < z.re} ∧ (∀ t : ℝ, r < t → W t = (f t : ℂ)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 4*r ≤ z.re → ‖z‖ ≤ 2*z.re → ‖W z‖ ≤ C*(1+‖z‖))) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W {z : ℂ | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → W t = (f t : ℂ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ε ≤ z.re → ‖z‖ ≤ 2*z.re →
        ‖W z‖ ≤ C*(1+‖z‖) := by
  choose r G hpos hlt hG hg hbound using hr
  let W : ℂ → ℂ := fun z => if h : 0 < z.re then G z.re h z else 0
  have heq (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : r ε hε < z.re) : W z = G ε hε z := by
    have hz' := (hpos ε hε).trans hz
    dsimp only [W]
    rw [dif_pos hz']
    exact extension_eq f _ _ _ _ (hG z.re hz') (hG ε hε) (hg z.re hz') (hg ε hε)
      (show z ∈ {w : ℂ | max (r z.re hz') (r ε hε) < w.re} from
        max_lt_iff.mpr ⟨hlt z.re hz', hz⟩)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro z hz
    have h := hlt z.re hz
    apply (hG z.re hz z h).congr
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds h)] with w hw
    exact (heq z.re hz w hw).symm
  · intro t ht
    exact (heq t ht t (hlt t ht)).trans (hg t ht t (hlt t ht))
  · intro ε hε
    have he : 0 < ε / 4 := by linarith
    obtain ⟨C, hC, hc⟩ := hbound _ he
    refine ⟨C, hC, ?_⟩
    intro z hz hs
    have h := hlt _ he
    rw [heq _ he z (by linarith)]
    exact hc z (by linarith) hs

end HeatCheck
end


section
open Filter Topology MeasureTheory

namespace HeatCheck

/-- Local propagation. Obtain holomorphic propagation on a
weighted-bounded time interval, in the normalization of the project. -/
def LocalPropagation : Prop :=
  ∀ w : ℝ → ℝ → ℝ, EvenData (3/2) w →
  ∀ r b C : ℝ, 0 < r → r < b → 0 ≤ C →
    (∀ t ∈ Set.Icc r b, (∫ x : ℝ, ‖w t x / (1 + |x|) ^ (1 + (3/2:ℝ))‖) ≤ C) →
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W {z : ℂ | r < z.re} ∧
      (∀ t : ℝ, t ∈ Set.Ioo r b → W t = (w t 0 : ℂ)) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 4*r ≤ z.re → ‖z‖ ≤ 2*z.re →
        ‖W z‖ ≤ A * (1+‖z‖)

/-- Shifted moment identity. A shifted contour moment equals a fixed
multiple, independent of t, of the spatial derivative at that time. -/
def ShiftedMomentIdentity : Prop :=
  ∀ (w : ℝ → ℝ → ℝ), EvenData (3/2) w →
  ∀ (V : ℂ → ℂ) (R : ℝ), PathData V R →
    (∀ t : ℝ, 0 < t → V t = (w t 0 : ℂ)) →
    (∀ z : ℂ, ‖z‖ < 2*R → DifferentiableAt ℂ V z) →
    ∀ k : ℕ, 0 < k → ∃ c : ℂ, ∀ t : ℝ, 0 < t → t < R →
      contour (lifted V R t) (4/3 * (k : ℂ)) = c * ((iteratedDeriv (2*k) (w t) 0 : ℝ) : ℂ)

theorem propagate_to_ray (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w)
    (r b : ℝ) (hr : 0 < r) (hb : r < b)
    (W : ℂ → ℂ) (ha : AnalyticOnNhd ℂ W {z : ℂ | r < z.re})
    (he : ∀ t : ℝ, t ∈ Set.Ioo r b → W t = (w t 0 : ℂ)) :
    ∀ t : ℝ, r < t → W t = (w t 0 : ℂ) := by
  have hf : AnalyticOnNhd ℝ (fun t : ℝ => W t) (Set.Ioi r) := by
    intro t ht
    exact ((ha t ht).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt t)
  have hg : AnalyticOnNhd ℝ (fun t : ℝ => (w t 0 : ℂ)) (Set.Ioi r) := by
    intro t ht
    have h := (time_analytic w hw.regular 0).analyticAt (Ici_mem_nhds (hr.trans ht))
    exact (Complex.ofRealCLM.analyticAt _).comp h
  obtain ⟨a,hra,hab⟩ := exists_between hb
  have heq : (fun t : ℝ => W t) =ᶠ[𝓝 a] (fun t : ℝ => (w t 0 : ℂ)) := by
    filter_upwards [Ioo_mem_nhds hra hab] with t ht using he t ht
  exact fun t ht => hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioi
    (show a ∈ Set.Ioi r from hra) heq ht

theorem global_extension (h : LocalPropagation) (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W {z : ℂ | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → W t = (w t 0 : ℂ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ε ≤ z.re → ‖z‖ ≤ 2*z.re →
        ‖W z‖ ≤ C*(1+‖z‖) := by
  apply glue_scalar (fun t => w t 0)
  intro ε hε
  obtain ⟨r,b,C,hr,hb,hbε,hC,hi⟩ := hw.intervals ε hε
  obtain ⟨W,ha,he,hg⟩ := h w hw r b C hr hb hC hi
  exact ⟨r,W,hr,hb.trans hbε,ha,propagate_to_ray w hw r b hr hb W ha he,hg⟩

theorem contour_zeros (hm : ShiftedMomentIdentity) (w : ℝ → ℝ → ℝ)
    (hw : EvenData (3/2) w) (V : ℂ → ℂ) (R : ℝ) (hv : PathData V R)
    (htime : ∀ t : ℝ, 0 < t → V t = (w t 0 : ℂ))
    (hd : ∀ z : ℂ, ‖z‖ < 2*R → DifferentiableAt ℂ V z)
    (k : ℕ) (hk : 0 < k) :
    contour (lifted V R 0) (4/3 * (k : ℂ)) = 0 := by
  obtain ⟨c,hc⟩ := hm w hw V R hv htime hd k hk
  obtain ⟨t,_,ht,hl⟩ := exists_seq_strictAnti_tendsto' hv.pos
  have hsr : 1 < (4/3 * (k : ℂ)).re := by
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    simp [Complex.mul_re]
    linarith
  have hu := lifted_limit V R hv t (fun n => (ht n).1.le) (fun n => (ht n).2.le)
    hl _ hsr
  have hr : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall (fun n => (ht n).1)⟩
  have hs := (shift_derivs w hw (2*k)).comp hr
  have hzero : Tendsto (fun n => contour (lifted V R (t n)) (4/3 * (k : ℂ))) atTop (𝓝 0) := by
    have h' := ((Complex.continuous_ofReal.tendsto 0).comp hs).const_mul c
    simp only [Complex.ofReal_zero, mul_zero] at h'
    exact h'.congr' (Eventually.of_forall fun n => (hc (t n) (ht n).1 (ht n).2).symm)
  exact tendsto_nhds_unique hu hzero

theorem bridge_from_pde (hl : LocalPropagation) (hm : ShiftedMomentIdentity) :
    TransformBridge := by
  intro w hw p hp
  obtain ⟨W,ha,he,hg⟩ := global_extension hl w hw
  obtain ⟨V,r,hr,hrad,hvw,hd,heq,hc,hb⟩ := patch_complex (fun t => w t 0) p hp W ha he
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have h2 : 2 * R = r := by unfold R; ring
  have hrad' := (ENNReal.ofReal_le_ofReal (half_le_self hr.le)).trans_lt hrad
  obtain ⟨A,hA,hbound⟩ := hg (R/2) (half_pos hR)
  have hv : PathData V R := by
    refine ⟨hR,hd,fun z hz => hc z (by linarith), ⟨A,hA,?_⟩,?_⟩
    · intro z hz hz'
      rw [hvw z ((half_pos hR).trans_le hz)]
      exact hbound z hz hz'
    · obtain ⟨C,hC,hC'⟩ := hb
      exact ⟨C,hC,fun z hz => hC' z (by linarith)⟩
  have ht : ∀ t : ℝ, 0 < t → V t = (w t 0 : ℂ) :=
    fun t h => (hvw t h).trans (he t h)
  have hd' (z : ℂ) (hz : ‖z‖ < 2*R) : DifferentiableAt ℂ V z := by
    rw [h2] at hz
    have hmem : z ∈ Metric.eball (0 : ℂ) p.radius := by
      apply Metric.eball_subset_eball hrad.le
      rwa [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    apply (complexSeries_analytic p z hmem).differentiableAt.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)]
      with u hu
    exact heq u ((show ‖u‖ < r from hu).le.trans (by linarith))
  refine mellin_of_contour (lifted V R 0) (lifted_strip V R hv 0 le_rfl hR.le)
    p R hR hrad' ?_ (contour_zeros hm w hw V R hv ht hd')
  intro y _
  dsimp only [lifted]
  rw [Complex.ofReal_zero, zero_add, heq, logSeries_eq_complexSeries]
  · rfl
  · rw [logTime_size R hR, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
    linarith

/-- Combine the two analytic ingredients, proved in the sections below. -/
theorem disproof_if_pde (hl : LocalPropagation) (hm : ShiftedMomentIdentity) : ¬ Claim :=
  conditional_result (bridge_from_pde hl hm)

end HeatCheck
end

section
open MeasureTheory
namespace HeatCheck
noncomputable section

abbrev alpha : ℝ := 3/2
def den (x : ℝ) : ℝ := (1 + |x|) ^ (1 + alpha)
def freq (c ξ : ℝ) := c * |ξ| ^ alpha
def wave (x ξ : ℝ) : ℂ := Complex.exp ((x : ℂ)*ξ*Complex.I)
def damp (c : ℝ) (z : ℂ) (ξ : ℝ) : ℂ := Complex.exp (-z * (freq c ξ : ℂ))
def K (c : ℝ) (z : ℂ) (x : ℝ) : ℂ := ∫ ξ : ℝ, wave x ξ * damp c z ξ
def Kt (c : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, -((freq c ξ : ℂ)) * (wave x ξ * damp c z ξ)
def ker (f : ℝ → ℂ) (x h : ℝ) : ℂ :=
  (2 * f x - f (x+h) - f (x-h)) / ((|h| ^ (1+alpha) : ℝ) : ℂ)
def cHeat : ℝ := ∫ h : ℝ, (2 - 2 * Real.cos h) / |h| ^ (1 + alpha)

end
end HeatCheck
end

section
open Filter Topology MeasureTheory Set
open scoped ContDiff
namespace HeatCheck

theorem den_pos (x : ℝ) : 0 < den x := by unfold den; positivity

theorem den_neg (x : ℝ) : den (-x) = den x := by simp [den]

theorem den_mono {x y : ℝ} (h : |x| ≤ |y|) : den x ≤ den y :=
  Real.rpow_le_rpow (by positivity) (by gcongr) (by unfold alpha; norm_num)

theorem den_add (x y : ℝ) : den (x + y) ≤ den x * den y := by
  unfold den
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by unfold alpha; norm_num)
  nlinarith [abs_add_le x y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem inv_den_shift (x y : ℝ) : 1 / den (y+x) ≤ den x / den y := by
  rw [div_le_div_iff₀ (den_pos _) (den_pos _), one_mul, mul_comm]
  simpa [den_neg] using den_add (y+x) (-x)

def GoodSlice (q : ℝ → ℝ) : Prop := Continuous q ∧ Integrable (fun y => q y / den y)

theorem even_good (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w) (r : ℝ) (hr : 0 < r) :
    GoodSlice (w r) := ⟨continuous_slice w hw.regular r hr, hw.slices r hr⟩

def SectorBound (c : ℝ) : Prop :=
  ∀ (M δ : ℝ), 1 ≤ M → 0 < δ → ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, δ ≤ z.re → ‖z‖ ≤ M*z.re → ∀ y : ℝ,
    ‖iteratedDeriv n (K c z) y‖ ≤ C * (1 + ‖z‖) / den y

def EdgeBound (c : ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ M*z.re → ∀ y : ℝ, y ≠ 0 →
    ‖K c z y‖ ≤ C * ‖z‖ / |y| ^ (1+alpha)

def SmoothKernel (c : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.re → ContDiff ℝ ∞ (K c z)

noncomputable def convK (c : ℝ) (q : ℝ → ℝ) (z : ℂ) (x : ℝ) :=
  ∫ y : ℝ, (q y : ℂ) * K c z (y + x)

noncomputable def mass : ℂ := (2 * Real.pi : ℂ)

theorem mass_ne : mass ≠ 0 := by simp [mass, Real.pi_ne_zero]

def ApproxIdentity (c : ℝ) : Prop :=
  ∀ q : ℝ → ℝ, GoodSlice q → ∀ x : ℝ,
    Tendsto (fun t : ℝ => convK c q t x) (𝓝[>] 0) (𝓝 (mass * (q (-x) : ℂ)))

end HeatCheck
end

section
open MeasureTheory Set
namespace HeatCheck

/-- All nonnegative spatial or time frequency powers can be absorbed by the damped weight. -/
theorem exp_weight (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    Integrable (fun ξ : ℝ => |ξ| ^ b * Real.exp (-a * |ξ| ^ alpha)) := by
  have hp : IntegrableOn (fun ξ : ℝ => |ξ| ^ b * Real.exp (-a * |ξ| ^ alpha)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := b) (p := alpha)
      (by linarith) (by unfold alpha; norm_num) ha).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp only [abs_of_pos (mem_Ioi.mp hx)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using hp

end HeatCheck
end

section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace HeatCheck

theorem fourier_wave_norm (x ξ : ℝ) : ‖wave x ξ‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem fourier_damp_norm (c : ℝ) (z : ℂ) (ξ : ℝ) :
    ‖damp c z ξ‖ = Real.exp (-(z.re * c) * |ξ| ^ alpha) := by
  rw [damp, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  unfold freq
  congr 1
  ring

theorem fourier_freq_cont (c : ℝ) : Continuous (freq c) := by
  exact continuous_const.mul (continuous_abs.rpow_const fun _ =>
    Or.inr (by unfold alpha; norm_num))

theorem fourier_meas (c : ℝ) (z : ℂ) (x : ℝ) :
    Continuous (fun ξ => wave x ξ * damp c z ξ) := by
  have hf := fourier_freq_cont c
  unfold wave damp
  fun_prop

private theorem fourier_dom (c : ℝ) (hc : 0 < c) (z : ℂ) (δ : ℝ) (hz : δ ≤ z.re)
    (x ξ : ℝ) (m : ℝ → ℂ) (C b : ℝ) (hm : ∀ u : ℝ, ‖m u‖ = C * |u| ^ b) :
    ‖m ξ * (wave x ξ * damp c z ξ)‖ ≤
      C * (|ξ| ^ b * Real.exp (-(δ * c) * |ξ| ^ alpha)) := by
  rw [norm_mul, norm_mul, fourier_wave_norm, one_mul, fourier_damp_norm, ← mul_assoc,
    ← hm ξ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_right hz hc.le)) (Real.rpow_nonneg (abs_nonneg _) _)))
      (norm_nonneg _)

private theorem fourier_int (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re)
    (x : ℝ) (m : ℝ → ℂ) (C b : ℝ) (hb : 0 ≤ b) (hm : ∀ u : ℝ, ‖m u‖ = C * |u| ^ b)
    (hm' : Continuous m) :
    Integrable (fun ξ => m ξ * (wave x ξ * damp c z ξ)) :=
  ((exp_weight (z.re * c) b (mul_pos hz hc) hb).const_mul C).mono'
    (hm'.mul (fourier_meas c z x)).aestronglyMeasurable
    (ae_of_all _ fun ξ => fourier_dom c hc z z.re le_rfl x ξ m C b hm)

private theorem fourier_cont (c : ℝ) (hc : 0 < c)
    (m : ℝ → ℂ) (C b : ℝ) (hb : 0 ≤ b) (hm : ∀ u : ℝ, ‖m u‖ = C * |u| ^ b)
    (hm' : Continuous m) :
    ContinuousOn (fun p : ℂ × ℝ => ∫ ξ, m ξ * (wave p.2 ξ * damp c p.1 ξ))
      {p : ℂ × ℝ | 0 < p.1.re} := by
  intro p hp
  change 0 < p.1.re at hp
  obtain ⟨δ,hδ,hpδ⟩ := exists_between hp
  have hm0 (u : ℂ × ℝ) : AEStronglyMeasurable
      (fun ξ => m ξ * (wave u.2 ξ * damp c u.1 ξ)) volume :=
    (hm'.mul (fourier_meas c u.1 u.2)).aestronglyMeasurable
  refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated
    (F := fun u : ℂ × ℝ => fun ξ => m ξ * (wave u.2 ξ * damp c u.1 ξ))
    (Eventually.of_forall hm0) ?_ ((exp_weight (δ*c) b (mul_pos hδ hc) hb).const_mul C) ?_)
  · have ho : ∀ᶠ u : ℂ × ℝ in 𝓝 p, δ < u.1.re :=
      (Complex.continuous_re.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hpδ)
    exact ho.mono fun u hu => ae_of_all _ fun ξ => fourier_dom c hc u.1 δ hu.le u.2 ξ m C b hm
  · refine ae_of_all _ fun ξ => ?_
    unfold wave damp
    fun_prop

theorem K_integrand (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re) (x : ℝ) :
    Integrable (fun ξ => wave x ξ * damp c z ξ) := by
  simpa only [one_mul] using fourier_int c hc z hz x (fun _ => 1) 1 0 le_rfl
    (by simp) continuous_const

theorem K_cont (c : ℝ) (hc : 0 < c) :
    ContinuousOn (fun p : ℂ × ℝ => K c p.1 p.2) {p : ℂ × ℝ | 0 < p.1.re} := by
  simpa only [one_mul, K] using fourier_cont c hc (fun _ => 1) 1 0 le_rfl
    (by simp) continuous_const

private theorem fourier_freq_norm (c : ℝ) (hc : 0 < c) (ξ : ℝ) :
    ‖-((freq c ξ : ℂ))‖ = c * |ξ| ^ alpha := by
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, freq, abs_of_nonneg (by positivity)]

theorem Kt_integrand (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re) (x : ℝ) :
    Integrable (fun ξ => -((freq c ξ : ℂ)) * (wave x ξ * damp c z ξ)) :=
  fourier_int c hc z hz x (fun ξ => -((freq c ξ : ℂ))) c alpha
    (by unfold alpha; norm_num) (fourier_freq_norm c hc)
    (Complex.continuous_ofReal.comp (fourier_freq_cont c)).neg

theorem Kt_cont (c : ℝ) (hc : 0 < c) :
    ContinuousOn (fun p : ℂ × ℝ => Kt c p.1 p.2) {p : ℂ × ℝ | 0 < p.1.re} :=
  fourier_cont c hc (fun ξ => -((freq c ξ : ℂ))) c alpha
    (by unfold alpha; norm_num) (fourier_freq_norm c hc)
    (Complex.continuous_ofReal.comp (fourier_freq_cont c)).neg

theorem K_deriv (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re) (x : ℝ) :
    HasDerivAt (fun s : ℂ => K c s x) (Kt c z x) z := by
  obtain ⟨δ,hδ,hzδ⟩ := exists_between hz
  have hU : {s : ℂ | δ < s.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzδ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ξ => wave x ξ * damp c s ξ)
    (F' := fun s ξ => -((freq c ξ : ℂ)) * (wave x ξ * damp c s ξ))
    hU (Eventually.of_forall fun s => (fourier_meas c s x).aestronglyMeasurable)
    (K_integrand c hc z hz x) (Kt_integrand c hc z hz x).aestronglyMeasurable ?_
    ((exp_weight (δ*c) alpha (mul_pos hδ hc) (by unfold alpha; norm_num)).const_mul c) ?_).2
  · exact ae_of_all _ fun ξ s hs => fourier_dom c hc s δ (le_of_lt hs) x ξ
      (fun u => -((freq c u : ℂ))) c alpha (fourier_freq_norm c hc)
  · refine ae_of_all _ fun ξ s _ => ?_
    convert! (((hasDerivAt_id' s).neg.mul_const (freq c ξ : ℂ)).cexp).const_mul
      (wave x ξ) using 1
    unfold damp
    simp only [Pi.neg_apply]
    ring


private theorem fourier_moment_norm (n : ℕ) (ξ : ℝ) :
    ‖((ξ : ℂ) * Complex.I)^n‖ = 1 * |ξ| ^ (n : ℝ) := by
  rw [norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_natCast, one_mul]

theorem K_iter_integrand (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re) (n : ℕ) (x : ℝ) :
    Integrable (fun ξ : ℝ => ((ξ : ℂ) * Complex.I)^n * (wave x ξ * damp c z ξ)) :=
  fourier_int c hc z hz x (fun ξ => ((ξ : ℂ) * Complex.I)^n) 1 n
    (Nat.cast_nonneg n) (fourier_moment_norm n) (by fun_prop)

private theorem fourier_next (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ ξ : ℝ, ((ξ : ℂ) * Complex.I)^n * (wave u ξ * damp c z ξ))
      (∫ ξ : ℝ, ((ξ : ℂ) * Complex.I)^(n+1) * (wave x ξ * damp c z ξ)) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (u ξ : ℝ) => ((ξ : ℂ) * Complex.I)^n * (wave u ξ * damp c z ξ))
    (F' := fun (u ξ : ℝ) => ((ξ : ℂ) * Complex.I)^(n+1) * (wave u ξ * damp c z ξ))
    (show Set.univ ∈ 𝓝 x from Filter.univ_mem)
    (Eventually.of_forall fun u => (K_iter_integrand c hc z hz n u).aestronglyMeasurable)
    (K_iter_integrand c hc z hz n x) (K_iter_integrand c hc z hz (n+1) x).aestronglyMeasurable ?_
    ((exp_weight (z.re*c) ((n+1 : ℕ) : ℝ) (mul_pos hz hc) (Nat.cast_nonneg _)).const_mul 1) ?_).2
  · exact ae_of_all _ fun ξ u _ => fourier_dom c hc z z.re le_rfl u ξ
      (fun v => ((v : ℂ) * Complex.I)^(n+1)) 1 _ (fourier_moment_norm (n+1))
  · refine ae_of_all _ fun ξ u _ => ?_
    have ho : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := by
      simpa using (hasDerivAt_id' u).ofReal_comp
    convert! ((((ho.mul_const (ξ : ℂ)).mul_const Complex.I).cexp).mul_const
      (damp c z ξ)).const_mul (((ξ : ℂ) * Complex.I)^n) using 1
    unfold wave
    rw [pow_succ]
    ring

theorem K_iter (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (K c z) x =
      ∫ ξ : ℝ, ((ξ : ℂ) * Complex.I)^n * (wave x ξ * damp c z ξ) := by
  induction n generalizing x with
  | zero => simp [K]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (fourier_next c hc z hz n x).deriv

theorem K_smooth (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re) :
    ContDiff ℝ ∞ (K c z) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _ x
  rw [funext (K_iter c hc z hz n)]
  exact (fourier_next c hc z hz n x).differentiableAt

theorem K_iter_cont (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ContinuousOn (fun p : ℂ × ℝ => iteratedDeriv n (K c p.1) p.2)
      {p : ℂ × ℝ | 0 < p.1.re} := by
  exact (fourier_cont c hc (fun ξ => ((ξ : ℂ) * Complex.I)^n) 1 n
    (Nat.cast_nonneg n) (fourier_moment_norm n) (by fun_prop)).congr
      (fun p hp => K_iter c hc p.1 hp n p.2)

theorem K_iter_bound (c : ℝ) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, δ ≤ z.re → ∀ x : ℝ, ‖iteratedDeriv n (K c z) x‖ ≤ C := by
  let B := fun ξ : ℝ => (1 : ℝ) * (|ξ| ^ (n : ℝ) * Real.exp (-(δ*c)*|ξ|^alpha))
  have hi : Integrable B := (exp_weight (δ*c) n (mul_pos hδ hc) (Nat.cast_nonneg _)).const_mul 1
  refine ⟨∫ ξ, B ξ, fun z hz x => ?_⟩
  rw [K_iter c hc z (hδ.trans_le hz)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (K_iter_integrand c hc z (hδ.trans_le hz) n x).norm hi ?_)
  exact fun ξ => fourier_dom c hc z δ hz x ξ (fun u => ((u : ℂ) * Complex.I)^n)
    1 n (fourier_moment_norm n)

theorem K_bound (c : ℝ) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ z : ℂ, δ ≤ z.re → ∀ x : ℝ, ‖K c z x‖ ≤ C := by
  simpa only [iteratedDeriv_zero] using K_iter_bound c hc δ hδ 0

end HeatCheck
end

section
open Filter Topology MeasureTheory Set
open scoped ContDiff
namespace HeatCheck

theorem den_mul_shift (x y A : ℝ) (hA : 0 ≤ A) :
    A / den (y+x) ≤ A * den x / den y := by
  simpa only [← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left (inv_den_shift x y) hA

theorem prod_den_bound (r y A : ℝ) (z : ℂ) (h : ‖z‖ ≤ A / den y) :
    ‖(r : ℂ) * z‖ ≤ ‖r / den y‖ * A := by
  rw [norm_mul, Complex.norm_real, norm_div, Real.norm_eq_abs (den y), abs_of_pos (den_pos y)]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  ring

theorem conv_iter (c : ℝ) (hc : 0 < c) (hB : SectorBound c) (q : ℝ → ℝ) (hq : GoodSlice q)
    (z : ℂ) (hz : 0 < z.re) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (convK c q z) x =
      ∫ y : ℝ, (q y : ℂ) * iteratedDeriv n (K c z) (y+x) := by
  let F := fun (k : ℕ) (u y : ℝ) => (q y : ℂ) * iteratedDeriv k (K c z) (y+u)
  have hsm := K_smooth c hc z hz
  have hm (k : ℕ) (u : ℝ) : AEStronglyMeasurable (F k u) volume :=
    ((Complex.continuous_ofReal.comp hq.1).mul ((hsm.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).comp
      (continuous_id'.add continuous_const))).aestronglyMeasurable
  have hb (x : ℝ) (k : ℕ) : ∃ A : ℝ, ∀ y : ℝ, ∀ u ∈ Metric.ball x 1, ‖F k u y‖ ≤ ‖q y / den y‖ * A := by
    obtain ⟨C,hC,h⟩ := hB (‖z‖/z.re) z.re
      ((one_le_div hz).mpr (Complex.re_le_norm z)) hz k
    refine ⟨C*(1+‖z‖)*den (|x|+1), fun y u hu => prod_den_bound _ _ _ _ ?_⟩
    have hu' : |u| ≤ |x| + 1 := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hu)
    refine (h z le_rfl (div_mul_cancel₀ ‖z‖ hz.ne').symm.le (y+u)).trans ?_
    refine (den_mul_shift u y _ (by positivity)).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (den_mono (hu'.trans (le_abs_self _))) (by positivity))
      (den_pos _).le
  induction n generalizing x with
  | zero => simp [convK]
  | succ n ih =>
    obtain ⟨A,hA⟩ := hb x n
    obtain ⟨B,hB'⟩ := hb x (n+1)
    have hi : Integrable (F n x) := (hq.2.norm.mul_const A).mono' (hm n x)
      (ae_of_all _ fun y => hA y x (Metric.mem_ball_self (by norm_num)))
    have hd (y u : ℝ) : HasDerivAt (fun v => F n v y) (F (n+1) u y) u := by
      have d := (hsm.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) (y+u)).hasDerivAt
      have d' := (d.scomp u ((hasDerivAt_id' u).const_add y)).const_mul (q y : ℂ)
      simpa only [F, iteratedDeriv_succ, Function.comp_def, one_smul] using d'
    have hd' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F n) (F' := F (n+1)) (bound := fun y => ‖q y / den y‖ * B)
      (Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 1))
      (Eventually.of_forall (hm n)) hi (hm (n+1) x) (ae_of_all _ hB')
      (hq.2.norm.mul_const B) (ae_of_all _ fun y u _ => hd y u)).2
    rw [iteratedDeriv_succ, funext ih]
    exact hd'.deriv

end HeatCheck
end

section
open Metric
namespace HeatCheck

/-- On a compact range of complex times away from the imaginary axis, the
sector estimate gives a uniform weighted spatial derivative bound. -/
theorem uniform_spatial (c : ℝ) (hB : SectorBound c) (δ B : ℝ) (hδ : 0 < δ)
    (hBδ : δ ≤ B) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, δ ≤ z.re → ‖z‖ ≤ B → ∀ y : ℝ,
      ‖iteratedDeriv n (K c z) y‖ ≤ A / den y := by
  have hp : 0 < B := hδ.trans_le hBδ
  obtain ⟨C, hC, he⟩ := hB (B / δ) δ ((one_le_div hδ).mpr hBδ) hδ n
  refine ⟨C * (1+B), by positivity, ?_⟩
  intro z hzr hzn y
  have hsec : ‖z‖ ≤ B / δ * z.re := by
    refine hzn.trans ?_
    calc
      B = B / δ * δ := (div_mul_cancel₀ B hδ.ne').symm
      _ ≤ B / δ * z.re := mul_le_mul_of_nonneg_left hzr (by positivity)
  exact (he z hzr hsec y).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hzn _) hC.le) (den_pos y).le)

/-- The time derivative obeys the same spatial decay, by Cauchy's estimate
on the circle of radius δ/2 around each time z. -/
theorem uniform_bounds (c : ℝ) (hc : 0 < c) (hB : SectorBound c) (δ B : ℝ)
    (hδ : 0 < δ) (hBδ : δ ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, δ ≤ z.re → ‖z‖ ≤ B → ∀ y : ℝ,
      ‖K c z y‖ ≤ A / den y ∧ ‖deriv (K c z) y‖ ≤ A / den y ∧
      ‖deriv (deriv (K c z)) y‖ ≤ A / den y ∧ ‖Kt c z y‖ ≤ A / den y := by
  have hhalf := half_pos hδ
  obtain ⟨C₀, h₀, g₀⟩ := uniform_spatial c hB (δ/2) (B+δ/2) hhalf (by linarith) 0
  obtain ⟨C₁, h₁, g₁⟩ := uniform_spatial c hB δ B hδ hBδ 1
  obtain ⟨C₂, h₂, g₂⟩ := uniform_spatial c hB δ B hδ hBδ 2
  simp only [iteratedDeriv_zero] at g₀
  simp only [iteratedDeriv_one] at g₁
  rw [show (2:ℕ) = 1+1 by rfl] at g₂
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at g₂
  have h₃ := div_pos h₀ hhalf
  refine ⟨C₀+C₁+C₂+C₀/(δ/2), by positivity, ?_⟩
  intro z hzr hzn y
  have hm (w : ℂ) (hw : w ∈ closedBall z (δ/2)) :
      δ/2 ≤ w.re ∧ ‖w‖ ≤ B+δ/2 := by
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
    have hl := (Complex.re_le_norm (z - w)).trans hw
    rw [Complex.sub_re] at hl
    exact ⟨by linarith, (norm_le_insert z w).trans (add_le_add hzn hw)⟩
  have hd : DifferentiableOn ℂ (fun w => K c w y) (closedBall z (δ/2)) := by
    intro w hw
    exact (K_deriv c hc w (hhalf.trans_le (hm w hw).1) y).differentiableAt.differentiableWithinAt
  have ht : ‖Kt c z y‖ ≤ C₀/(δ/2) / den y := by
    rw [← (K_deriv c hc z (hδ.trans_le hzr) y).deriv, div_right_comm]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf
      (hd.diffContOnCl_ball Set.Subset.rfl)
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := hm w (sphere_subset_closedBall hw)
    exact g₀ w hw₁ hw₂ y
  have bound {a : ℝ} (ha : a ≤ C₀+C₁+C₂+C₀/(δ/2)) :=
    div_le_div_of_nonneg_right ha (den_pos y).le
  exact ⟨(g₀ z (by linarith) (by linarith) y).trans (bound (by linarith)),
    (g₁ z hzr hzn y).trans (bound (by linarith)),
    (g₂ z hzr hzn y).trans (bound (by linarith)), ht.trans (bound (by linarith))⟩

end HeatCheck
end

section
open Filter Topology MeasureTheory Set
namespace HeatCheck

theorem conv_analytic (c : ℝ) (hc : 0 < c) (hB : SectorBound c)
    (q : ℝ → ℝ) (hq : GoodSlice q) (x : ℝ) :
    AnalyticOnNhd ℂ (fun z => convK c q z x) {z : ℂ | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  change 0 < z.re at hz
  let δ := z.re / 2
  let B := ‖z‖ + 1
  let U := {v : ℂ | δ < v.re ∧ ‖v‖ < B}
  have hδ : 0 < δ := half_pos hz
  have hBδ : δ ≤ B := by unfold δ B; linarith [Complex.re_le_norm z]
  obtain ⟨A,hA,h⟩ := uniform_bounds c hc hB δ B hδ hBδ
  have hU : U ∈ 𝓝 z := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨half_lt_self hz,lt_add_one ‖z‖⟩
  have hzU : z ∈ U := mem_of_mem_nhds hU
  let F := fun (v : ℂ) (y : ℝ) => (q y : ℂ) * K c v (y+x)
  let F' := fun (v : ℂ) (y : ℝ) => (q y : ℂ) * Kt c v (y+x)
  have hm : ∀ᶠ v in 𝓝 z, AEStronglyMeasurable (F v) volume := by
    filter_upwards [hU] with v hv
    exact ((Complex.continuous_ofReal.comp hq.1).mul ((K_cont c hc).comp_continuous
      (f := fun y : ℝ => (v,y+x)) (by fun_prop) (fun _ => hδ.trans hv.1))).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' z) volume :=
    ((Complex.continuous_ofReal.comp hq.1).mul ((Kt_cont c hc).comp_continuous
      (f := fun y : ℝ => (z,y+x)) (by fun_prop) (fun _ => hz))).aestronglyMeasurable
  have hi : Integrable (F z) := (hq.2.norm.mul_const (A * den x)).mono' hm.self_of_nhds
    (ae_of_all _ fun y => prod_den_bound _ _ _ _ ((h z hzU.1.le hzU.2.le (y+x)).1.trans
      (den_mul_shift x y A hA.le)))
  have hbound (y : ℝ) (v : ℂ) (hv : v ∈ U) : ‖F' v y‖ ≤ ‖q y / den y‖ * (A * den x) :=
    prod_den_bound _ _ _ _ ((h v hv.1.le hv.2.le (y+x)).2.2.2.trans (den_mul_shift x y A hA.le))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun y => ‖q y / den y‖ * (A * den x))
    hU hm hi hm' (ae_of_all _ hbound) (hq.2.norm.mul_const (A * den x))
    (ae_of_all _ fun y v hv => (K_deriv c hc v (hδ.trans hv.1) (y+x)).const_mul (q y : ℂ))
    ).2.differentiableAt.differentiableWithinAt

noncomputable def evolved (c : ℝ) (q : ℝ → ℝ) (r x : ℝ) (z : ℂ) :=
  convK c q (z - r) x / mass

theorem evolved_analytic (c : ℝ) (hc : 0 < c) (hB : SectorBound c)
    (q : ℝ → ℝ) (hq : GoodSlice q) (r x : ℝ) :
    AnalyticOnNhd ℂ (evolved c q r x) {z : ℂ | r < z.re} := by
  intro z hz
  have hv : 0 < (z - r).re := by simpa using (show r < z.re from hz)
  exact ((conv_analytic c hc hB q hq x _ hv).comp (f := fun v : ℂ => v - r)
    (show AnalyticAt ℂ (fun v : ℂ => v - r) z from analyticAt_id.sub analyticAt_const)).div_const

theorem evolved_growth (c : ℝ) (hB : SectorBound c)
    (q : ℝ → ℝ) (hq : GoodSlice q) (r : ℝ) (hr : 0 < r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 4*r ≤ z.re → ‖z‖ ≤ 2*z.re →
      ‖evolved c q r 0 z‖ ≤ A * (1+‖z‖) := by
  obtain ⟨C,hC,h⟩ := hB 4 r (by norm_num) hr 0
  let L := ∫ y : ℝ, ‖q y / den y‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  refine ⟨L * (C * 2) / ‖mass‖, by positivity, fun z hz hz' => ?_⟩
  have he : ‖z - (r:ℂ)‖ ≤ ‖z‖ + r := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using norm_sub_le z (r : ℂ)
  have ha : r ≤ (z - (r:ℂ)).re := by simp only [Complex.sub_re,Complex.ofReal_re]; linarith
  have hb : ‖z - (r:ℂ)‖ ≤ 4 * (z - (r:ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have he' : 1 + ‖z - (r:ℂ)‖ ≤ 2 * (1 + ‖z‖) := by linarith [Complex.re_le_norm z]
  rw [evolved, norm_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  let D := C * (1 + ‖z - (r:ℂ)‖)
  calc
    _ ≤ ∫ y : ℝ, ‖q y / den y‖ * D := by
      apply norm_integral_le_of_norm_le (hq.2.norm.mul_const D)
      refine ae_of_all _ fun y => prod_den_bound _ _ _ _ ?_
      simpa only [iteratedDeriv_zero, add_zero, D] using h _ ha hb y
    _ = L * D := integral_mul_const _ _
    _ ≤ L * (C * 2) * (1 + ‖z‖) := by
      rw [mul_assoc L, mul_assoc C]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hC.le) hL
end HeatCheck
end

section
open MeasureTheory Set
namespace HeatCheck
noncomputable section

/-- Scalar multiplier in the symmetric second difference of a plane wave. -/
def cosWeight (ξ h : ℝ) : ℝ := (2 - 2 * Real.cos (h * ξ)) / |h| ^ (1 + alpha)

theorem cosWeight_nn (ξ h : ℝ) : 0 ≤ cosWeight ξ h := by
  exact div_nonneg (by linarith [Real.cos_le_one (h * ξ)]) (Real.rpow_nonneg (abs_nonneg h) _)

theorem cosWeight_one_int : Integrable (cosWeight 1) := by
  have hm : Measurable (cosWeight 1) := by unfold cosWeight; fun_prop
  have hs : IntegrableOn (cosWeight 1) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have h : IntegrableOn (fun t : ℝ => t ^ ((2 : ℝ) - (1+alpha))) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num [alpha])
    refine Integrable.mono' h hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (cosWeight_nn 1 t), cosWeight, mul_one,
      abs_of_pos ht', Real.rpow_sub ht', Real.rpow_two]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]) (by positivity)
  have hl : IntegrableOn (cosWeight 1) (Ioi 1) := by
    have h : Integrable (fun t : ℝ => t ^ (-(1+alpha))) (volume.restrict (Ioi 1)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num [alpha]) zero_lt_one
    refine (h.const_mul 4).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (cosWeight_nn 1 t), cosWeight, mul_one,
      abs_of_pos ht', Real.rpow_neg ht'.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos t]) (by positivity)
  have hr : IntegrableOn (cosWeight 1) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
    exact hs.union hl
  have hn : IntegrableOn (cosWeight 1) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h : IntegrableOn (cosWeight 1) (Ioi (-(0:ℝ))) := by simpa
    change IntegrableOn (fun t => cosWeight 1 t) (Iio 0)
    simpa [cosWeight] using h.comp_neg_Iio
  simpa only [Iic_union_Ioi, integrableOn_univ] using hn.union hr

theorem cHeat_pos : 0 < cHeat := by
  have he : cHeat = ∫ h : ℝ, cosWeight 1 h := by simp [cHeat, cosWeight]
  rw [he, integral_pos_iff_support_of_nonneg (cosWeight_nn 1) cosWeight_one_int]
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr Real.pi_pos))
    (measure_mono ?_)
  intro t ht
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  rw [Real.cos_zero] at hc
  change cosWeight 1 t ≠ 0
  rw [cosWeight, mul_one]
  exact (div_pos (by linarith) (Real.rpow_pos_of_pos (abs_pos.mpr ht.1.ne') _)).ne'

theorem cosWeight_scale (ξ : ℝ) (hξ : ξ ≠ 0) :
    cosWeight ξ = fun h => |ξ| ^ (1 + alpha) * cosWeight 1 (h * ξ) := by
  funext h
  have hp := (Real.rpow_pos_of_pos (abs_pos.mpr hξ) (1 + alpha)).ne'
  rw [cosWeight, cosWeight, mul_one, abs_mul, Real.mul_rpow (abs_nonneg h) (abs_nonneg ξ),
    ← mul_div_assoc, mul_comm (|ξ| ^ (1 + alpha)), mul_div_mul_right _ _ hp]

theorem cosWeight_int (ξ : ℝ) : Integrable (cosWeight ξ) := by
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : cosWeight 0 = fun _ => 0 := by funext h; simp [cosWeight]
    rw [hz]
    exact integrable_zero _ _ _
  rw [cosWeight_scale ξ hξ]
  exact (cosWeight_one_int.comp_mul_right' hξ).const_mul _

theorem integral_cosWeight (ξ : ℝ) : (∫ h, cosWeight ξ h) = freq cHeat ξ := by
  by_cases hξ : ξ = 0
  · simp [cosWeight, hξ, freq, Real.zero_rpow (show alpha ≠ 0 by norm_num [alpha])]
  have he : (∫ h : ℝ, cosWeight 1 h) = cHeat := by simp [cHeat, cosWeight]
  rw [cosWeight_scale ξ hξ, integral_const_mul, Measure.integral_comp_mul_right, he,
    smul_eq_mul, abs_inv, Real.rpow_add (abs_pos.mpr hξ), Real.rpow_one, freq]
  have hp := (abs_pos.mpr hξ).ne'
  field_simp

theorem kernel_wave (x ξ h : ℝ) :
    ker (fun y => wave y ξ) x h = (cosWeight ξ h : ℂ) * wave x ξ := by
  have hp : wave (x+h) ξ = wave x ξ * Complex.exp (((h*ξ : ℝ):ℂ)*Complex.I) := by
    unfold wave
    rw [← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_mul, add_mul, add_mul]
  have hn : wave (x-h) ξ = wave x ξ * Complex.exp (-((h*ξ : ℝ):ℂ)*Complex.I) := by
    unfold wave
    rw [← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, sub_mul,
      neg_mul, ← sub_eq_add_neg]
  rw [ker, hp, hn, cosWeight, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul 2 (Real.cos (h * ξ)),
    Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.cos]
  ring

theorem kernel_wave_int (x ξ : ℝ) : Integrable (ker (fun y => wave y ξ) x) := by
  simp_rw [show ker (fun y => wave y ξ) x = _ from funext (kernel_wave x ξ)]
  exact ((cosWeight_int ξ).ofReal (𝕜 := ℂ)).mul_const _

theorem kernel_wave_mult (x ξ : ℝ) :
    (∫ h, ker (fun y => wave y ξ) x h) = (freq cHeat ξ : ℂ) * wave x ξ := by
  simp_rw [kernel_wave]
  rw [integral_mul_const, integral_complex_ofReal, integral_cosWeight]

end
end HeatCheck
end

section
open MeasureTheory
namespace HeatCheck
noncomputable section

/-- The joint integral appearing when the spatial operator is passed through
the Fourier representation of the heat kernel. Coordinates are frequency
first, spatial increment second. -/
def waveDiff (z : ℂ) (x ξ h : ℝ) : ℂ :=
  ker (fun y => wave y ξ) x h * damp cHeat z ξ

theorem waveDiff_norm (z : ℂ) (x ξ : ℝ) :
    (∫ h, ‖waveDiff z x ξ h‖) =
    ‖-((freq cHeat ξ : ℂ)) * (wave x ξ * damp cHeat z ξ)‖ := by
  have hp : 0 ≤ freq cHeat ξ :=
    mul_nonneg cHeat_pos.le (Real.rpow_nonneg (abs_nonneg ξ) _)
  have he (h : ℝ) : ‖waveDiff z x ξ h‖ =
      cosWeight ξ h * ‖wave x ξ * damp cHeat z ξ‖ := by
    rw [waveDiff, kernel_wave, mul_assoc, norm_mul, Complex.norm_of_nonneg (cosWeight_nn ξ h)]
  simp_rw [he]
  rw [integral_mul_const, integral_cosWeight, norm_mul (-(freq cHeat ξ : ℂ)),
    norm_neg, Complex.norm_of_nonneg hp]

theorem waveDiff_int (z : ℂ) (hz : 0 < z.re) (x : ℝ) :
    Integrable (Function.uncurry (waveDiff z x)) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry (waveDiff z x)) := by
    have hd := fourier_freq_cont cHeat
    unfold Function.uncurry waveDiff ker wave damp
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun ξ => (kernel_wave_int x ξ).mul_const (damp cHeat z ξ)
  · exact (Kt_integrand cHeat cHeat_pos z hz x).norm.congr
      (ae_of_all _ fun ξ => (waveDiff_norm z x ξ).symm)

theorem ker_repr (z : ℂ) (hz : 0 < z.re) (x : ℝ) :
    ker (K cHeat z) x = fun h => ∫ ξ : ℝ, waveDiff z x ξ h := by
  funext h
  have hi := K_integrand cHeat cHeat_pos z hz
  have he (ξ : ℝ) : waveDiff z x ξ h =
      (2 * (wave x ξ * damp cHeat z ξ) - wave (x+h) ξ * damp cHeat z ξ -
        wave (x-h) ξ * damp cHeat z ξ) / ((|h| ^ (1+alpha) : ℝ) : ℂ) := by
    unfold waveDiff ker
    ring
  simp_rw [he]
  have hd : Integrable (fun ξ =>
      2 * (wave x ξ * damp cHeat z ξ) - wave (x+h) ξ * damp cHeat z ξ) :=
    ((hi x).const_mul 2).sub (hi (x+h))
  rw [integral_div, integral_sub hd (hi (x-h)),
    integral_sub ((hi x).const_mul 2) (hi (x+h)), integral_const_mul]
  rfl

/-- Absolute integrability of the second difference and the heat equation
for the kernel at every complex time of positive real part. -/
theorem kernel_pde (z : ℂ) (hz : 0 < z.re) (x : ℝ) :
    Integrable (ker (K cHeat z) x) ∧ (∫ h, ker (K cHeat z) x h) = -Kt cHeat z x := by
  have hi := waveDiff_int z hz x
  rw [ker_repr z hz x]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi, Kt, ← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  change (∫ h, ker (fun y => wave y ξ) x h * damp cHeat z ξ) =
    -(-((freq cHeat ξ : ℂ)) * (wave x ξ * damp cHeat z ξ))
  rw [integral_mul_const, kernel_wave_mult, mul_assoc, neg_mul, neg_neg]

end
end HeatCheck
end

section
open Filter MeasureTheory Set
open scoped Topology

namespace HeatCheck

/-- Smooth compactly supported approximants to the backward solution with
uniform weighted bounds on the nonlocal terms. -/
def WeakTests (q : ℝ → ℝ → ℂ) (r t : ℝ) : Prop :=
  ∃ Q T : ℕ → ℝ → ℝ → ℂ, ∃ A : ℝ,
    (∀ n, ∃ M : ℝ, ∀ s ∈ Icc r t, ∀ y, M < |y| → Q n s y = 0 ∧ T n s y = 0) ∧
    (∀ n, ContinuousOn (Function.uncurry (Q n)) (Icc r t ×ˢ univ)) ∧
    (∀ n, ContinuousOn (Function.uncurry (T n)) (Icc r t ×ˢ univ)) ∧
    (∀ n, ∀ s ∈ Icc r t, ∀ y, HasDerivAt (fun u => Q n u y) (T n s y) s ∧
       Integrable (ker (Q n s) y) ∧ ‖Q n s y‖ ≤ A / den y ∧ ‖T n s y‖ ≤ A / den y ∧
       (∫ h, ‖ker (Q n s) y h‖) ≤ A / den y) ∧
    (∀ s ∈ Icc r t, ∀ y, Tendsto (fun n => Q n s y) atTop (𝓝 (q s y)) ∧
       Tendsto (fun n => T n s y - ∫ h, ker (Q n s) y h) atTop (𝓝 0))

end HeatCheck
end

section
open Filter MeasureTheory Set
namespace HeatCheck.Cutoff
noncomputable section

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
def b (x : ℝ) : ℂ := bump x

theorem b_smooth : ContDiff ℝ 2 b :=
  Complex.ofRealCLM.contDiff.comp (bump.contDiff (n := 2))

theorem b_compact : HasCompactSupport b :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

def χ (n : ℕ) (y : ℝ) := b (y / ((n : ℝ) + 1))

theorem χ_smooth (n : ℕ) : ContDiff ℝ 2 (χ n) :=
  b_smooth.comp (show ContDiff ℝ 2 (fun y : ℝ => y / ((n:ℝ)+1)) by fun_prop)

theorem χ_zero (n : ℕ) (y : ℝ) (hy : 2 * ((n:ℝ)+1) < |y|) : χ n y = 0 := by
  rw [χ, b, bump.zero_of_le_dist, Complex.ofReal_zero]
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr hy.le

theorem χ_eventually (y : ℝ) : ∀ᶠ n : ℕ in atTop, χ n y = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [χ, b, bump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  change |y| ≤ 1 * ((n:ℝ)+1)
  linarith [show (N:ℝ) ≤ n from Nat.cast_le.mpr hn]

theorem χ_le_one (n : ℕ) (y : ℝ) : ‖χ n y‖ ≤ 1 := by
  rw [χ, b, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
  exact bump.le_one

theorem χ_deriv (n : ℕ) : deriv (χ n) =
    (1 / ((n:ℝ)+1)) • (fun y : ℝ => deriv b (y / ((n:ℝ)+1))) := by
  funext y
  have hp := b_smooth.differentiable (by norm_num) (y / ((n:ℝ)+1))
  exact (hp.hasDerivAt.scomp y ((hasDerivAt_id' y).div_const ((n:ℝ)+1))).deriv

theorem χ_deriv2 (n : ℕ) (y : ℝ) : deriv (deriv (χ n)) y =
    (1 / ((n:ℝ)+1)) • ((1 / ((n:ℝ)+1)) • deriv (deriv b) (y / ((n:ℝ)+1))) := by
  rw [χ_deriv]
  have hd : ContDiff ℝ 1 (deriv b) := ContDiff.deriv' b_smooth
  have hp := hd.differentiable (by norm_num) (y / ((n:ℝ)+1))
  exact ((hp.hasDerivAt.scomp y ((hasDerivAt_id' y).div_const ((n:ℝ)+1))).const_smul
    (1 / ((n:ℝ)+1))).deriv

theorem norm_scale (n : ℕ) (z : ℂ) : ‖(1 / ((n:ℝ)+1)) • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (div_le_self zero_le_one (by simp))

theorem χ_bounds : ∃ M : ℝ, 1 ≤ M ∧ ∀ (n : ℕ) (y : ℝ),
    ‖χ n y‖ ≤ M ∧ ‖deriv (χ n) y‖ ≤ M ∧ ‖deriv (deriv (χ n)) y‖ ≤ M := by
  have hd : ContDiff ℝ 1 (deriv b) := ContDiff.deriv' b_smooth
  have hd' : ContDiff ℝ 0 (deriv (deriv b)) := ContDiff.deriv' hd
  obtain ⟨C, hC⟩ := b_compact.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨D, hD⟩ := b_compact.deriv.deriv.exists_bound_of_continuous hd'.continuous
  refine ⟨max 1 (max C D), le_max_left _ _, fun n y => ⟨(χ_le_one n y).trans (le_max_left _ _),
    ?_, ?_⟩⟩
  · rw [χ_deriv, Pi.smul_apply]
    exact (norm_scale n _).trans ((hC _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [χ_deriv2]
    exact (norm_scale n _).trans ((norm_scale n _).trans ((hD _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))

theorem deriv2_mul {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y : ℝ) :
    deriv (deriv (f * g)) y =
      (deriv (deriv f) y * g y + deriv f y * deriv g y) +
      (deriv f y * deriv g y + f y * deriv (deriv g) y) := by
  have hd := hf.differentiable (by norm_num)
  have he := hg.differentiable (by norm_num)
  have hd' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' hf
  have he' : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' hg
  have hfg : deriv (f * g) = deriv f * g + f * deriv g := by
    funext x
    exact ((hd x).hasDerivAt.mul (he x).hasDerivAt).deriv
  rw [hfg]
  exact (((hd'.differentiable (by norm_num) y).hasDerivAt.mul (he y).hasDerivAt).add
    ((hd y).hasDerivAt.mul (he'.differentiable (by norm_num) y).hasDerivAt)).deriv

theorem prod_bounds {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {M A : ℝ} (hM : 1 ≤ M) (hA : 0 < A)
    (hfb : ∀ y, ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M ∧ ‖deriv (deriv f) y‖ ≤ M)
    (hgb : ∀ y, ‖g y‖ ≤ A / den y ∧ ‖deriv g y‖ ≤ A / den y ∧
      ‖deriv (deriv g) y‖ ≤ A / den y)
    (y : ℝ) :
    ‖(f * g) y‖ ≤ 4 * M * A / den y ∧
    ‖deriv (deriv (f * g)) y‖ ≤ 4 * M * A / den y := by
  obtain ⟨hf0, hf1, hf2⟩ := hfb y
  obtain ⟨hg0, hg1, hg2⟩ := hgb y
  have hmn := zero_le_one.trans hM
  have hmul {u v : ℂ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ A / den y) :
      ‖u * v‖ ≤ M * A / den y := by
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul hu hv (norm_nonneg _) hmn
  constructor
  · change ‖f y * g y‖ ≤ _
    apply (hmul hf0 hg0).trans
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hmn hA.le]) (den_pos y).le
  · rw [deriv2_mul hf hg]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    apply (add_le_add (add_le_add (hmul hf2 hg0) (hmul hf1 hg1))
      (add_le_add (hmul hf1 hg1) (hmul hf0 hg2))).trans_eq
    ring

end
end HeatCheck.Cutoff
end

section
open Set

namespace HeatCheck

/-- Two applications of the mean value bound give a quadratic second difference,
also for complex-valued functions of a real variable. -/
theorem secondDiff {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x h C : ℝ) (hC : 0 ≤ C)
    (hh : |h| ≤ 1) (h2 : ∀ t ∈ Set.Icc (x-1) (x+1), ‖deriv (deriv f) t‖ ≤ C) :
    ‖2 * f x - f (x+h) - f (x-h)‖ ≤ 2 * C * |h|^2 := by
  have hf' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' hf
  have hd := hf.differentiable (by norm_num)
  let g (u : ℝ) := f (x+u) + f (x-u)
  have hg (u : ℝ) : HasDerivAt g (deriv f (x+u) - deriv f (x-u)) u := by
    have hp := (hd (x+u)).hasDerivAt.scomp u ((hasDerivAt_id' u).const_add x)
    have hm := (hd (x-u)).hasDerivAt.scomp u ((hasDerivAt_id' u).const_sub x)
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using! hp.add hm
  have hg' (u : ℝ) (hu : u ∈ Icc (-|h|) |h|) : ‖deriv g u‖ ≤ C * (2 * |h|) := by
    rw [(hg u).deriv]
    have ha : |u| ≤ |h| := abs_le.mpr hu
    have hp : x+u ∈ Icc (x-1) (x+1) := by constructor <;> linarith [hu.1, hu.2]
    have hm : x-u ∈ Icc (x-1) (x+1) := by constructor <;> linarith [hu.1, hu.2]
    apply ((convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hf'.differentiable (by norm_num) t) h2 hm hp).trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [Real.norm_eq_abs, show x+u-(x-u) = 2*u by ring, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left ha zero_le_two
  have hz : (0:ℝ) ∈ Icc (-|h|) |h| := ⟨neg_nonpos.mpr (abs_nonneg h), abs_nonneg h⟩
  have hm := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt) hg' (abs_le.mp (le_refl |h|)) hz
  rw [show 2*f x - f (x+h) - f (x-h) = g 0 - g h by simp [g]; ring]
  simpa only [zero_sub, norm_neg, Real.norm_eq_abs,
    show C * (2 * |h|) * |h| = 2 * C * |h| ^ 2 by ring] using hm

end HeatCheck
end

section
open Filter MeasureTheory Set
namespace HeatCheck.Cutoff
noncomputable section

def singularPlus : ℝ → ℝ :=
  (Icc 0 1).indicator (fun h : ℝ => h ^ ((2 : ℝ) - (1+alpha)))

def singular (h : ℝ) := singularPlus h + singularPlus (-h)
def wt (x : ℝ) := 1 / den x

/-- Uniform majorant of the fractional Laplacian integrand for families
with decay of the function and of its second derivative. -/
def major (B y h : ℝ) :=
  256 * B / den y * (singular h + wt h + wt (y+h) + wt (y-h))

def massBound (B : ℝ) := 256 * B * ((∫ h, singular h) + 3 * ∫ h, wt h)

theorem singularPlus_int : Integrable singularPlus := by
  rw [singularPlus, integrable_indicator_iff measurableSet_Icc,
    ← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num [alpha])

theorem singular_int : Integrable singular := singularPlus_int.add singularPlus_int.comp_neg

theorem wt_int : Integrable wt := by
  have ha : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1+alpha))) :=
    integrable_one_add_norm (by norm_num [alpha])
  convert ha using 1
  funext x
  rw [wt, den, Real.norm_eq_abs, Real.rpow_neg (by positivity), one_div]

theorem major_int (B y : ℝ) : Integrable (major B y) :=
  (((singular_int.add wt_int).add (wt_int.comp_add_left y)).add
    (wt_int.comp_sub_left y)).const_mul _

theorem major_eq (B y : ℝ) : (∫ h, major B y h) = massBound B / den y := by
  unfold major massBound
  rw [integral_const_mul, integral_add (f := fun h => singular h + wt h + wt (y+h)) ((singular_int.add wt_int).add (wt_int.comp_add_left y))
    (wt_int.comp_sub_left y), integral_add (f := fun h => singular h + wt h) (singular_int.add wt_int) (wt_int.comp_add_left y),
    integral_add singular_int wt_int, integral_add_left_eq_self wt y,
    integral_sub_left_eq_self wt volume y]
  ring

theorem wt_nn (x : ℝ) : 0 ≤ wt x := div_nonneg zero_le_one (den_pos x).le

theorem singularPlus_nn (h : ℝ) : 0 ≤ singularPlus h := by
  by_cases hmem : h ∈ Icc (0:ℝ) 1
  · rw [singularPlus, indicator_of_mem hmem]
    exact Real.rpow_nonneg hmem.1 _
  · rw [singularPlus, indicator_of_notMem hmem]

theorem singular_nn (h : ℝ) : 0 ≤ singular h :=
  add_nonneg (singularPlus_nn _) (singularPlus_nn _)

theorem singular_lb {h : ℝ} (hh : |h| ≤ 1) :
    |h| ^ ((2:ℝ) - (1+alpha)) ≤ singular h := by
  unfold singular
  rcases le_total 0 h with hp | hn
  · rw [abs_of_nonneg hp] at hh ⊢
    apply le_add_of_le_of_nonneg _ (singularPlus_nn _)
    rw [singularPlus, indicator_of_mem (show h ∈ Icc (0:ℝ) 1 from ⟨hp, hh⟩)]
  · rw [abs_of_nonpos hn] at hh ⊢
    apply le_add_of_nonneg_of_le (singularPlus_nn _)
    rw [singularPlus, indicator_of_mem (show -h ∈ Icc (0:ℝ) 1 from ⟨neg_nonneg.mpr hn, hh⟩)]

theorem den_double (y b : ℝ) (hb : 0 ≤ b) (h : 1 + |y| ≤ 2 * b) :
    den y ≤ 8 * b ^ (1 + alpha) := by
  have ht : (2:ℝ) ^ (1+alpha) ≤ 8 := by
    apply (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show 1 + alpha ≤ ((3:ℕ) : ℝ) by norm_num [alpha])).trans
    rw [Real.rpow_natCast]
    norm_num
  apply (Real.rpow_le_rpow (by positivity) h (show 0 ≤ 1 + alpha by norm_num [alpha])).trans
  rw [Real.mul_rpow (by norm_num) hb]
  exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hb _)

theorem den_close {x y : ℝ} (hx : x ∈ Icc (y-1) (y+1)) : den y ≤ 8 * den x := by
  have ha : |y-x| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1, hx.2])
  have ht := abs_add_le (y-x) x
  rw [sub_add_cancel] at ht
  exact den_double y (1+|x|) (by positivity) (by linarith [abs_nonneg x])

theorem den_triangle (x y h : ℝ) (ha : |y| ≤ |x| + |h|) :
    den y ≤ 8 * (den x + den h) := by
  rcases le_total |x| |h| with hh | hx
  · apply (den_double y (1+|h|) (by positivity) (by linarith)).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (den_pos x).le) (by norm_num)
  · apply (den_double y (1+|x|) (by positivity) (by linarith)).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (den_pos h).le) (by norm_num)

theorem tail {f : ℝ → ℂ} {B : ℝ} (hB : 0 < B) (h0 : ∀ x, ‖f x‖ ≤ B / den x)
    (x h : ℝ) (hh : 1 < |h|) :
    ‖f x‖ / |h| ^ (1 + alpha) ≤ 8 * B / (den x * den h) := by
  have hp := zero_lt_one.trans hh
  have hd := den_double h |h| hp.le (by linarith)
  have hdx := den_pos x
  have hdh := den_pos h
  apply (div_le_div_of_nonneg_right (h0 x) (Real.rpow_nonneg hp.le (1+alpha))).trans
  field_simp
  norm_num [alpha] at hd ⊢
  linarith

theorem tail_shift {f : ℝ → ℂ} {B : ℝ} (hB : 0 < B) (h0 : ∀ x, ‖f x‖ ≤ B / den x)
    (x y h : ℝ) (hh : 1 < |h|) (ha : |y| ≤ |x| + |h|) :
    ‖f x‖ / |h| ^ (1 + alpha) ≤ 64 * B / den y * (wt h + wt x) := by
  apply (tail hB h0 x h hh).trans
  have ht := den_triangle x y h ha
  have hdx := den_pos x
  have hdh := den_pos h
  have hdy := den_pos y
  unfold wt
  field_simp
  nlinarith

theorem ker_le {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {B : ℝ} (hB : 0 < B)
    (h0 : ∀ x, ‖f x‖ ≤ B / den x) (h2 : ∀ x, ‖deriv (deriv f) x‖ ≤ B / den x)
    (y h : ℝ) : ‖ker f y h‖ ≤ major B y h := by
  have hw := wt_nn h
  have hwp := wt_nn (y+h)
  have hwm := wt_nn (y-h)
  have hs := singular_nn h
  have hd := den_pos y
  have hb : 0 ≤ B / den y := by positivity
  have hp := Real.rpow_nonneg (abs_nonneg h) (1+alpha)
  rw [ker, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, major]
  rcases eq_or_ne h 0 with rfl | hz
  · rw [add_zero, sub_zero, show 2 * f y - f y - f y = 0 by ring, norm_zero, zero_div]
    exact mul_nonneg (by positivity) (add_nonneg (add_nonneg (add_nonneg hs hw) (wt_nn _)) (wt_nn _))
  rcases le_or_gt |h| 1 with hh | hh
  · have h2' (t : ℝ) (ht : t ∈ Icc (y-1) (y+1)) :
        ‖deriv (deriv f) t‖ ≤ 8 * B / den y := by
      apply (h2 t).trans
      rw [div_le_div_iff₀ (den_pos _) hd]
      linarith only [mul_le_mul_of_nonneg_left (den_close ht) hB.le]
    apply (div_le_div_of_nonneg_right (secondDiff hf y h _ (by positivity) hh h2') hp).trans
    rw [mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub (abs_pos.mpr hz)]
    apply (mul_le_mul_of_nonneg_left (singular_lb hh) (by positivity)).trans
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [mul_nonneg hb hs, mul_nonneg hb hw, mul_nonneg hb hwp, mul_nonneg hb hwm]
  · have hp' : |y| ≤ |y+h| + |h| := by
      simpa using abs_sub (y+h) h
    have hm' : |y| ≤ |y-h| + |h| := by
      simpa using abs_add_le (y-h) h
    have hc : ‖f y‖ / |h| ^ (1 + alpha) ≤ 8 * B / den y * wt h := by
      apply (tail hB h0 y h hh).trans_eq
      unfold wt
      ring
    have htp := tail_shift hB h0 _ _ _ hh hp'
    have htm := tail_shift hB h0 _ _ _ hh hm'
    have hn := (norm_sub_le (2 * f y - f (y+h)) (f (y-h))).trans
      (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_mul, Complex.norm_ofNat] at hn
    apply (div_le_div_of_nonneg_right hn hp).trans
    rw [add_div, add_div, mul_div_assoc]
    simp only [div_eq_mul_inv] at hb hc htp htm ⊢
    linarith only [hc, htp, htm, mul_nonneg hb hs, mul_nonneg hb hw,
      mul_nonneg hb hwp, mul_nonneg hb hwm]

theorem ker_int {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {B : ℝ} (hB : 0 < B)
    (h0 : ∀ x, ‖f x‖ ≤ B / den x) (h2 : ∀ x, ‖deriv (deriv f) x‖ ≤ B / den x)
    (y : ℝ) : Integrable (ker f y) ∧ (∫ h, ‖ker f y h‖) ≤ massBound B / den y := by
  have hm : Measurable (ker f y) := by
    have hc := hf.continuous
    unfold ker
    fun_prop
  have ht := (major_int B y).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (ker_le hf hB h0 h2 y))
  exact ⟨ht, (integral_mono ht.norm (major_int _ _) (ker_le hf hB h0 h2 y)).trans_eq
    (major_eq B y)⟩

end
end HeatCheck.Cutoff
end

section
open Filter MeasureTheory Set
open scoped Topology
namespace HeatCheck
noncomputable section
namespace Cutoff

def trunc (q : ℝ → ℝ → ℂ) (n : ℕ) (s : ℝ) := χ n * q s

theorem trunc_cont {r t : ℝ} {q : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry q) (Icc r t ×ˢ univ)) (n : ℕ) :
    ContinuousOn (Function.uncurry (trunc q n)) (Icc r t ×ˢ univ) :=
  ((χ_smooth n).continuous.comp continuous_snd).continuousOn.mul hc

theorem trunc_eq (q : ℝ → ℝ → ℂ) (s y : ℝ) :
    ∀ᶠ n in atTop, trunc q n s y = q s y := by
  filter_upwards [χ_eventually y] with n hn
  simp only [trunc, Pi.mul_apply, hn, one_mul]

theorem trunc_le (q : ℝ → ℝ → ℂ) (n : ℕ) (s y : ℝ) : ‖trunc q n s y‖ ≤ ‖q s y‖ := by
  rw [trunc, Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ_le_one n y)

theorem trunc_ker_tendsto (q : ℝ → ℝ → ℂ) (s y : ℝ) (B : ℝ) (hB : 0 < B)
    (hq : ContDiff ℝ 2 (q s))
    (h0 : ∀ n x, ‖trunc q n s x‖ ≤ B / den x)
    (h2 : ∀ n x, ‖deriv (deriv (trunc q n s)) x‖ ≤ B / den x) :
    Tendsto (fun n => ∫ h, ker (trunc q n s) y h) atTop (𝓝 (∫ h, ker (q s) y h)) := by
  have hd (n : ℕ) : ContDiff ℝ 2 (trunc q n s) := (χ_smooth n).mul hq
  refine tendsto_integral_of_dominated_convergence (major B y)
    (fun n => (ker_int (hd n) hB (h0 n) (h2 n) y).1.aestronglyMeasurable)
    (major_int B y) (fun n => Eventually.of_forall (ker_le (hd n) hB (h0 n) (h2 n) y)) ?_
  refine Eventually.of_forall fun h => tendsto_nhds_of_eventually_eq ?_
  filter_upwards [trunc_eq q s y, trunc_eq q s (y+h), trunc_eq q s (y-h)] with n hn hp hm
  simp only [ker, hn, hp, hm]

end Cutoff
open Cutoff

/-- A backward solution with uniform weighted decay of the first two spatial
derivatives has compact tests whose residual converges pointwise to zero. -/
theorem cutoffs (r t A : ℝ) (q qt : ℝ → ℝ → ℂ) (hA : 0 < A)
    (hc : ContinuousOn (Function.uncurry q) (Icc r t ×ˢ univ))
    (hct : ContinuousOn (Function.uncurry qt) (Icc r t ×ˢ univ))
    (hs : ∀ s ∈ Icc r t, ContDiff ℝ 2 (q s))
    (he : ∀ s ∈ Icc r t, ∀ y, HasDerivAt (fun u => q u y) (qt s y) s ∧
      Integrable (ker (q s) y) ∧ (∫ h, ker (q s) y h) = qt s y ∧
      ‖q s y‖ ≤ A / den y ∧ ‖deriv (q s) y‖ ≤ A / den y ∧
      ‖deriv (deriv (q s)) y‖ ≤ A / den y ∧ ‖qt s y‖ ≤ A / den y) :
    WeakTests q r t := by
  obtain ⟨M, hM, hm⟩ := χ_bounds
  let B := 4 * M * A
  have hB : 0 < B := by
    have hM' := zero_lt_one.trans_le hM
    unfold B
    positivity
  have hb (s : ℝ) (ht : s ∈ Icc r t) (n : ℕ) (y : ℝ) :
      ‖trunc q n s y‖ ≤ B / den y ∧
      ‖deriv (deriv (trunc q n s)) y‖ ≤ B / den y := by
    refine prod_bounds (χ_smooth n) (hs s ht) hM hA (hm n) ?_ y
    intro x
    obtain ⟨_, _, _, h0, h1, h2, _⟩ := he s ht x
    exact ⟨h0, h1, h2⟩
  refine ⟨trunc q, trunc qt, max A (massBound B), ?_, trunc_cont hc, trunc_cont hct, ?_, ?_⟩
  · intro n
    refine ⟨2 * ((n:ℝ)+1), fun s _ y hy => ?_⟩
    simp only [trunc, Pi.mul_apply, χ_zero n y hy, zero_mul, and_self]
  · intro n s ht y
    obtain ⟨hd, _, _, h0, _, _, ht'⟩ := he s ht y
    have hq : ContDiff ℝ 2 (trunc q n s) := (χ_smooth n).mul (hs s ht)
    have hi := ker_int hq hB (fun x => (hb s ht n x).1) (fun x => (hb s ht n x).2) y
    have hm' := div_le_div_of_nonneg_right (le_max_left A (massBound B)) (den_pos y).le
    exact ⟨hd.const_mul (χ n y), hi.1, (trunc_le q n s y).trans (h0.trans hm'),
      (trunc_le qt n s y).trans (ht'.trans hm'),
      hi.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (den_pos y).le)⟩
  · intro s ht y
    refine ⟨tendsto_nhds_of_eventually_eq (trunc_eq q s y), ?_⟩
    have hi := trunc_ker_tendsto q s y B hB (hs s ht) (fun n x => (hb s ht n x).1)
      (fun n x => (hb s ht n x).2)
    rw [(he s ht y).2.2.1] at hi
    simpa only [sub_self] using (tendsto_nhds_of_eventually_eq (trunc_eq qt s y)).sub hi

end
end HeatCheck
end

section
open MeasureTheory Set Filter Topology

namespace HeatCheck

/-- The translated backward heat kernel stays in an interval of positive times. -/
private theorem back_cont (r t ε x : ℝ) (he : 0 < ε) :
    ContinuousOn (Function.uncurry (fun s y : ℝ =>
      K cHeat ((t+ε-s : ℝ) : ℂ) (y+x))) (Icc r t ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (fun s y : ℝ =>
      -Kt cHeat ((t+ε-s : ℝ) : ℂ) (y+x))) (Icc r t ×ˢ univ) := by
  let f := fun p : ℝ × ℝ => (((t+ε-p.1 : ℝ) : ℂ), p.2+x)
  have hcont : Continuous f := by unfold f; fun_prop
  have hmap : MapsTo f (Icc r t ×ˢ univ) {p : ℂ × ℝ | 0 < p.1.re} := by
    intro p hp
    change 0 < t+ε-p.1
    linarith [hp.1.2]
  have h1 := (K_cont cHeat cHeat_pos).comp (hcont.continuousOn (s := Icc r t ×ˢ univ)) hmap
  have h2 := (Kt_cont cHeat cHeat_pos).comp (hcont.continuousOn (s := Icc r t ×ˢ univ)) hmap
  constructor
  · simpa only [Function.comp_def, f, Function.uncurry_def] using h1
  · simpa only [Function.comp_def, f, Function.uncurry_def, Pi.neg_def] using h2.neg

private theorem back_smooth (r t ε x : ℝ) (he : 0 < ε) (s : ℝ) (hs : s ∈ Icc r t) :
    ContDiff ℝ 2 (fun y => K cHeat ((t+ε-s : ℝ) : ℂ) (y+x)) := by
  have hz : 0 < t+ε-s := by linarith [hs.2]
  have hk : ContDiff ℝ 2 (K cHeat ((t+ε-s : ℝ) : ℂ)) :=
    (K_smooth cHeat cHeat_pos ((t+ε-s : ℝ) : ℂ) hz).of_le
      (by rw [← WithTop.coe_ofNat, WithTop.coe_le_coe]; exact le_top)
  exact hk.comp (show ContDiff ℝ 2 (fun y : ℝ => y+x) by fun_prop)

/-- Reversing real time changes the sign of the derivative. Translation
commutes with the symmetric second difference in the kernel integral. -/
private theorem back_equation (r t ε x : ℝ) (he : 0 < ε) (s : ℝ) (hs : s ∈ Icc r t) (y : ℝ) :
    HasDerivAt (fun u : ℝ => K cHeat ((t+ε-u : ℝ) : ℂ) (y+x))
      (-Kt cHeat ((t+ε-s : ℝ) : ℂ) (y+x)) s ∧
    Integrable (ker (fun v => K cHeat ((t+ε-s : ℝ) : ℂ) (v+x)) y) ∧
    (∫ h, ker (fun v => K cHeat ((t+ε-s : ℝ) : ℂ) (v+x)) y h) =
      -Kt cHeat ((t+ε-s : ℝ) : ℂ) (y+x) := by
  have hz : 0 < t+ε-s := by linarith [hs.2]
  constructor
  · have hd := (K_deriv cHeat cHeat_pos ((t+ε-s : ℝ) : ℂ) hz (y+x)).comp_ofReal
    simpa only [Function.comp_def, neg_smul, one_smul] using!
      hd.scomp s ((hasDerivAt_id' s).const_sub (t+ε))
  · have heq (f : ℝ → ℂ) : ker (fun v => f (v+x)) y = ker f (y+x) := by
      funext h
      simp only [ker]
      rw [show y+h+x = y+x+h by ring, show y-h+x = y+x-h by ring]
    rw [heq]
    exact kernel_pde _ hz (y+x)

private theorem back_bound (r t ε x A : ℝ) (hr : 0 < r) (he : 0 < ε) (hA : 0 < A)
    (hb : ∀ z : ℂ, ε ≤ z.re → ‖z‖ ≤ t+ε → ∀ y : ℝ,
      ‖K cHeat z y‖ ≤ A / den y ∧ ‖deriv (K cHeat z) y‖ ≤ A / den y ∧
      ‖deriv (deriv (K cHeat z)) y‖ ≤ A / den y ∧ ‖Kt cHeat z y‖ ≤ A / den y)
    (s : ℝ) (hs : s ∈ Icc r t) (y : ℝ) :
    ‖K cHeat ((t+ε-s : ℝ) : ℂ) (y+x)‖ ≤ A * den x / den y ∧
    ‖deriv (fun v => K cHeat ((t+ε-s : ℝ) : ℂ) (v+x)) y‖ ≤ A * den x / den y ∧
    ‖deriv (deriv (fun v => K cHeat ((t+ε-s : ℝ) : ℂ) (v+x))) y‖ ≤ A * den x / den y ∧
    ‖-Kt cHeat ((t+ε-s : ℝ) : ℂ) (y+x)‖ ≤ A * den x / den y := by
  have hz : ε ≤ t+ε-s := by linarith [hs.2]
  have hu : ‖((t+ε-s : ℝ) : ℂ)‖ ≤ t+ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (he.trans_le hz)]
    linarith [hs.1]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hb ((t+ε-s : ℝ) : ℂ) hz hu (y+x)
  have h := den_mul_shift x y A hA.le
  have hd (f : ℝ → ℂ) : deriv (fun v => f (v+x)) = fun v => deriv f (v+x) :=
    funext (deriv_comp_add_const f x)
  rw [hd, hd, norm_neg]
  exact ⟨h₀.trans h,h₁.trans h,h₂.trans h,h₃.trans h⟩

/-- Compactly supported tests for backward heat evolution on any positive
time interval separated from the terminal singularity by ε. -/
theorem kernel_tests (hB : SectorBound cHeat) (r t ε x : ℝ) (hr : 0 < r) (hrt : r < t)
    (he : 0 < ε) :
    WeakTests (fun s y : ℝ => K cHeat ((t+ε-s : ℝ) : ℂ) (y+x)) r t := by
  obtain ⟨A,hA,hb⟩ := uniform_bounds cHeat cHeat_pos hB ε (t+ε) he (by linarith)
  obtain ⟨hp,ht⟩ := back_cont r t ε x he
  refine cutoffs r t (A * den x)
    (fun s y : ℝ => K cHeat ((t+ε-s : ℝ) : ℂ) (y+x))
    (fun s y : ℝ => -Kt cHeat ((t+ε-s : ℝ) : ℂ) (y+x))
    (mul_pos hA (den_pos x)) hp ht (back_smooth r t ε x he) ?_
  intro s hs y
  obtain ⟨hd,hi,hk⟩ := back_equation r t ε x he s hs y
  exact ⟨hd,hi,hk,back_bound r t ε x A hr he hA hb s hs y⟩

end HeatCheck
end

section
open Filter MeasureTheory Set
open scoped Topology

namespace HeatCheck

theorem weak_compact_int (g : ℝ → ℂ) (hg : Continuous g) (M : ℝ)
    (hm : ∀ y, M < |y| → g y = 0) : Integrable g := by
  have hs : Function.support g ⊆ Icc (-M) M := by
    intro y hy
    exact abs_le.mp (le_of_not_gt fun h => hy (hm y h))
  exact (integrableOn_iff_integrable_of_support_subset hs).mp hg.integrableOn_Icc

theorem weak_fixed (u Q : ℝ → ℂ) (hu : Continuous u) (hQ : Continuous Q)
    (M : ℝ) (hm : ∀ y, M < |y| → Q y = 0) (h : ℝ) :
    (∫ y, ker u y h * Q y) = ∫ y, u y * ker Q y h := by
  have hi (g : ℝ → ℂ) (hg : Continuous g) : Integrable (fun y => g y * Q y) :=
    weak_compact_int _ (hg.mul hQ) M (by intro y hy; rw [hm y hy, mul_zero])
  have h₀ : Integrable (fun y => 2 * u y * Q y) := hi _ (continuous_const.mul hu)
  have hp : Integrable (fun y => u (y+h) * Q y) :=
    hi _ (hu.comp (continuous_id.add continuous_const))
  have hn : Integrable (fun y => u (y-h) * Q y) :=
    hi _ (hu.comp (continuous_id.sub continuous_const))
  have hp' : Integrable (fun y => u y * Q (y-h)) := by
    simpa only [sub_add_cancel] using hp.comp_sub_right h
  have hn' : Integrable (fun y => u y * Q (y+h)) := by
    simpa only [add_sub_cancel_right] using hn.comp_add_right h
  have ep : (∫ y, u (y+h) * Q y) = ∫ y, u y * Q (y-h) := by
    simpa only [sub_add_cancel] using
      (integral_sub_right_eq_self (μ := volume) (fun y => u (y+h) * Q y) h).symm
  have en : (∫ y, u (y-h) * Q y) = ∫ y, u y * Q (y+h) := by
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := volume) (fun y => u (y-h) * Q y) h).symm
  have e₁ (y : ℝ) : ker u y h * Q y =
      (2 * u y * Q y - u (y+h) * Q y - u (y-h) * Q y) /
        ((|h| ^ (1+alpha) : ℝ) : ℂ) := by unfold ker; ring
  have e₂ (y : ℝ) : u y * ker Q y h =
      (2 * u y * Q y - u y * Q (y-h) - u y * Q (y+h)) /
        ((|h| ^ (1+alpha) : ℝ) : ℂ) := by unfold ker; ring
  simp_rw [e₁, e₂]
  rw [integral_div, integral_div, integral_sub (h₀.sub' hp) hn, integral_sub h₀ hp,
    integral_sub (h₀.sub' hp') hn', integral_sub h₀ hp', ep, en]

theorem weak_meas_ker (f : ℝ → ℂ) (hf : Continuous f) :
    StronglyMeasurable (Function.uncurry (ker f)) := by
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry ker
  fun_prop

theorem weak_weight_bound (a : ℝ) (b : ℂ) (A y : ℝ)
    (h : ‖b‖ ≤ A / den y) : ‖(a : ℂ) * b‖ ≤ A * ‖a / den y‖ := by
  rw [norm_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg (den_pos y).le]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg a)).trans_eq (by ring)

theorem weak_tests_int (u : ℝ → ℝ) (hu : GoodSlice u) (Q : ℝ → ℂ) (hQ : Continuous Q)
    (A : ℝ) (hk : ∀ y, Integrable (ker Q y)) (hb : ∀ y, (∫ h, ‖ker Q y h‖) ≤ A / den y) :
    Integrable (Function.uncurry (fun y h => (u y : ℂ) * ker Q y h))
      (volume.prod volume) := by
  have hm : StronglyMeasurable (Function.uncurry fun y h => (u y : ℂ) * ker Q y h) :=
    (Complex.continuous_ofReal.comp (hu.1.comp continuous_fst)).stronglyMeasurable.mul
      (weak_meas_ker Q hQ)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun y => (hk y).const_mul (u y : ℂ)
  · apply (hu.2.norm.const_mul A).mono' hm.norm.integral_prod_right'.aestronglyMeasurable
    refine ae_of_all _ fun y => ?_
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [norm_mul, Complex.norm_real]
    rw [integral_const_mul, norm_div, Real.norm_of_nonneg (den_pos y).le]
    exact (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)).trans_eq (by ring)

theorem weak_sol_int (u Q : ℝ → ℂ) (hu : Continuous u) (hQ : Continuous Q)
    (M B : ℝ) (hm : ∀ y, M < |y| → Q y = 0) (hk : ∀ y, Integrable (ker u y))
    (hb : ∀ y, |y| ≤ M → (∫ h, ‖ker u y h‖) ≤ B) :
    Integrable (Function.uncurry (fun y h => ker u y h * Q y)) (volume.prod volume) := by
  have hm' : StronglyMeasurable (Function.uncurry fun y h => ker u y h * Q y) :=
    (weak_meas_ker u hu).mul (hQ.comp continuous_fst).stronglyMeasurable
  refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun y => (hk y).mul_const (Q y)
  · apply ((weak_compact_int Q hQ M hm).norm.const_mul B).mono'
      hm'.norm.integral_prod_right'.aestronglyMeasurable
    refine ae_of_all _ fun y => ?_
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [norm_mul]
    rw [integral_mul_const]
    by_cases hy : |y| ≤ M
    · exact mul_le_mul_of_nonneg_right (hb y hy) (norm_nonneg _)
    · simp [hm y (lt_of_not_ge hy)]

end HeatCheck
end

section
open Filter MeasureTheory Set
open scoped Topology

namespace HeatCheck

noncomputable def weakShape (h : ℝ) :=
  if |h| ≤ 1 then |h| ^ ((2:ℝ)-(1+alpha)) else |h| ^ (-(1+alpha))

theorem weak_shape_int : Integrable weakShape := by
  have hs : IntegrableOn weakShape (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have h : IntegrableOn (fun t : ℝ => t ^ ((2 : ℝ) - (1+alpha))) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num [alpha])
    exact h.congr_fun (fun t ht => by simp [weakShape, abs_of_pos ht.1, ht.2.le]) measurableSet_Ioo
  have hl : IntegrableOn weakShape (Ioi 1) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (-(1+alpha))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num [alpha]) zero_lt_one
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t ht
    have ht' : 1 < t := ht
    simp [weakShape, abs_of_pos (zero_lt_one.trans ht'), not_le.mpr ht']
  have hr : IntegrableOn weakShape (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
    exact hs.union hl
  have hn : IntegrableOn weakShape (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h : IntegrableOn weakShape (Ioi (-(0:ℝ))) := by simpa
    change IntegrableOn (fun t => weakShape t) (Iio 0)
    simpa [weakShape] using h.comp_neg_Iio
  simpa only [Iic_union_Ioi, integrableOn_univ] using hn.union hr

theorem weak_shift_bound (u : ℝ → ℂ) (y h M : ℝ) (hy : |y| ≤ M) (hh : 1 < |h|) :
    ‖u (y+h)‖ / |h| ^ (1+alpha) ≤ (2+|M|) ^ (1+alpha) * (‖u (y+h)‖ / den (y+h)) := by
  have h0 : 0 < |h| := zero_lt_one.trans hh
  have hden : den (y+h) ≤ (2+|M|) ^ (1+alpha) * |h| ^ (1+alpha) := by
    rw [den, ← Real.mul_rpow (by positivity) h0.le]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num [alpha])
    nlinarith [abs_add_le y h, le_abs_self M, mul_nonneg (abs_nonneg M) (sub_nonneg.mpr hh.le)]
  rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos h0 _) (den_pos _)]
  exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans_eq (by ring)

theorem weak_shape_bound (u : ℝ → ℂ) (hu : ContDiff ℝ 2 u) (M C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc (-M-1) (M+1), ‖u t‖ ≤ C ∧ ‖deriv (deriv u) t‖ ≤ C)
    (y : ℝ) (hy : |y| ≤ M) (h : ℝ) :
    ‖ker u y h‖ ≤ 2*C * weakShape h +
      (2+|M|) ^ (1+alpha) * (‖u (y+h)‖ / den (y+h) + ‖u (y-h)‖ / den (y-h)) := by
  have hrest : 0 ≤ (2+|M|) ^ (1+alpha) *
      (‖u (y+h)‖ / den (y+h) + ‖u (y-h)‖ / den (y-h)) := by
    have hp := den_pos (y+h)
    have hn := den_pos (y-h)
    positivity
  have hden := Real.rpow_nonneg (abs_nonneg h) (1+alpha)
  rw [ker, norm_div, Complex.norm_real, Real.norm_of_nonneg hden]
  obtain ⟨hym,hyp⟩ := abs_le.mp hy
  by_cases hh : |h| ≤ 1
  · apply le_add_of_le_of_nonneg _ hrest
    rw [weakShape, if_pos hh]
    by_cases hz : h = 0
    · simp [hz, Real.zero_rpow (show 1+alpha ≠ 0 by norm_num [alpha]),
        Real.zero_rpow (show (2:ℝ)-(1+alpha) ≠ 0 by norm_num [alpha])]
    rw [Real.rpow_sub (abs_pos.mpr hz), Real.rpow_two, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (secondDiff hu y h C hC hh ?_) hden
    intro t ht
    exact (hb t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  · have hg := lt_of_not_ge hh
    have h1 := weak_shift_bound u y h M hy hg
    have h2 := weak_shift_bound u y (-h) M hy (by rwa [abs_neg])
    rw [abs_neg, ← sub_eq_add_neg] at h2
    have h3 : ‖2 * u y‖ ≤ 2 * C := by
      rw [norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hb y ⟨by linarith, by linarith⟩).1 zero_le_two
    have h4 := (norm_sub_le (2 * u y - u (y+h)) (u (y-h))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    apply (div_le_div_of_nonneg_right h4 hden).trans
    rw [add_div, add_div, weakShape, if_neg hh, Real.rpow_neg (abs_nonneg _), ← div_eq_mul_inv,
      mul_add]
    linarith only [h1, h2, div_le_div_of_nonneg_right h3 hden]

theorem weak_local_bound (u : ℝ → ℂ) (hu : ContDiff ℝ 2 u) (M : ℝ)
    (hi : Integrable (fun y => ‖u y‖ / den y)) (hk : ∀ y, Integrable (ker u y)) :
    ∃ B : ℝ, ∀ y, |y| ≤ M → (∫ h, ‖ker u y h‖) ≤ B := by
  have hd : ContDiff ℝ 1 (deriv u) := ContDiff.deriv' hu
  have h₂ := hd.continuous_deriv le_rfl
  have hcompact : IsCompact (Icc (-M-1) (M+1)) := isCompact_Icc
  obtain ⟨C₁,h₁⟩ := hcompact.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨C₂,h₂⟩ := hcompact.exists_bound_of_continuousOn h₂.continuousOn
  let C := max (max C₁ C₂) 0
  let D := (2+|M|) ^ (1+alpha)
  let U := fun y => ‖u y‖ / den y
  have hb : ∀ t ∈ Icc (-M-1) (M+1), ‖u t‖ ≤ C ∧ ‖deriv (deriv u) t‖ ≤ C := by
    intro t ht
    exact ⟨(h₁ _ ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (h₂ _ ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  refine ⟨2*C * (∫ h, weakShape h) + D * ((∫ y, U y) + ∫ y, U y), ?_⟩
  intro y hy
  have hp : Integrable (fun h => U (y+h)) := hi.comp_add_left y
  have hn : Integrable (fun h => U (y-h)) := hi.comp_sub_left y
  have hs := weak_shape_int.const_mul (2*C)
  have hw : Integrable (fun h => D * (U (y+h) + U (y-h))) := (hp.add hn).const_mul D
  apply (integral_mono (hk y).norm (hs.fun_add hw) (fun h =>
    weak_shape_bound u hu M C (le_max_right _ _) hb y hy h)).trans_eq
  rw [integral_add hs hw, integral_const_mul, integral_const_mul, integral_add hp hn,
    integral_add_left_eq_self U y, integral_sub_left_eq_self U volume y]

end HeatCheck
end

section
open Filter MeasureTheory Set OMA.S_mo_503995
open scoped Topology

namespace HeatCheck

theorem spatial_ibp (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w) (s : ℝ) (hs : 0 < s)
    (Q : ℝ → ℂ) (hQ : Continuous Q) (M A : ℝ) (hm : ∀ y, M < |y| → Q y = 0)
    (hk : ∀ y, Integrable (ker Q y)) (hb : ∀ y, (∫ h, ‖ker Q y h‖) ≤ A / den y) :
    (∫ y, ((deriv (fun u => w u y) s : ℝ) : ℂ) * Q y) =
      -(∫ y, (w s y : ℂ) * ∫ h, ker Q y h) := by
  let u : ℝ → ℂ := fun y => (w s y : ℂ)
  have hu : ContDiff ℝ 2 u := by
    have hd : ContDiff ℝ 2 (w s) :=
      (hw.regular.of_le le_top).comp_contDiff
        (f := fun y => (s, y)) (contDiff_const.prodMk contDiff_id)
        (fun y => ⟨hs.le, Set.mem_univ y⟩)
    exact Complex.ofRealCLM.contDiff.comp hd
  have he : ∀ y, ker u y = fun h => (fractionalKernel (3/2) (w s) y h : ℂ) := by
    intro y
    funext h
    simp only [u, ker, fractionalKernel, alpha, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hu' (y : ℝ) : Integrable (ker u y) := by
    rw [he]
    exact (hw.equation s hs y).1.ofReal
  have hi : Integrable (fun y => ‖u y‖ / den y) := by
    have h : Integrable (fun y => w s y / den y) := hw.slices s hs
    apply h.norm.congr
    refine ae_of_all _ fun y => ?_
    simp only [u, Complex.norm_real, norm_div, Real.norm_of_nonneg (den_pos y).le]
  obtain ⟨B, hB⟩ := weak_local_bound u hu M hi hu'
  have hl := weak_sol_int u Q hu.continuous hQ M B hm hu' hB
  have hr := weak_tests_int (w s) (even_good w hw s hs) Q hQ A hk hb
  have heq (y : ℝ) : ((deriv (fun t => w t y) s : ℝ) : ℂ) = -(∫ h, ker u y h) := by
    rw [eq_neg_of_add_eq_zero_left (hw.equation s hs y).2, he,
      integral_complex_ofReal, Complex.ofReal_neg]
  simp_rw [heq, neg_mul, ← integral_mul_const, ← integral_const_mul]
  rw [integral_neg, integral_integral_swap hl, integral_integral_swap hr]
  apply congrArg Neg.neg
  exact integral_congr_ae (ae_of_all _ (weak_fixed u Q hu.continuous hQ M hm))

end HeatCheck
end

section
open MeasureTheory Set Filter
open scoped Topology

namespace HeatCheck

noncomputable def weakWt (w : ℝ → ℝ → ℝ) (s y : ℝ) : ℂ :=
  ((deriv (fun u => w u y) s : ℝ) : ℂ)

noncomputable def weakFlux (w : ℝ → ℝ → ℝ) (Q T : ℝ → ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ y, weakWt w s y * Q s y + (w s y : ℂ) * T s y

theorem weak_wt_cont (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w)
    (r t : ℝ) (hr : 0 < r) :
    ContinuousOn (Function.uncurry (weakWt w)) (Icc r t ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ halfPlane := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hd := (hw.regular.fderivWithin (m := ⊤) hu le_top).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hsub : Icc r t ×ˢ (univ : Set ℝ) ⊆ halfPlane :=
    fun _ hp => ⟨hr.le.trans hp.1.1, hp.2⟩
  apply (Complex.continuous_ofReal.comp_continuousOn (hd.continuousOn.mono hsub)).congr
  rintro ⟨s,y⟩ h
  have hs : 0 < s := hr.trans_le h.1.1
  have hline : HasDerivAt (fun u : ℝ => (u,y)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hstay : ∀ᶠ u in 𝓝 s, (u,y) ∈ halfPlane := by
    filter_upwards [Ici_mem_nhds hs] with u hu using ⟨hu, mem_univ y⟩
  have hh := (hw.regular.differentiableOn (by simp) (s,y) (hsub h)).hasFDerivWithinAt
  exact congrArg Complex.ofReal (hh.comp_hasDerivAt_of_eq s hline hstay rfl).deriv

theorem weak_slice {g : ℝ → ℝ → ℂ} {r t s : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc r t ×ˢ univ)) (hs : s ∈ Icc r t) :
    Continuous (g s) :=
  hg.comp_continuous (f := fun y : ℝ => (s,y))
    (continuous_const.prodMk continuous_id) (fun _ => ⟨hs, mem_univ _⟩)

theorem weak_ftc (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w) (r t : ℝ) (hr : 0 < r)
    (hrt : r < t) (Q T : ℝ → ℝ → ℂ)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc r t ×ˢ univ))
    (hT : ContinuousOn (Function.uncurry T) (Icc r t ×ˢ univ))
    (M : ℝ) (hm : ∀ s ∈ Icc r t, ∀ y, M < |y| → Q s y = 0 ∧ T s y = 0)
    (hd : ∀ s ∈ Icc r t, ∀ y, HasDerivAt (fun u => Q u y) (T s y) s) :
    IntegrableOn (weakFlux w Q T) (Ioc r t) ∧
    (∫ s in Ioc r t, weakFlux w Q T s) =
    (∫ y, (w t y : ℂ) * Q t y) - (∫ y, (w r y : ℂ) * Q r y) := by
  let D (s y : ℝ) := weakWt w s y * Q s y + (w s y : ℂ) * T s y
  let P (s y : ℝ) := (w s y : ℂ) * Q s y
  have hsub : Icc r t ×ˢ (univ : Set ℝ) ⊆ halfPlane :=
    fun _ hp => ⟨hr.le.trans hp.1.1, hp.2⟩
  have hc := Complex.continuous_ofReal.comp_continuousOn (hw.regular.continuousOn.mono hsub)
  have hcD : ContinuousOn (Function.uncurry D) (Icc r t ×ˢ univ) :=
    ((weak_wt_cont w hw r t hr).mul hQ).add (hc.mul hT)
  have hcP : ContinuousOn (Function.uncurry P) (Icc r t ×ˢ univ) := hc.mul hQ
  have hDF (s : ℝ) (hs : s ∈ Icc r t) :
      (∫ y in Icc (-M) M, D s y) = weakFlux w Q T s := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
    have hh := hm s hs y (lt_of_not_ge (fun h => hy (abs_le.mp h)))
    simp only [D, hh.1, hh.2, mul_zero, add_zero]
  have hPF (s : ℝ) (hs : s ∈ Icc r t) :
      (∫ y in Icc (-M) M, P s y) = ∫ y, P s y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
    have hh := hm s hs y (lt_of_not_ge (fun h => hy (abs_le.mp h)))
    simp only [P, hh.1, mul_zero]
  have hpint (s : ℝ) (hs : s ∈ Icc r t) :
      Integrable (P s) (volume.restrict (Icc (-M) M)) := (weak_slice hcP hs).integrableOn_Icc
  have hint : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc r t)).prod (volume.restrict (Icc (-M) M))) := by
    rw [Measure.prod_restrict]
    have hcc : ContinuousOn (Function.uncurry D) (Icc r t ×ˢ Icc (-M) M) :=
      hcD.mono (fun _ hp => ⟨hp.1, mem_univ _⟩)
    exact (hcc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun _ hp => ⟨Ioc_subset_Icc_self hp.1, hp.2⟩)
  have hftc (y : ℝ) : (∫ s in r..t, D s y) = P t y - P r y := by
    have hdc : ContinuousOn (fun s => D s y) (Icc r t) :=
      hcD.comp (f := fun s : ℝ => (s,y)) (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hs => ⟨hs, mem_univ _⟩)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => P s y) _ (hdc.intervalIntegrable_of_Icc hrt.le)
    intro s hs
    rw [uIcc_of_le hrt.le] at hs
    have hsa := (time_analytic w hw.regular y).analyticAt (Ici_mem_nhds (hr.trans_le hs.1))
    exact hsa.differentiableAt.hasDerivAt.ofReal_comp.fun_mul (hd s hs y)
  constructor
  · exact hint.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hDF s (Ioc_subset_Icc_self hs)))
  · have hint' := hint
    rw [← uIoc_of_le hrt.le] at hint'
    have ht' := right_mem_Icc.mpr hrt.le
    have hr' := left_mem_Icc.mpr hrt.le
    calc
      _ = ∫ s in Ioc r t, ∫ y in Icc (-M) M, D s y :=
        setIntegral_congr_fun measurableSet_Ioc (fun s hs => (hDF s (Ioc_subset_Icc_self hs)).symm)
      _ = ∫ y in Icc (-M) M, P t y - P r y := by
        rw [← intervalIntegral.integral_of_le hrt.le, intervalIntegral_integral_swap hint']
        simp_rw [hftc]
      _ = _ := by
        rw [integral_sub (hpint t ht') (hpint r hr'), hPF t ht', hPF r hr']

end HeatCheck
end

section
open Filter MeasureTheory Set
open scoped Topology

namespace HeatCheck

noncomputable def weakErr (Q T : ℝ → ℝ → ℂ) (s y : ℝ) :=
  T s y - ∫ h, ker (Q s) y h

theorem weak_flux_eq (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w)
    (r t : ℝ) (hr : 0 < r) (Q T : ℝ → ℝ → ℂ)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc r t ×ˢ univ))
    (hT : ContinuousOn (Function.uncurry T) (Icc r t ×ˢ univ))
    (s : ℝ) (hs : s ∈ Icc r t) (M A : ℝ)
    (hm : ∀ y, M < |y| → Q s y = 0 ∧ T s y = 0)
    (hk : ∀ y, Integrable (ker (Q s) y)) (hb : ∀ y, (∫ h, ‖ker (Q s) y h‖) ≤ A / den y) :
    weakFlux w Q T s = ∫ y, (w s y : ℂ) * weakErr Q T s y := by
  have hs' := hr.trans_le hs.1
  have hq := weak_slice hQ hs
  have ht := weak_slice hT hs
  have hgood := even_good w hw s hs'
  have hi : Integrable (fun y => weakWt w s y * Q s y) :=
    weak_compact_int _ ((weak_slice (weak_wt_cont w hw r t hr) hs).mul hq) M
      (by intro y hy; rw [(hm y hy).1, mul_zero])
  have hi' : Integrable (fun y => (w s y : ℂ) * T s y) :=
    weak_compact_int _ ((Complex.continuous_ofReal.comp hgood.1).mul ht) M
      (by intro y hy; rw [(hm y hy).2, mul_zero])
  have hi'' : Integrable (fun y => (w s y : ℂ) * ∫ h, ker (Q s) y h) := by
    have h := (weak_tests_int _ hgood _ hq A hk hb).integral_prod_left
    simpa only [Function.uncurry, integral_const_mul] using h
  have ibp : (∫ y, weakWt w s y * Q s y) = -(∫ y, (w s y : ℂ) * ∫ h, ker (Q s) y h) :=
    spatial_ibp w hw s hs' (Q s) hq M A (fun y hy => (hm y hy).1) hk hb
  rw [weakFlux, integral_add hi hi', ibp]
  unfold weakErr
  simp_rw [mul_sub]
  rw [integral_sub hi' hi'', sub_eq_add_neg, add_comm]

theorem weak_err_bound (w : ℝ → ℝ → ℝ) (Q T : ℝ → ℝ → ℂ) (s A y : ℝ)
    (hT : ‖T s y‖ ≤ A / den y)
    (hb : (∫ h, ‖ker (Q s) y h‖) ≤ A / den y) :
    ‖(w s y : ℂ) * weakErr Q T s y‖ ≤ (A + A) * ‖w s y / den y‖ := by
  apply weak_weight_bound
  rw [add_div]
  exact (norm_sub_le _ _).trans (add_le_add hT ((norm_integral_le_integral_norm _).trans hb))

theorem weak_err_sm (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w)
    (Q T : ℝ → ℝ → ℂ) (s : ℝ) (hs : 0 < s) (hq : Continuous (Q s)) (ht : Continuous (T s)) :
    StronglyMeasurable (fun y => (w s y : ℂ) * weakErr Q T s y) :=
  (Complex.continuous_ofReal.comp (continuous_slice _ hw.regular s hs)).stronglyMeasurable.mul
    (ht.stronglyMeasurable.sub ((weak_meas_ker _ hq).integral_prod_right (ν := volume)))

theorem weak_flux_bound (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w)
    (Q T : ℝ → ℝ → ℂ) (s A C : ℝ) (hs : 0 < s) (hA : 0 ≤ A)
    (hC : (∫ y, ‖w s y / den y‖) ≤ C)
    (hq : Continuous (Q s)) (ht : Continuous (T s))
    (hT : ∀ y, ‖T s y‖ ≤ A / den y)
    (hb : ∀ y, (∫ h, ‖ker (Q s) y h‖) ≤ A / den y) :
    ‖∫ y, (w s y : ℂ) * weakErr Q T s y‖ ≤ (A+A)*C := by
  have hg : Integrable (fun y => (A+A) * ‖w s y / den y‖) :=
    ((even_good w hw s hs).2.norm.const_mul _)
  have hb' := fun y => weak_err_bound w Q T s A y (hT y) (hb y)
  have hi := hg.mono' (weak_err_sm w hw Q T s hs hq ht).aestronglyMeasurable (ae_of_all _ hb')
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono hi.norm hg hb').trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hC (add_nonneg hA hA)

end HeatCheck
end

section
open Filter MeasureTheory Set
open scoped Topology

namespace HeatCheck

/-- Test first with compact support, then remove it by dominated convergence
in space at fixed time and finally in time. No weighted continuity at time zero
is required. -/
theorem weak_duality (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w) (r t C : ℝ)
    (hr : 0 < r) (hrt : r < t) (hC : ∀ s ∈ Icc r t, (∫ y, ‖w s y / den y‖) ≤ C)
    (q : ℝ → ℝ → ℂ) (hq : WeakTests q r t) :
    (∫ y, (w t y : ℂ) * q t y) = ∫ y, (w r y : ℂ) * q r y := by
  obtain ⟨Q,T,A,hm,hQ,hT,hd,hl⟩ := hq
  have hri := left_mem_Icc.mpr hrt.le
  have hti := right_mem_Icc.mpr hrt.le
  have hA : 0 ≤ A := by
    simpa only [zero_mul] using (le_div_iff₀ (den_pos 0)).mp
      ((norm_nonneg _).trans (hd 0 r hri 0).2.2.1)
  have hFTC (n : ℕ) : IntegrableOn (weakFlux w (Q n) (T n)) (Ioc r t) ∧
      (∫ s in Ioc r t, weakFlux w (Q n) (T n) s) =
      (∫ y, (w t y : ℂ) * Q n t y) - (∫ y, (w r y : ℂ) * Q n r y) := by
    obtain ⟨M,hM⟩ := hm n
    exact weak_ftc w hw r t hr hrt _ _ (hQ n) (hT n) M hM
      (fun s hs y => (hd n s hs y).1)
  have hflux (n : ℕ) (s : ℝ) (hs : s ∈ Icc r t) :
      weakFlux w (Q n) (T n) s = ∫ y, (w s y : ℂ) * weakErr (Q n) (T n) s y := by
    obtain ⟨M,hM⟩ := hm n
    exact weak_flux_eq w hw r t hr _ _ (hQ n) (hT n) s hs M A (hM s hs)
      (fun y => (hd n s hs y).2.1) (fun y => (hd n s hs y).2.2.2.2)
  have hpoint (s : ℝ) (hs : s ∈ Icc r t) :
      Tendsto (fun n => weakFlux w (Q n) (T n) s) atTop (𝓝 0) := by
    have hpos := hr.trans_le hs.1
    have hb : Integrable (fun y => (A+A) * ‖w s y / den y‖) :=
      (even_good w hw s hpos).2.norm.const_mul _
    simp_rw [hflux _ s hs]
    rw [← integral_zero ℝ ℂ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence _ ?_ hb ?_ ?_
    · exact fun n => (weak_err_sm w hw _ _ s hpos
        (weak_slice (hQ n) hs) (weak_slice (hT n) hs)).aestronglyMeasurable
    · exact fun n => ae_of_all _ fun y =>
        weak_err_bound w _ _ s A y (hd n s hs y).2.2.2.1 (hd n s hs y).2.2.2.2
    · refine ae_of_all _ fun y => ?_
      simpa only [weakErr, mul_zero, Pi.zero_apply] using ((hl s hs y).2.const_mul (w s y : ℂ))
  have hlim : Tendsto (fun n => ∫ s in Ioc r t, weakFlux w (Q n) (T n) s) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℂ (μ := volume.restrict (Ioc r t))]
    refine tendsto_integral_of_dominated_convergence (fun _ => (A+A)*C)
      (fun n => (hFTC n).1.aestronglyMeasurable) (integrableOn_const ?_) ?_ ?_
    · simp [Real.volume_Ioc]
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      have hs := Ioc_subset_Icc_self hs'
      rw [hflux n s hs]
      exact weak_flux_bound w hw _ _ s A C (hr.trans_le hs.1) hA (hC s hs)
        (weak_slice (hQ n) hs) (weak_slice (hT n) hs)
        (fun y => (hd n s hs y).2.2.2.1) (fun y => (hd n s hs y).2.2.2.2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using
        hpoint s (Ioc_subset_Icc_self hs)
  have hend (s : ℝ) (hs : s ∈ Icc r t) :
      Tendsto (fun n => ∫ y, (w s y : ℂ) * Q n s y) atTop
        (𝓝 (∫ y, (w s y : ℂ) * q s y)) := by
    have hgood := even_good w hw s (hr.trans_le hs.1)
    refine tendsto_integral_of_dominated_convergence (fun y => A * ‖w s y / den y‖)
      ?_ (hgood.2.norm.const_mul _) ?_ ?_
    · exact fun n => ((Complex.continuous_ofReal.comp hgood.1).mul
        (weak_slice (hQ n) hs)).aestronglyMeasurable
    · exact fun n => ae_of_all _ fun y => weak_weight_bound _ _ A y (hd n s hs y).2.2.1
    · exact ae_of_all _ fun y => (hl s hs y).1.const_mul (w s y : ℂ)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((hend t hti).sub (hend r hri))
  exact hlim.congr (fun n => (hFTC n).2)

end HeatCheck
end

section
open MeasureTheory Filter Topology FourierTransform

namespace HeatCheck

private theorem integrable_invden : Integrable (fun x => 1 / den x) := by
  have h : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1 + alpha))) :=
    integrable_one_add_norm (by simp [alpha])
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only [den]
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), one_div]

/-- Away from the origin the kernel is O(t) times the weight. -/
theorem K_tail_weight (c : ℝ) (hTail : EdgeBound c) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 < t → ∀ y : ℝ, δ ≤ |y| →
      ‖K c t y‖ ≤ D * t * (1 / den y) := by
  obtain ⟨C,hC,h⟩ := hTail 1 le_rfl
  let B := 1/δ + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨C * B^(1+alpha), by positivity, fun t ht y hy => ?_⟩
  have hy' := hδ.trans_le hy
  have hden : den y ≤ B^(1+alpha) * |y|^(1+alpha) := by
    unfold den
    rw [← Real.mul_rpow hB.le hy'.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num [alpha])
    unfold B
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact add_le_add_left (one_le_div hδ |>.mpr hy) _
  have hk := h (t : ℂ) ht (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]) y
    (abs_pos.mp hy')
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hk
  refine hk.trans ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (den_pos y)]
  exact (mul_le_mul_of_nonneg_left hden (mul_pos hC ht).le).trans_eq (by ring)

theorem K_fixed_weight (c : ℝ) (hc : 0 < c) (hTail : EdgeBound c) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, ‖K c t y‖ ≤ C * (1 / den y) := by
  obtain ⟨D,hD,he⟩ := K_tail_weight c hTail 1 zero_lt_one
  obtain ⟨M,hM⟩ := K_bound c hc t ht
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM t le_rfl 0)
  refine ⟨M * den 1 + D * t, add_pos_of_nonneg_of_pos
    (mul_nonneg hM' (den_pos _).le) (mul_pos hD ht), fun y => ?_⟩
  rcases le_total 1 |y| with hy|hy
  · exact (he t ht y hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hM' (den_pos _).le)) (div_nonneg zero_le_one (den_pos _).le))
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ (den_pos _)]
    have hh : den y ≤ den 1 := den_mono (by simpa using hy)
    exact (mul_le_mul (hM t le_rfl y) hh (den_pos _).le hM').trans
      (le_add_of_nonneg_right (mul_pos hD ht).le)

theorem K_real_integrable (c : ℝ) (hc : 0 < c) (hTail : EdgeBound c) (t : ℝ) (ht : 0 < t) :
    Integrable (K c t) := by
  obtain ⟨C,_,h⟩ := K_fixed_weight c hc hTail t ht
  exact (integrable_invden.const_mul C).mono'
    (K_smooth c hc t ht).continuous.aestronglyMeasurable (ae_of_all _ h)

/-- The mass equals 2π, since the defining integral does not include 1/(2π). -/
theorem K_mass (c : ℝ) (hc : 0 < c) (hTail : EdgeBound c) (t : ℝ) (ht : 0 < t) :
    (∫ x, K c t x) = mass := by
  let g := damp c t
  have hgi : Integrable g := by
    simpa only [wave, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, g] using
      K_integrand c hc t ht 0
  have hgc : Continuous g := by
    have hf := fourier_freq_cont c
    unfold g damp
    fun_prop
  have he : 𝓕⁻ g = fun y : ℝ => K c t ((2 * Real.pi) * y) := by
    funext y
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, K]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only [wave, g, smul_eq_mul]
    rw [show (-2 * Real.pi * ξ * -y : ℝ) = (2 * Real.pi * y) * ξ by ring, Complex.ofReal_mul]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfi : Integrable (𝓕⁻ g) := by
    rw [he]
    exact (K_real_integrable c hc hTail t ht).comp_mul_left' hpi.ne'
  have hfi' : Integrable (𝓕 g) := by
    have h : Integrable (fun y => 𝓕⁻ g (-y)) := hfi.comp_neg
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using h
  have hm := hgi.fourier_fourierInv_eq hfi' (hgc.continuousAt (x := 0))
  rw [Real.fourier_real_eq_integral_exp_smul, he] at hm
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hm
  have hg0 : g 0 = 1 := by
    simp [g, damp, freq, Real.zero_rpow (show alpha ≠ 0 by norm_num [alpha])]
  rw [hg0, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hpi), Complex.real_smul,
    Complex.ofReal_inv] at hm
  have heq := congrArg (fun u : ℂ => ((2 * Real.pi : ℝ) : ℂ) * u) hm
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpi.ne'), mul_one] at heq
  simpa [mass] using heq


theorem K_scale (c : ℝ) (a : ℝ) (ha : 0 < a) (y : ℝ) :
    K c (a ^ alpha : ℝ) (a*y) = a⁻¹ • K c 1 y := by
  unfold K
  rw [← abs_of_pos (inv_pos.mpr ha), ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only [wave,damp,freq]
  rw [abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg ξ), Complex.ofReal_mul,
    Complex.ofReal_mul]
  congr 2
  · push_cast; ring
  · push_cast
    ring

/-- The absolute mass is finite and independent of positive time. -/
theorem K_norm_mass (c : ℝ) (t : ℝ) (ht : 0 < t) :
    (∫ x, ‖K c t x‖) = ∫ x, ‖K c 1 x‖ := by
  let a := t ^ alpha⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have he : a ^ alpha = t := Real.rpow_inv_rpow ht.le (by norm_num [alpha])
  have hs (x : ℝ) : ‖K c t (a*x)‖ = |a⁻¹| * ‖K c 1 x‖ := by
    have h := K_scale c a ha x
    rw [he] at h
    rw [h, norm_smul, Real.norm_eq_abs]
  apply mul_left_cancel₀ (abs_pos.mpr (inv_ne_zero ha.ne')).ne'
  rw [← smul_eq_mul, ← Measure.integral_comp_mul_left (fun x => ‖K c t x‖) a,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hs)

theorem K_conv_integrable (c : ℝ) (hc : 0 < c) (hTail : EdgeBound c) (t : ℝ)
    (ht : 0 < t) (q : ℝ → ℝ) (hq : GoodSlice q) (x : ℝ) :
    Integrable (fun y : ℝ => (q y : ℂ) * K c t (y+x)) := by
  obtain ⟨C,hC,h⟩ := K_fixed_weight c hc hTail t ht
  have hcont : Continuous (fun y : ℝ => (q y : ℂ) * K c t (y+x)) :=
    (Complex.continuous_ofReal.comp hq.1).mul
      ((K_smooth c hc t ht).continuous.comp (continuous_id.add continuous_const))
  refine (hq.2.norm.const_mul (C * den x)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, Complex.norm_real, norm_div, Real.norm_eq_abs (den y),
    abs_of_pos (den_pos _)]
  refine (mul_le_mul_of_nonneg_left ((h (y+x)).trans
    (mul_le_mul_of_nonneg_left (inv_den_shift x y) hC.le)) (norm_nonneg _)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring


/-- The local error is controlled by the uniform L¹ norm, while outside a
fixed neighborhood of the evaluation point the error is O(t) in weighted L¹. -/
theorem approx_id (c : ℝ) (hc : 0 < c) (hTail : EdgeBound c) : ApproxIdentity c := by
  intro q hq x
  let N := ∫ y, ‖K c 1 y‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := (ε / 2) / (N + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  have hηN : η * N < ε / 2 := by
    have hh : η * (N + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hη]
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp
    (hq.1.continuousAt (x := -x)) η hη
  obtain ⟨D,hD,hfar⟩ := K_tail_weight c hTail δ hδ
  let W := fun y => ‖q y / den y‖ + ‖q (-x)‖ * (1 / den y)
  have hW : Integrable W := hq.2.norm.add (integrable_invden.const_mul _)
  have hW0 (y : ℝ) : 0 ≤ W y := add_nonneg (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (div_nonneg zero_le_one (den_pos _).le))
  let B := fun t => D*t*den x
  have hB : Tendsto (fun t => B t * ∫ y, W y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [B,mul_zero,zero_mul] using
      (((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)).const_mul D).mul_const (den x)).mul_const
        (∫ y, W y)
  filter_upwards [eventually_mem_nhdsWithin, hB.eventually (gt_mem_nhds (half_pos hε))]
    with t ht hBt
  change 0 < t at ht
  change B t * (∫ y, W y) < ε/2 at hBt
  have hA := (K_real_integrable c hc hTail t ht).comp_add_right x
  let U := fun y => η * ‖K c t (y+x)‖
  let V := fun y => B t * W y
  have hU : Integrable U := hA.norm.const_mul η
  have hV : Integrable V := hW.const_mul (B t)
  have hUeq : (∫ y, U y) = η * N := by
    unfold U N
    rw [integral_const_mul, integral_add_right_eq_self (fun y => ‖K c t y‖) x, K_norm_mass c t ht]
  have hVeq : (∫ y, V y) = B t * ∫ y, W y := by unfold V; rw [integral_const_mul]
  rw [dist_eq_norm, convK, mul_comm mass, ← K_mass c hc hTail t ht,
    ← integral_add_right_eq_self (K c t) x, ← integral_const_mul,
    ← integral_sub (K_conv_integrable c hc hTail t ht q hq x) (hA.const_mul _)]
  have hmaj : ∀ y : ℝ, ‖(q y : ℂ) * K c t (y+x) - (q (-x) : ℂ) * K c t (y+x)‖ ≤
      U y + V y := by
    intro y
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real]
    rcases lt_or_ge |y+x| δ with hy|hy
    · have hqη : ‖q y - q (-x)‖ < η := by
        rw [← dist_eq_norm]
        apply hsmall
        simpa [Real.dist_eq] using hy
      have hV0 : 0 ≤ V y := mul_nonneg (mul_nonneg (mul_pos hD ht).le (den_pos _).le) (hW0 _)
      exact (mul_le_mul_of_nonneg_right hqη.le (norm_nonneg _)).trans
        (le_add_of_nonneg_right hV0)
    · have hU0 : 0 ≤ U y := mul_nonneg hη.le (norm_nonneg _)
      apply le_add_of_nonneg_of_le hU0
      refine (mul_le_mul (norm_sub_le _ _) ((hfar t ht (y+x) hy).trans
        (mul_le_mul_of_nonneg_left (inv_den_shift x y) (mul_pos hD ht).le))
          (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
      unfold V B W
      rw [norm_div, Real.norm_eq_abs (den y), abs_of_pos (den_pos _)]
      simp only [div_eq_mul_inv]
      ring
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hU.add hV) (ae_of_all _ hmaj)) ?_
  rw [show (∫ y, (U + V) y) = (∫ y, U y) + (∫ y, V y) from integral_add hU hV, hUeq, hVeq]
  linarith only [hηN,hBt]

end HeatCheck
end

section
open Filter Topology Set MeasureTheory
namespace HeatCheck
noncomputable section

/-- Rescaling the positive frequency variable by w² makes the 3/2 power
polynomial in w. This avoids a branch cut in our deformation parameter. -/
def turnExp (x : ℝ) (z w : ℂ) (r : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I * w^2 * r - z * w^3 * (r ^ alpha : ℝ))

def turnSum (n : ℕ) (x : ℝ) (z w : ℂ) : ℂ :=
  (w^2)^(n+1) * ∫ r : ℝ in Ioi 0, (r:ℂ)^n * turnExp x z w r

theorem turn_majorant (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → Real.exp (A*r-B*r^alpha) ≤ D * Real.exp (-r) := by
  let L := (A+1)/B
  refine ⟨Real.exp ((A+1)*L^2), Real.exp_pos _, ?_⟩
  intro r hr
  rw [← Real.exp_add, Real.exp_le_exp]
  by_cases h : r ≤ L^2
  · have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ A+1 by positivity)
    linarith only [hm, show 0 ≤ B*r^alpha by positivity]
  · have hu : L ≤ Real.sqrt r := (Real.le_sqrt_of_sq_le (le_of_not_ge h))
    have hL : A+1 ≤ B * Real.sqrt r := by
      rw [mul_comm]
      exact (div_le_iff₀ hB).mp hu
    have hα : r^alpha = Real.sqrt r * r := by
      rw [Real.sqrt_eq_rpow, show alpha = 1 / (2 : ℝ) + 1 by norm_num [alpha],
        Real.rpow_add_one hr.ne']
    rw [hα]
    linarith only [mul_le_mul_of_nonneg_right hL hr.le,
      show 0 ≤ (A+1)*L^2 by positivity]

theorem turn_bound (x : ℝ) (z w : ℂ) (hw : ‖w‖ ≤ 2)
    (hzw : z.re/2 ≤ (z*w^3).re) (r : ℝ) (hr : 0 < r) :
    ‖turnExp x z w r‖ ≤ Real.exp (4*|x| * r-z.re/2*r^alpha) := by
  have hu : ((x : ℂ) * Complex.I * w ^ 2).re ≤ 4*|x| := by
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      mul_one, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) (abs_nonneg _)
  rw [turnExp, Complex.norm_exp, Real.exp_le_exp, Complex.sub_re,
    Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  exact sub_le_sub (mul_le_mul_of_nonneg_right hu hr.le)
    (mul_le_mul_of_nonneg_right hzw (by positivity))

def turnDiff (x : ℝ) (z w : ℂ) (r : ℝ) : ℂ :=
  turnExp x z w r * ((x : ℂ) * Complex.I * ((2:ℂ) * w) * r -
    z * ((3:ℂ) * w^2) * (r^alpha : ℝ))

theorem turn_hasDeriv (x : ℝ) (z w : ℂ) (r : ℝ) :
    HasDerivAt (fun v => turnExp x z v r) (turnDiff x z w r) w := by
  have h := ((((hasDerivAt_pow 2 w).const_mul ((x:ℂ)*Complex.I)).mul_const (r:ℂ)).sub
    (((hasDerivAt_pow 3 w).const_mul z).mul_const ((r^alpha : ℝ) : ℂ))).cexp
  simpa [turnExp, turnDiff] using h

theorem turn_diff_bound (x : ℝ) (z w : ℂ) (hw : ‖w‖ ≤ 2) (r : ℝ) (hr : 0 < r) :
    ‖turnDiff x z w r‖ ≤ ‖turnExp x z w r‖ * (4*|x| * r + 12*‖z‖*r^alpha) := by
  rw [turnDiff, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    apply mul_le_mul_of_nonneg_right _ hr.le
    rw [mul_one, mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r ^ alpha)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_comm (12:ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) (norm_nonneg _)

theorem turn_decay (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ => r^a * Real.exp (-r)) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul, one_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := a) (p := 1) (b := 1)
      (by linarith) one_pos one_pos)

theorem turn_integrable (n : ℕ) (x : ℝ) (z w : ℂ) (hz : 0 < z.re)
    (hw : ‖w‖ ≤ 2) (hzw : z.re/2 ≤ (z*w^3).re) :
    IntegrableOn (fun r : ℝ => (r:ℂ)^n * turnExp x z w r) (Ioi 0) := by
  obtain ⟨D, _, hD⟩ := turn_majorant (4*|x|) (z.re/2) (by positivity) (by positivity)
  refine ((turn_decay n (Nat.cast_nonneg n)).const_mul D).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold turnExp
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    have hr0 := mem_Ioi.mp hr
    change ‖(r:ℂ)^n * turnExp x z w r‖ ≤ D * (r ^ (n:ℝ) * Real.exp (-r))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Real.rpow_natCast, mul_left_comm D]
    exact mul_le_mul_of_nonneg_left ((turn_bound x z w hw hzw r hr0).trans (hD r hr0))
      (by positivity)

theorem turn_analytic (n : ℕ) (x : ℝ) (z : ℂ) (hz : 0 < z.re)
    (U : Set ℂ) (hU : IsOpen U) (hbound : ∀ w ∈ U, ‖w‖ ≤ 2 ∧ z.re/2 ≤ (z*w^3).re) :
    AnalyticOnNhd ℂ (turnSum n x z) U := by
  let F := fun (w : ℂ) (r : ℝ) => (r:ℂ)^n * turnExp x z w r
  let F' := fun (w : ℂ) (r : ℝ) => (r:ℂ)^n * turnDiff x z w r
  obtain ⟨D, hDp, hD⟩ := turn_majorant (4*|x|) (z.re/2) (by positivity) (by positivity)
  let B := fun r : ℝ =>
    D*(4*|x|) * (r^((n:ℝ)+1) * Real.exp (-r)) +
    D*(12*‖z‖) * (r^((n:ℝ)+alpha) * Real.exp (-r))
  have hB : IntegrableOn B (Ioi 0) := by
    exact ((turn_decay ((n:ℝ)+1) (by positivity)).const_mul (D*(4*|x|))).add
      ((turn_decay ((n:ℝ)+alpha) (by unfold alpha; positivity)).const_mul (D*(12*‖z‖)))
  have hb : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ w ∈ U, ‖F' w r‖ ≤ B r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    have hr0 := mem_Ioi.mp hr
    intro w hw
    obtain ⟨hw2, hzw⟩ := hbound w hw
    have h₁ := (turn_bound x z w hw2 hzw r hr0).trans (hD r hr0)
    have h₂ := (turn_diff_bound x z w hw2 r hr0).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))
    dsimp only [F', B]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one, Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hr0.le n)).trans ?_
    exact le_of_eq (by ring)
  have hm (w : ℂ) : Measurable (F w) := by dsimp [F, turnExp]; fun_prop
  have hm' (w : ℂ) : Measurable (F' w) := by dsimp [F', turnDiff, turnExp]; fun_prop
  refine DifferentiableOn.analyticOnNhd ?_ hU
  intro w hw
  have hi := turn_integrable n x z w hz (hbound w hw).1 (hbound w hw).2
  have hg := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := B) (μ := volume.restrict (Ioi (0:ℝ)))
    (hU.mem_nhds hw) (Eventually.of_forall fun v => (hm v).aestronglyMeasurable)
    hi (hm' w).aestronglyMeasurable hb hB
    (ae_of_all _ fun r v _ => (turn_hasDeriv x z v r).const_mul ((r:ℂ)^n))).2
  exact ((show DifferentiableAt ℂ (fun u : ℂ => (u^2)^(n+1)) w by fun_prop).mul
    hg.differentiableAt).differentiableWithinAt

end
end HeatCheck
end

section
open Filter Topology Set MeasureTheory
namespace HeatCheck
noncomputable section

/-- On the positive real axis the deformation is just a change of variable. -/
theorem turn_real (n : ℕ) (x : ℝ) (z : ℂ) (a : ℝ) (ha : 0 < a) :
    turnSum n x z a = turnSum n x z 1 := by
  have ha2 : 0 < a^2 := by positivity
  have ha3 : (a^2)^alpha = a^3 := by
    rw [← Real.rpow_natCast_mul ha.le 2, show (↑(2:ℕ) : ℝ)*alpha = ↑(3:ℕ) by norm_num [alpha],
      Real.rpow_natCast]
  let f := fun r : ℝ => (r : ℂ)^n * turnExp x z 1 r
  have hs := integral_comp_mul_left_Ioi' f 0 ha2
  rw [mul_zero] at hs
  calc
    turnSum n x z a = (a^2) • ∫ r in Ioi (0:ℝ), f (a^2 * r) := by
      rw [turnSum, ← integral_const_mul, ← integral_smul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have he : turnExp x z 1 (a^2*r) = turnExp x z a r := by
        unfold turnExp
        rw [Real.mul_rpow ha2.le (mem_Ioi.mp hr).le, ha3, Complex.ofReal_mul,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
        congr 1
        ring
      dsimp only [f]
      rw [he, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
        mul_pow, pow_succ]
      ring
    _ = ∫ r in Ioi (0:ℝ), f r := hs
    _ = turnSum n x z 1 := by simp only [turnSum, one_pow, one_mul, f]

/-- Analytic continuation gives the same integral on the entire disk. -/
theorem turn_eq (n : ℕ) (x : ℝ) (z : ℂ) (hz : 0 < z.re)
    (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ w ∈ Metric.ball (1:ℂ) δ, ‖w‖ ≤ 2 ∧ z.re/2 ≤ (z*w^3).re)
    (w : ℂ) (hw : w ∈ Metric.ball (1:ℂ) δ) :
    turnSum n x z w = turnSum n x z 1 := by
  have ha := turn_analytic n x z hz _ Metric.isOpen_ball hbound
  refine ha.eqOn_of_preconnected_of_mem_closure (g := fun _ => turnSum n x z 1)
    analyticOnNhd_const (convex_ball _ _).isPreconnected (Metric.mem_ball_self hδ) ?_ hw
  have ht : Tendsto (fun a : ℝ => (a:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (s := Ioi 1) (x := 1)).tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h1 := mem_Ioi.mp ha
  refine ⟨turn_real n x z a (by linarith), ?_⟩
  simp [h1.ne']

/-- The same disk works for every time in the designated sector. -/
theorem turn_disk (M : ℝ) (hM : 1 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ M*z.re →
      ∀ w ∈ Metric.ball (1:ℂ) δ, ‖w‖ ≤ 2 ∧ z.re/2 ≤ (z*w^3).re := by
  have hM0 : 0 < M := by linarith
  have hopen : IsOpen {w : ℂ | ‖w‖ < 2 ∧ ‖1-w^3‖ < 1/(2*M)} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (show Continuous (fun w : ℂ => ‖1-w^3‖) by fun_prop) continuous_const)
  have hm : (1 : ℂ) ∈ {w : ℂ | ‖w‖ < 2 ∧ ‖1-w^3‖ < 1/(2*M)} := by
    simp only [mem_ofPred_eq, norm_one, one_pow, sub_self, norm_zero]
    exact ⟨one_lt_two, by positivity⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen (1:ℂ) hm
  refine ⟨δ, hδ, ?_⟩
  intro z hz hs w hw
  obtain ⟨hw2, hw3⟩ := hb hw
  refine ⟨hw2.le, ?_⟩
  have h : z.re - (z*w^3).re ≤ z.re/2 := by
    calc
      _ = (z*(1-w^3)).re := by rw [mul_sub, mul_one, Complex.sub_re]
      _ ≤ ‖z*(1-w^3)‖ := Complex.re_le_norm _
      _ ≤ M*z.re * (1/(2*M)) := by
        rw [norm_mul]
        exact mul_le_mul hs hw3.le (norm_nonneg _) (by positivity)
      _ = z.re/2 := by field_simp
  linarith

theorem turn_point (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    ∃ w ∈ Metric.ball (1:ℂ) δ, ((x : ℂ) * Complex.I * w^2).re = -(δ*|x|) := by
  have h (a : ℝ) (ha : |a| < δ) : 1 + (a:ℂ) * Complex.I ∈ Metric.ball (1:ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact ha
  have h' (a : ℝ) :
      ((x : ℂ) * Complex.I * (1 + (a:ℂ) * Complex.I)^2).re = -(2*a*x) := by
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  rcases le_total 0 x with hx | hx
  · refine ⟨_, h (δ/2) (by rw [abs_of_pos (by positivity)]; linarith), ?_⟩
    rw [h', abs_of_nonneg hx]
    ring
  · refine ⟨_, h (-(δ/2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith), ?_⟩
    rw [h', abs_of_nonpos hx]
    ring

end
end HeatCheck
end

section
open Set MeasureTheory
namespace HeatCheck
noncomputable section

theorem neg_exp_linear (u : ℂ) (hu : 0 ≤ u.re) :
    ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖u‖ := by
  by_cases h : ‖-u‖ ≤ 1
  · simpa only [norm_neg] using Complex.norm_exp_sub_one_le h
  have hx : ‖Complex.exp (-u)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hu
  rw [norm_neg] at h
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

theorem turn_sub (n : ℕ) (x : ℝ) (z w : ℂ) (hw : ‖w‖ ≤ 2)
    (hzw : 0 ≤ (z*w^3).re) (r : ℝ) (hr : 0 < r) (a : ℂ)
    (ha : a = (x:ℂ)*Complex.I*w^2) :
    ‖(r:ℂ)^n * turnExp x z w r - (r:ℂ)^n * Complex.exp (a * r)‖ ≤
      (16*‖z‖) * (r ^ ((n:ℝ)+alpha) * Real.exp (a.re * r)) := by
  let u : ℂ := z*w^3 * (r^alpha : ℝ)
  have hu : 0 ≤ u.re := by
    rw [show u = z*w^3 * (r^alpha : ℝ) by rfl, Complex.re_mul_ofReal]
    exact mul_nonneg hzw (by positivity)
  have hu' : ‖u‖ ≤ ‖z‖ * 8 * r^alpha := by
    dsimp only [u]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < r^alpha by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hw 3).trans (by norm_num)) (norm_nonneg _)) (by positivity)
  have hdef : turnExp x z w r = Complex.exp (a * r) * Complex.exp (-u) := by
    rw [turnExp, ha, sub_eq_add_neg, Complex.exp_add]
  rw [hdef, ← mul_sub, ← mul_sub_one, norm_mul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp,
    Complex.re_mul_ofReal, Real.rpow_add hr, Real.rpow_natCast]
  have hh := (neg_exp_linear u hu).trans (mul_le_mul_of_nonneg_left hu' (by norm_num))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (Real.exp_pos (a.re*r)).le) (pow_nonneg hr.le n)).trans ?_
  exact le_of_eq (by ring)

theorem decay_integrable_aux (n : ℕ) (a : ℂ) (ha : a.re < 0) :
    IntegrableOn (fun r : ℝ => (r:ℂ)^n * Complex.exp (a*r)) (Ioi 0) := by
  have hu := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos (neg_pos.mpr ha)
  refine Integrable.mono' hu (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mem_Ioi.mp hr),
    Complex.norm_exp, Complex.re_mul_ofReal, Real.rpow_natCast, Real.rpow_one, neg_neg]

def turnConst (n : ℕ) (δ : ℝ) : ℝ :=
  4^(n+1) * 16 * Real.Gamma ((n:ℝ)+alpha+1) / δ^((n:ℝ)+1+alpha)

theorem turnConst_pos (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : 0 < turnConst n δ := by
  have h := Real.Gamma_pos_of_pos (by unfold alpha; positivity : 0 < (n:ℝ)+alpha+1)
  unfold turnConst
  positivity

theorem turn_est (n : ℕ) (x : ℝ) (hx : x ≠ 0) (z : ℂ) (hz : 0 < z.re)
    (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ w ∈ Metric.ball (1:ℂ) δ, ‖w‖ ≤ 2 ∧ z.re/2 ≤ (z*w^3).re)
    (w : ℂ) (hw : w ∈ Metric.ball (1:ℂ) δ)
    (a : ℂ) (ha : a = (x:ℂ)*Complex.I*w^2) (ha' : a.re = -(δ*|x|)) :
    ‖turnSum n x z 1 - (w^2)^(n+1) * (∫ r : ℝ in Ioi 0, (r:ℂ)^n * Complex.exp (a*r))‖ ≤
      turnConst n δ * ‖z‖ / |x| ^ ((n:ℝ)+1+alpha) := by
  have hp := abs_pos.mpr hx
  obtain ⟨hw2, hzw⟩ := hbound w hw
  have han : a.re < 0 := by rw [ha']; exact neg_neg_of_pos (by positivity)
  rw [← turn_eq n x z hz δ hδ hbound w hw, turnSum, ← mul_sub,
    ← integral_sub (turn_integrable n x z w hz hw2 hzw) (decay_integrable_aux n a han),
    norm_mul, norm_pow, norm_pow]
  have hpow : (‖w‖^2)^(n+1) ≤ (4:ℝ)^(n+1) :=
    pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (norm_nonneg _) hw2 2).trans (by norm_num)) _
  have hs : -1 < (n:ℝ)+alpha := by unfold alpha; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : 0 < δ * |x| := by positivity
  have hmaj := (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hb).const_mul (16*‖z‖)
  refine (mul_le_mul hpow (norm_integral_le_of_norm_le hmaj ?_)
    (norm_nonneg _) (by positivity)).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    have h := turn_sub n x z w hw2 (by linarith) r hr a ha
    rw [ha'] at h
    simpa only [Real.rpow_one] using h
  · rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow one_pos hs hb, div_one,
      div_one, div_one, mul_one, Real.rpow_neg hb.le, Real.mul_rpow hδ.le hp.le,
      show (n:ℝ)+alpha+1 = (n:ℝ)+1+alpha by ring]
    unfold turnConst
    rw [show (n:ℝ)+alpha+1 = (n:ℝ)+1+alpha by ring, mul_inv]
    exact le_of_eq (by ring)

end
end HeatCheck
end

section
open Set MeasureTheory
namespace HeatCheck

/-- Splitting into positive and negative frequencies matches the two
deformations, with opposite signs in the derivative multipliers. -/
theorem turn_split (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.re) (x : ℝ) (n : ℕ) :
    (∫ ξ : ℝ, ((ξ : ℂ)*Complex.I)^n * (wave x ξ * damp c z ξ)) =
      Complex.I^n * turnSum n x (z*c) 1 + (-Complex.I)^n * turnSum n (-x) (z*c) 1 := by
  let f := fun ξ : ℝ => ((ξ : ℂ)*Complex.I)^n * (wave x ξ * damp c z ξ)
  have hs : (∫ ξ : ℝ, f ξ) = (∫ r in Ioi 0, f r) + ∫ r in Ioi 0, f (-r) := by
    rw [← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (K_iter_integrand c hc z hz n x),
      compl_Ioi, integral_comp_neg_Ioi, neg_zero]
  change (∫ ξ : ℝ, f ξ) = _
  rw [hs]
  have he (y : ℝ) (r : ℝ) (hr : 0 < r) :
      wave y r * damp c z r = turnExp y (z*c) 1 r := by
    rw [wave, damp, ← Complex.exp_add, turnExp, freq, abs_of_pos hr, Complex.ofReal_mul]
    congr 1
    ring
  simp only [turnSum, one_pow, one_mul, ← integral_const_mul]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only [f]
    rw [he x r hr, mul_pow]
    ring
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hw : wave x (-r) = wave (-x) r := by
      simp [wave]
    have hd : damp c z (-r) = damp c z r := by simp [damp, freq]
    dsimp only [f]
    rw [hw, hd, he (-x) r hr, Complex.ofReal_neg, neg_mul, ← mul_neg, mul_pow]
    ring

theorem turn_cancel (n : ℕ) (J x : ℂ) (hx : x ≠ 0) :
    Complex.I^n * (J / (x*Complex.I)^(n+1)) +
    (-Complex.I)^n * (J / (-x*Complex.I)^(n+1)) = 0 := by
  have h (a : ℂ) (ha : a ≠ 0) :
      a^n * (J / (x*a)^(n+1)) = J / (x^(n+1)*a) := by
    rw [mul_pow, pow_succ a n]
    field_simp
  rw [neg_mul, ← mul_neg, h _ Complex.I_ne_zero, h _ (neg_ne_zero.mpr Complex.I_ne_zero),
    mul_neg, div_neg, add_neg_cancel]

theorem turn_half (n : ℕ) (J : ℂ)
    (hJ : ∀ a : ℂ, a.re < 0 →
      (∫ r : ℝ in Ioi 0, (r:ℂ)^n * Complex.exp (a*r)) = J / a^(n+1))
    (x : ℝ) (hx : x ≠ 0) (z : ℂ) (hz : 0 < z.re)
    (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ w ∈ Metric.ball (1:ℂ) δ, ‖w‖ ≤ 2 ∧ z.re/2 ≤ (z*w^3).re) :
    ‖turnSum n x z 1 - J / ((x:ℂ)*Complex.I)^(n+1)‖ ≤
      turnConst n δ * ‖z‖ / |x| ^ ((n:ℝ)+1+alpha) := by
  obtain ⟨w, hw, ha⟩ := turn_point δ hδ x
  have han : ((x:ℂ)*Complex.I*w^2).re < 0 := by rw [ha]; exact neg_neg_of_pos (by positivity)
  have hw0 : w ≠ 0 := by rintro rfl; simp at han
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have h := turn_est n x hx z hz δ hδ hbound w hw _ rfl ha
  rw [hJ _ han, mul_pow ((x:ℂ)*Complex.I)] at h
  have hcancel : (w^2)^(n+1) * (J / (((x:ℂ)*Complex.I)^(n+1) * (w^2)^(n+1))) =
      J / ((x:ℂ)*Complex.I)^(n+1) := by
    have hi := Complex.I_ne_zero
    field_simp
  rw [hcancel] at h
  exact h

end HeatCheck
end

section
open MeasureTheory Filter Topology Set
namespace HeatCheck

theorem decay_moments (n : ℕ) : ∃ J : ℂ, ∀ a : ℂ, a.re < 0 →
    (∫ r : ℝ in Set.Ioi 0, (r : ℂ)^n * Complex.exp (a * r)) = J / a^(n+1) := by
  induction n with
  | zero =>
    refine ⟨-1, fun a ha => ?_⟩
    simpa using integral_exp_mul_complex_Ioi ha 0
  | succ n ih =>
    obtain ⟨J,hJ⟩ := ih
    refine ⟨-J * ((n+1:ℕ):ℂ), fun a ha => ?_⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    let F := fun (k : ℕ) (z : ℂ) (r : ℝ) => (r : ℂ)^k * Complex.exp (z*r)
    let μ := volume.restrict (Ioi (0 : ℝ))
    let G := fun (k : ℕ) (r : ℝ) => r ^ k * Real.exp (-(-a.re/2)*r)
    let U := {z : ℂ | z.re < a.re/2}
    have hU : U ∈ 𝓝 a := (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show a.re < a.re/2 by linarith)
    have hm (k : ℕ) (z : ℂ) : AEStronglyMeasurable (F k z) μ :=
      (show Continuous (F k z) by unfold F; fun_prop).aestronglyMeasurable
    have hi (k : ℕ) : Integrable (G k) μ := by
      simpa [G,μ, IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (p:=1) (s:=(k:ℝ)) (b:=-a.re/2) (by linarith [(Nat.cast_nonneg (α:=ℝ) k)]) (by norm_num) (by linarith)
    have hb (k : ℕ) : ∀ᵐ r ∂μ, ∀ z ∈ U, ‖F k z r‖ ≤ G k r := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
      intro z hz
      change z.re < a.re/2 at hz
      change 0 < r at hr
      simp only [F, G, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      gcongr
      linarith
    have hd (r : ℝ) (z : ℂ) : HasDerivAt (fun x => F n x r) (F (n+1) z r) z := by
      convert ((((hasDerivAt_id' z).mul_const (r:ℂ)).cexp).const_mul ((r:ℂ)^n)) using 1
      all_goals try rfl
      simp only [F, pow_succ]
      ring
    have hda := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F n) (F' := F (n+1)) (bound := G (n+1)) hU (Eventually.of_forall (hm n))
      ((hi n).mono' (hm n a) ((hb n).mono fun r h => h a (mem_of_mem_nhds hU)))
      (hm (n+1) a) (hb (n+1)) (hi (n+1)) (ae_of_all _ fun r z _ => hd r z)).2
    have hdb : HasDerivAt (fun z : ℂ => J / z^(n+1)) (-J * ((n+1:ℕ):ℂ) / a^(n+1+1)) a := by
      convert (hasDerivAt_const a J).div ((hasDerivAt_id' a).pow (n+1)) (pow_ne_zero _ ha0) using 1
      all_goals try rfl
      simp [pow_succ]
      field_simp
    refine (hda.congr_of_eventuallyEq ?_).unique hdb
    filter_upwards [hU] with z hz
    exact (hJ z (lt_trans hz (by linarith : a.re/2 < 0))).symm
end HeatCheck
end

section
open Set MeasureTheory
namespace HeatCheck

/-- The two undamped moments cancel. After rotating by a sector-dependent
amount, the remaining integral gains exactly the power alpha at infinity. -/
theorem K_tail (c : ℝ) (hc : 0 < c) (M : ℝ) (hM : 1 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ M * z.re →
      ∀ x : ℝ, x ≠ 0 →
        ‖∫ ξ : ℝ, ((ξ : ℂ)*Complex.I)^n * (wave x ξ * damp c z ξ)‖ ≤
          C * ‖z‖ / |x| ^ ((n : ℝ)+1+alpha) := by
  obtain ⟨δ,hδ,hdisk⟩ := turn_disk M hM
  obtain ⟨J,hJ⟩ := decay_moments n
  have hC := turnConst_pos n δ hδ
  refine ⟨2 * turnConst n δ * c, by positivity, ?_⟩
  intro z hz hs x hx
  have hz' : 0 < (z*c).re := by rw [Complex.re_mul_ofReal]; positivity
  have hs' : ‖z*c‖ ≤ M*(z*c).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Complex.re_mul_ofReal,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs hc.le
  have hbound := hdisk _ hz' hs'
  have h₁ := turn_half n J hJ x hx (z*c) hz' δ hδ hbound
  have h₂ := turn_half n J hJ (-x) (neg_ne_zero.mpr hx) (z*c) hz' δ hδ hbound
  rw [abs_neg, Complex.ofReal_neg] at h₂
  have hsum := turn_cancel n J x (by exact_mod_cast hx)
  have hid : Complex.I^n * turnSum n x (z*c) 1 + (-Complex.I)^n * turnSum n (-x) (z*c) 1 =
        Complex.I^n * (turnSum n x (z*c) 1 - J / ((x:ℂ)*Complex.I)^(n+1)) +
        (-Complex.I)^n * (turnSum n (-x) (z*c) 1 - J / (-(x:ℂ)*Complex.I)^(n+1)) := by
    rw [mul_sub, mul_sub, sub_add_sub_comm, hsum, sub_zero]
  rw [turn_split c hc z hz x n, hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, one_mul]
  refine (add_le_add h₁ h₂).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  exact le_of_eq (by ring)

end HeatCheck
end

section
namespace HeatCheck

theorem edge_bound (c : ℝ) (hc : 0 < c) : EdgeBound c := by
  intro M hM
  simpa only [K, Nat.cast_zero, zero_add, pow_zero, one_mul] using K_tail c hc M hM 0

theorem den_large (n : ℕ) (y : ℝ) (hy : 1 ≤ |y|) :
    den y ≤ den 1 * |y| ^ ((n:ℝ)+1+alpha) := by
  calc
    den y ≤ ((1+|(1:ℝ)|)*|y|)^(1+alpha) := by
      unfold den
      apply Real.rpow_le_rpow (by positivity) _ (by unfold alpha; norm_num)
      rw [abs_one]
      linarith
    _ ≤ den 1 * |y| ^ ((n:ℝ)+1+alpha) := by
      rw [Real.mul_rpow (by positivity) (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (den_pos 1).le

/-- Fourier absolute convergence controls bounded spatial intervals. Away
from those intervals, the rotated integral gives the weighted decay. -/
theorem sector_bound (c : ℝ) (hc : 0 < c) : SectorBound c := by
  intro M δ hM hδ n
  obtain ⟨A,hA⟩ := K_iter_bound c hc δ hδ n
  obtain ⟨B,hB,ht⟩ := K_tail c hc M hM n
  have hC : 0 < max A B := hB.trans_le (le_max_right _ _)
  refine ⟨max A B * den 1, mul_pos hC (den_pos _), ?_⟩
  intro z hz hs y
  have hz0 := hδ.trans_le hz
  rw [le_div_iff₀ (den_pos y)]
  rcases le_total |y| 1 with hy | hy
  · have hd : den y ≤ den 1 := den_mono (by rwa [abs_one])
    have hlocal := (hA z hz y).trans (le_max_left A B)
    exact (mul_le_mul hlocal hd (den_pos _).le hC.le).trans
      (le_mul_of_one_le_right (mul_pos hC (den_pos _)).le (le_add_of_nonneg_right (norm_nonneg _)))
  · have hp : 0 < |y| := one_pos.trans_le hy
    have htail := ht z hz0 hs y (abs_pos.mp hp)
    rw [← K_iter c hc z hz0 n y, le_div_iff₀ (by positivity)] at htail
    refine (mul_le_mul_of_nonneg_left (den_large n y hy) (norm_nonneg _)).trans ?_
    rw [← mul_assoc, mul_right_comm, mul_right_comm (max A B)]
    exact mul_le_mul_of_nonneg_right (htail.trans (mul_le_mul (le_max_right A B)
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) hC.le)) (den_pos _).le

end HeatCheck
end

section
open Filter Topology MeasureTheory Set
namespace HeatCheck

/-- Duality after a positive regularization, then removal of that regularization. -/
theorem evolve_on_interval (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w) (r t C : ℝ)
    (hr : 0 < r) (hrt : r < t) (hC : ∀ s ∈ Icc r t, (∫ y, ‖w s y / den y‖) ≤ C)
    (x : ℝ) : evolved cHeat (w r) r x t = (w t x : ℂ) := by
  have hB := sector_bound cHeat cHeat_pos
  have hleft := approx_id cHeat cHeat_pos (edge_bound cHeat cHeat_pos) (w t)
    (even_good w hw t (hr.trans hrt)) x
  rw [hw.even t x] at hleft
  have hpath : Tendsto (fun ε : ℝ => ((t+ε-r : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((t:ℂ) - r)) := by
    have hc : Continuous (fun ε : ℝ => ((t+ε-r : ℝ) : ℂ)) := by fun_prop
    simpa only [add_zero, Complex.ofReal_sub] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hp : 0 < ((t : ℂ) - r).re := by simpa using hrt
  have hright := (conv_analytic cHeat cHeat_pos hB (w r) (even_good w hw r hr)
    x _ hp).continuousAt.tendsto.comp hpath
  have heq : (fun ε : ℝ => convK cHeat (w t) ε x) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => convK cHeat (w r) ((t+ε-r : ℝ) : ℂ) x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := weak_duality w hw r t C hr hrt hC _ (kernel_tests hB r t ε x hr hrt hε)
    simpa only [convK, add_sub_cancel_left] using h
  have ht := tendsto_nhds_unique (hleft.congr' heq) hright
  unfold evolved
  rw [← ht, mul_div_cancel_left₀ _ mass_ne]

theorem local_propagation : LocalPropagation := by
  intro w hw r b C hr _ _ hi
  have hB := sector_bound cHeat cHeat_pos
  have hq := even_good w hw r hr
  refine ⟨evolved cHeat (w r) r 0, evolved_analytic cHeat cHeat_pos hB (w r) hq r 0,
    ?_, evolved_growth cHeat hB (w r) hq r hr⟩
  intro t ht
  exact evolve_on_interval w hw r t C hr ht.1 (fun s hs => hi s ⟨hs.1,hs.2.trans ht.2.le⟩) 0

/-- Real analyticity propagates a slice formula to every later positive time. -/
theorem evolution (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w) (t : ℝ) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ r < t ∧ ∀ x u : ℝ, r < u →
      evolved cHeat (w r) r x u = (w u x : ℂ) := by
  obtain ⟨r,b,C,hr,hb,hbt,_,hi⟩ := hw.intervals t ht
  refine ⟨r, hr, hb.trans hbt, ?_⟩
  intro x
  let W := evolved cHeat (w r) r x
  have ha := evolved_analytic cHeat cHeat_pos (sector_bound cHeat cHeat_pos)
    (w r) (even_good w hw r hr) r x
  have hf : AnalyticOnNhd ℝ (fun s : ℝ => W s) (Ioi r) := by
    intro s hs
    exact ((ha s hs).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt s)
  have hg : AnalyticOnNhd ℝ (fun s : ℝ => (w s x : ℂ)) (Ioi r) := by
    intro s hs
    have h := (time_analytic w hw.regular x).analyticAt (Ici_mem_nhds (hr.trans hs))
    exact (Complex.ofRealCLM.analyticAt _).comp h
  obtain ⟨a,hra,hab⟩ := exists_between hb
  have heq : (fun s : ℝ => W s) =ᶠ[𝓝 a] (fun s : ℝ => (w s x : ℂ)) := by
    filter_upwards [Ioo_mem_nhds hra hab] with s hs
    exact evolve_on_interval w hw r s C hr hs.1 (fun y hy => hi y ⟨hy.1,hy.2.trans hs.2.le⟩) x
  exact fun u hu => hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioi
    (show a ∈ Ioi r from hra) heq hu
end HeatCheck
end

section
namespace HeatCheck

/-- The regularity of the slice justifies taking real spatial derivatives
through the complex embedding and a fixed multiplier. -/
theorem slice_deriv (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w)
    (t : ℝ) (ht : 0 < t) (a : ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => a * (w t y : ℂ)) x =
      a * ((iteratedDeriv n (w t) x : ℝ) : ℂ) := by
  have hc : ContDiff ℝ ⊤ (w t) := by
    have hi : ContDiff ℝ ⊤ (fun y : ℝ => (t, y)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.mp (hw.regular.comp hi.contDiffOn
      (fun y _ => ⟨ht.le, Set.mem_univ _⟩))
  induction n generalizing x with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    have hd := hc.differentiable_iteratedDeriv n (by simp) x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    exact (hd.hasDerivAt.ofReal_comp.const_mul a).deriv

end HeatCheck
end

section
open MeasureTheory Set Filter
open scoped Topology

namespace HeatCheck

/-- Absolute convergence of a twisted horizontal side at any complex order with
real part greater than one. -/
theorem hankel_ray_integrable (F : ℂ → ℂ) (hf : StripData F) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : |y| = edge) :
    IntegrableOn (fun x : ℝ => twist F s ((x : ℂ) + y * Complex.I)) (Ioi 0) := by
  have hπ := hy.le.trans edge_lt.le
  obtain ⟨C, hC⟩ := hf.growth
  have hc : ContinuousOn (fun x : ℝ => twist F s ((x : ℂ) + y * Complex.I))
      (Ioi 0) := by
    unfold twist
    exact ((strip_ray_cont F hf y hy.ge hπ).mono Ioi_subset_Ici_self).mul (by fun_prop)
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).const_mul
    (C * Real.exp (s.im * y))).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [twist, norm_mul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right (hC x y (le_of_lt hx) hy.ge hπ)
    (Real.exp_pos _).le).trans ?_
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.mul_im, mul_zero, sub_zero, zero_add, add_zero, mul_one]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

/-- Split a translated ray into one bounded segment and the original ray. -/
theorem hankel_split_ray (f : ℝ → ℂ) (a : ℝ) (ha : a ≤ 0)
    (hc : ContinuousOn f (Icc a 0)) (hi : IntegrableOn f (Ioi 0)) :
    (∫ x : ℝ in a..0, f x) + (∫ x : ℝ in Ioi 0, f x) =
      ∫ x : ℝ in Ioi 0, f (x + a) := by
  have hdis : Disjoint (Ioc a 0) (Ioi 0) :=
    disjoint_left.mpr fun _ h1 h2 => (not_lt_of_ge h1.2) h2
  rw [intervalIntegral.integral_of_le ha, ← setIntegral_union hdis measurableSet_Ioi
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hi, Ioc_union_Ioi_eq_Ioi ha,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi a).indicator f) a]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_left]

/-- Translate a logarithmic contour to the left through a strip on which its
integrand is holomorphic. The finite rectangle accounts for the two added
segments on the rays. -/
theorem hankel_translate (F G : ℂ → ℂ) (s : ℂ) (a : ℝ) (c : ℂ) (ha : a ≤ 0)
    (hd : ∀ z : ℂ, z.re ∈ Icc a 0 → DifferentiableAt ℂ (twist F s) z)
    (hi : ∀ y : ℝ, |y| = edge →
      IntegrableOn (fun x : ℝ => twist F s ((x : ℂ) + y * Complex.I)) (Ioi 0))
    (htrans : ∀ z : ℂ, twist F s (z + a) = c * twist G s z) :
    contour F s = c * contour G s := by
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (twist F s) ⟨a, -edge⟩ ⟨0, edge⟩ (by
      intro z hz
      have h : z.re ∈ uIcc a 0 := hz.1
      rw [uIcc_of_le ha] at h
      exact (hd z h).differentiableWithinAt)
  simp only [Complex.ofReal_zero, zero_add, smul_eq_mul] at rect
  have hv : (∫ y : ℝ in -edge..edge, twist F s ((a : ℂ) + y * Complex.I)) =
      c * vertical G s := by
    unfold vertical
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [add_comm, htrans]
  have hseg (y : ℝ) (hy : |y| = edge) :
      (∫ x : ℝ in a..0, twist F s ((x : ℂ) + y * Complex.I)) + horizontal F y s =
       c * horizontal G y s := by
    have hc : ContinuousOn (fun x : ℝ => twist F s ((x : ℂ) + y * Complex.I))
        (Icc a 0) := by
      intro x hx
      have h := (hd ((x : ℂ) + y * Complex.I) (by simpa using hx)).continuousAt
      have hc' : Continuous (fun x : ℝ => (x : ℂ) + y * Complex.I) := by fun_prop
      exact (h.comp (f := fun x : ℝ => (x : ℂ) + y * Complex.I)
        hc'.continuousAt).continuousWithinAt
    unfold horizontal
    rw [hankel_split_ray _ a ha hc (hi y hy), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only
    rw [Complex.ofReal_add, add_right_comm, htrans]
  have hmi := congrArg (fun u : ℂ => Complex.I * u) rect
  simp only [mul_zero, mul_sub, mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I,
    neg_one_mul] at hmi
  have lo := hseg (-edge) (by rw [abs_neg, abs_of_pos edge_pos])
  have up := hseg edge (abs_of_pos edge_pos)
  unfold contour
  unfold vertical at *
  linear_combination -hmi + Complex.I * lo - Complex.I * up + hv


/-- Shrinking the physical radius amounts to a real translation in logarithmic
coordinates. Its exponential prefactor is retained in the unnormalized contour. -/
theorem contour_radius (V : ℂ → ℂ) (R : ℝ) (hv : PathData V R)
    (hd : ∀ z : ℂ, ‖z‖ < 2*R → DifferentiableAt ℂ V z)
    (t : ℝ) (ht : 0 ≤ t) (htR : t < R)
    (s : ℂ) (hs : 1 < s.re) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    contour (lifted V R t) s =
      Complex.exp (s * Real.log (R / r)) * contour (lifted V r t) s := by
  let a := -Real.log (R / r)
  have ha : a ≤ 0 := neg_nonpos.mpr (Real.log_nonneg ((one_le_div hr).mpr hrR))
  have hR := hv.pos
  refine hankel_translate _ _ _ a _ ha ?_
    (hankel_ray_integrable _ (lifted_strip V R hv t ht htR.le) s hs) ?_
  · intro z hz
    have hnorm : ‖(t : ℂ) + logTime R z‖ < 2*R := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, logTime_size R hR]
      have hmul := mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.mpr hz.2)
      linarith
    have hc : Differentiable ℂ (fun u => (t : ℂ) + logTime R u) := by
      unfold logTime
      fun_prop
    exact ((hd _ hnorm).comp (f := fun u => (t : ℂ) + logTime R u) z (hc z)).mul
      ((differentiableAt_id.const_mul (-s)).cexp)
  · intro z
    have hscale : (R : ℂ) * Complex.exp (a : ℂ) = r := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      dsimp only [a]
      rw [Real.exp_neg, Real.exp_log (div_pos hR hr), inv_div,
        mul_div_cancel₀ _ hR.ne']
    have htime : logTime R (z + a) = logTime r z := by
      unfold logTime
      rw [Complex.exp_add, ← hscale]
      ring
    have htw : -s * (z + (a : ℂ)) = s * Real.log (R / r) + -s * z := by
      dsimp only [a]
      rw [Complex.ofReal_neg]
      ring
    unfold twist lifted
    rw [htime, htw, Complex.exp_add]
    ring

/-- A real positive radius may be used for the entire exponential multiplier. -/
theorem hankel_exp_path (R : ℝ) (hR : 0 < R) :
    PathData (fun z => Complex.exp (-z)) R := by
  refine ⟨hR, fun z _ => ?_, fun z _ => ?_, ⟨1, zero_le_one, ?_⟩,
    ⟨Real.exp (2*R), (Real.exp_pos _).le, ?_⟩⟩
  · fun_prop
  · fun_prop
  · intro z hz _
    rw [Complex.norm_exp, Complex.neg_re, one_mul]
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · intro z hz
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr ((neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz))

/-- The radius change for an exponential is available in either direction. -/
theorem hankel_exp_ratio (R r : ℝ) (hR : 0 < R) (hr : 0 < r)
    (s : ℂ) (hs : 1 < s.re) :
    contour (fun z => Complex.exp (-logTime R z)) s =
      Complex.exp (s * Real.log (R / r)) *
        contour (fun z => Complex.exp (-logTime r z)) s := by
  have ordered (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A) :
      contour (fun z => Complex.exp (-logTime A z)) s =
      Complex.exp (s * Real.log (A / B)) *
        contour (fun z => Complex.exp (-logTime B z)) s := by
    have h := contour_radius _ A (hankel_exp_path A hA) (fun z _ => by fun_prop)
      0 le_rfl hA s hs B hB hBA
    have he (D : ℝ) : lifted (fun z => Complex.exp (-z)) D 0 =
        (fun z => Complex.exp (-logTime D z)) := by
      funext z
      simp only [lifted, Complex.ofReal_zero, zero_add]
    rw [he, he] at h
    exact h
  rcases le_total r R with h|h
  · exact ordered R r hR hr h
  rw [ordered r R hr hR h, ← mul_assoc, ← Complex.exp_add,
    ← mul_add, ← Complex.ofReal_add, Real.log_div hR.ne' hr.ne', Real.log_div hr.ne' hR.ne',
    sub_add_sub_cancel, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

/-- Scaling in frequency introduces exactly the real power of the multiplier.
This identity needs no special values of the Gamma function. -/
theorem contour_exp_scale (R : ℝ) (hR : 0 < R) (s : ℝ) (hs : 1 < s)
    (l : ℝ) (hl : 0 < l) :
    contour (fun z => Complex.exp (-logTime R z * (l : ℂ))) (s : ℂ) =
      ((l ^ s : ℝ) : ℂ) * contour (fun z => Complex.exp (-logTime R z)) (s : ℂ) := by
  have htime (z : ℂ) : -logTime R z * (l : ℂ) = -logTime (R * l) z := by
    unfold logTime
    rw [Complex.ofReal_mul]
    ring
  simp_rw [htime]
  rw [hankel_exp_ratio _ R (mul_pos hR hl) hR s hs, mul_div_cancel_left₀ _ hR.ne',
    Real.rpow_def_of_pos hl, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm (s : ℂ)]

end HeatCheck
end

section
namespace HeatCheck

/-- The constant multiplier has zero twisted contour at real order above one.
Use two radii, since the integrand itself does not change with the radius. -/
theorem hankel_const_zero (s : ℝ) (hs : 1 < s) :
    contour (fun _ => 1) (s : ℂ) = 0 := by
  have hv : PathData (fun _ => 1) 2 := by
    refine ⟨by norm_num, fun z _ => ?_, fun z _ => ?_,
      ⟨1, zero_le_one, ?_⟩, ⟨1, zero_le_one, ?_⟩⟩
    · fun_prop
    · fun_prop
    · intro z _ _
      rw [norm_one, one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · intro z _
      exact norm_one.le
  have h := contour_radius _ 2 hv (fun z _ => by fun_prop) 0 le_rfl (by norm_num)
    s hs 1 one_pos (by norm_num)
  let M := contour (fun _ => 1) (s : ℂ)
  change M = Complex.exp ((s : ℂ) * Real.log (2 / 1)) * M at h
  rw [div_one, mul_comm (s : ℂ), ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have hp := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (zero_lt_one.trans hs)
  by_contra hne
  have he : ((2 ^ s : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hne (h.symm.trans (one_mul M).symm)
  exact hp.ne' (by exact_mod_cast he)

/-- Include the zero frequency without appealing to almost-everywhere equality. -/
theorem contour_exp_scale_nonneg (R : ℝ) (hR : 0 < R) (s : ℝ) (hs : 1 < s)
    (l : ℝ) (hl : 0 ≤ l) :
    contour (fun z => Complex.exp (-logTime R z * (l : ℂ))) (s : ℂ) =
      ((l ^ s : ℝ) : ℂ) * contour (fun z => Complex.exp (-logTime R z)) (s : ℂ) := by
  rcases hl.eq_or_lt with h|h
  · subst l
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Real.zero_rpow (zero_lt_one.trans hs).ne', zero_mul] using hankel_const_zero s hs
  exact contour_exp_scale R hR s hs l h

/-- For the exponent 3/2, the order 4k/3 gives an even integral power of frequency. -/
theorem hankel_freq_power (c : ℝ) (hc : 0 ≤ c) (ξ : ℝ) (k : ℕ) :
    (freq c ξ) ^ ((4 / 3 : ℝ) * k) = c ^ ((4 / 3 : ℝ) * k) * ξ ^ (2 * k) := by
  unfold freq alpha
  rw [Real.mul_rpow hc (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _),
    show (3 / 2 : ℝ) * (4 / 3 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul, sq_abs, pow_mul ξ]

theorem contour_freq (R : ℝ) (hR : 0 < R) (c : ℝ) (hc : 0 ≤ c) (ξ : ℝ)
    (k : ℕ) (hk : 0 < k) :
    contour (fun z => damp c (logTime R z) ξ) (4 / 3 * (k : ℂ)) =
      ((c ^ ((4 / 3 : ℝ) * k) : ℝ) : ℂ) * (ξ : ℂ) ^ (2 * k) *
        contour (fun z => Complex.exp (-logTime R z)) (4 / 3 * (k : ℂ)) := by
  have hs : 1 < (4 / 3 : ℝ) * k := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h := contour_exp_scale_nonneg R hR _ hs (freq c ξ)
    (mul_nonneg hc (Real.rpow_nonneg (abs_nonneg _) _))
  rw [hankel_freq_power c hc ξ k] at h
  push_cast at h
  exact h

end HeatCheck
end

section
open MeasureTheory Set

namespace HeatCheck

/-- Scalar factor relating a twisted logarithmic moment to a spatial derivative. -/
noncomputable def momentCoef (c R : ℝ) (k : ℕ) : ℂ :=
  ((c ^ ((4 / 3 : ℝ) * k) : ℝ) : ℂ) * (-1 : ℂ)^k *
    contour (fun z => Complex.exp (-logTime R z)) (4 / 3 * (k : ℂ))

theorem hankel_order (k : ℕ) (hk : 0 < k) : 1 < (4/3 : ℝ) * k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- The coefficient obeys the same change of radius as the contour. -/
theorem momentCoef_radius (c R r : ℝ) (hR : 0 < R) (hr : 0 < r) (k : ℕ) (hk : 0 < k) :
    momentCoef c R k =
      Complex.exp (4/3 * (k : ℂ) * Real.log (R / r)) * momentCoef c r k := by
  have hs : 1 < (4/3 * (k : ℂ)).re := by
    have hcoe : ((4 / 3 * (k : ℝ) : ℝ) : ℂ) = 4 / 3 * (k : ℂ) := by push_cast; rfl
    rw [← hcoe, Complex.ofReal_re]
    exact hankel_order k hk
  unfold momentCoef
  rw [hankel_exp_ratio R r hR hr _ hs]
  ring

/-- The exponential multiplier splits into an anchor and a contour factor. -/
theorem damp_add_time (c : ℝ) (z w : ℂ) (ξ : ℝ) :
    damp c (z+w) ξ = damp c z ξ * damp c w ξ := by
  unfold damp
  rw [neg_add, add_mul, Complex.exp_add]

/-- Exact multiplier identity including the sign introduced by the even derivative. -/
theorem contour_freq_wave (c : ℝ) (hc : 0 < c) (R T : ℝ) (hR : 0 < R)
    (k : ℕ) (hk : 0 < k) (x ξ : ℝ) :
    (wave x ξ * damp c T ξ) *
      contour (fun z => damp c (logTime R z) ξ) (4/3 * (k : ℂ)) =
    momentCoef c R k * (((ξ : ℂ) * Complex.I)^(2*k) * (wave x ξ * damp c T ξ)) := by
  have hsign : (-1 : ℂ)^k * Complex.I^(2*k) = 1 := by
    rw [pow_mul, Complex.I_sq, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [contour_freq R hR c hc.le ξ k hk, momentCoef, mul_pow]
  conv_lhs => rw [← one_mul (wave x ξ * damp c T ξ), ← hsign]
  ring

/-- Geometry of the shifted logarithmic contour in the right half-plane. -/
theorem hankel_sector (R T : ℝ) (hR : 0 < R) (hT : 2*R ≤ T) (z : ℂ)
    (hz : (z.re = 0 ∧ |z.im| ≤ edge) ∨ (0 ≤ z.re ∧ |z.im| = edge)) :
    R ≤ ((T : ℂ) + logTime R z).re ∧
    ‖(T : ℂ) + logTime R z‖ ≤ 3 * ((T : ℂ) + logTime R z).re ∧
    1 + ‖(T : ℂ) + logTime R z‖ ≤ (1 + T + R) * Real.exp z.re := by
  have htp : 0 < T := by linarith
  have hx : 0 ≤ z.re := hz.elim (fun h => h.1.ge) And.left
  have hu := norm_add_le (T : ℂ) (logTime R z)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp, logTime_size R hR] at hu
  have he := Real.one_le_exp_iff.mpr hx
  have hm := mul_le_mul_of_nonneg_left he (add_pos one_pos htp).le
  have hr : R ≤ ((T : ℂ) + logTime R z).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    rcases hz with h|h
    · have ha := (neg_le_abs _).trans (Complex.abs_re_le_norm (logTime R z))
      rw [logTime_size R hR, h.1, Real.exp_zero, mul_one] at ha
      linarith
    · have ha := logTime_re R hR z.re z.im h.2.ge (h.2.le.trans edge_lt.le)
      rw [Complex.re_add_im] at ha
      linarith [norm_nonneg (logTime R z)]
  refine ⟨hr, ?_, by linarith⟩
  rcases hz with h|h
  · rw [h.1, Real.exp_zero, mul_one] at hu
    have ha := (neg_le_abs _).trans (Complex.abs_re_le_norm (logTime R z))
    rw [logTime_size R hR, h.1, Real.exp_zero, mul_one] at ha
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  · have ha := (logTime_sector R hR z h.1 h.2.ge (h.2.le.trans edge_lt.le) T htp.le).2
    linarith

theorem hankel_fourier_majorant (c : ℝ) (hc : 0 < c) (R T : ℝ) (hR : 0 < R)
    (hT : 2*R ≤ T) (x : ℝ) (z : ℂ)
    (hz : (z.re = 0 ∧ |z.im| ≤ edge) ∨ (0 ≤ z.re ∧ |z.im| = edge)) (ξ : ℝ) :
    ‖wave x ξ * damp c ((T : ℂ) + logTime R z) ξ‖ ≤
      ‖wave x ξ * damp c R ξ‖ * Real.exp z.re := by
  have hx : 0 ≤ z.re := hz.elim (fun h => h.1.ge) And.left
  have ht := (hankel_sector R T hR hT z hz).1
  refine le_trans ?_ (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr hx))
  rw [norm_mul, norm_mul, fourier_wave_norm, one_mul, one_mul, fourier_damp_norm,
    fourier_damp_norm, Complex.ofReal_re]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_right ht hc.le)) (Real.rpow_nonneg (abs_nonneg _) _))

end HeatCheck
end

section
open MeasureTheory Set
namespace HeatCheck

/-- The vertical segment and both horizontal rays of the logarithmic contour. -/
def OnArc (z : ℂ) : Prop :=
  (z.re = 0 ∧ |z.im| ≤ edge) ∨ (0 ≤ z.re ∧ |z.im| = edge)

theorem onArc_horiz (x y : ℝ) (hx : 0 ≤ x) (hy : |y| = edge) :
    OnArc ((x:ℂ) + y * Complex.I) := by
  right
  simpa using And.intro hx hy

theorem onArc_vert (y : ℝ) (hy : |y| ≤ edge) : OnArc (y * Complex.I) := by
  left
  simp [hy]

theorem contour_congr_arc {F G : ℂ → ℂ} (h : ∀ z, OnArc z → F z = G z) (s : ℂ) :
    contour F s = contour G s := by
  have hh (b : ℝ) (hb : |b| = edge) : horizontal F b s = horizontal G b s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact congrArg (fun v => v * Complex.exp (-s * ((t : ℂ) + b * Complex.I)))
      (h _ (onArc_horiz t b (le_of_lt ht) hb))
  have hv : vertical F s = vertical G s := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (neg_le_self edge_pos.le)] at ht
    exact congrArg (fun v => v * Complex.exp (-s * (t * Complex.I)))
      (h _ (onArc_vert _ (abs_le.mpr ht)))
  unfold contour
  rw [hh (-edge) (by rw [abs_neg, abs_of_pos edge_pos]), hh edge (abs_of_pos edge_pos), hv]

theorem contour_const_mul (F : ℂ → ℂ) (a s : ℂ) :
    contour (fun z => a * F z) s = a * contour F s := by
  have ht : twist (fun z => a * F z) s = fun z => a * twist F s z := by
    funext z
    exact mul_assoc _ _ _
  unfold contour horizontal vertical
  rw [ht, integral_const_mul, integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Fubini on one contour piece with the integrable weight obtained after twisting. -/
theorem contour_piece (H : ℂ → ℝ → ℂ) (A : ℝ → ℝ) (ha : Integrable A)
    (hc : ContinuousOn (Function.uncurry H) ({z | OnArc z} ×ˢ Set.univ))
    (hb : ∀ z, OnArc z → ∀ y, ‖H z y‖ ≤ A y * Real.exp z.re) (s : ℝ)
    (γ : ℝ → ℂ) (hγ : Continuous γ) (D : Set ℝ) (hD : MeasurableSet D)
    (hm : ∀ t ∈ D, OnArc (γ t))
    (hw : IntegrableOn (fun t => Real.exp ((1-s) * (γ t).re)) D) :
    Integrable (fun y => ∫ t in D, twist (fun z => H z y) s (γ t)) ∧
      (∫ t in D, twist (fun z => ∫ y, H z y) s (γ t)) =
        ∫ y, ∫ t in D, twist (fun z => H z y) s (γ t) := by
  let Q : ℝ → ℝ → ℂ := fun t y => twist (fun z => H z y) s (γ t)
  have hQ : ContinuousOn (Function.uncurry Q) (D ×ˢ univ) := by
    have ht : Continuous (fun p : ℝ × ℝ => (γ p.1,p.2)) :=
      (hγ.comp continuous_fst).prodMk continuous_snd
    have hf : ContinuousOn (fun p : ℝ × ℝ => H (γ p.1) p.2) (D ×ˢ univ) :=
      hc.comp ht.continuousOn (fun p hp => ⟨hm _ hp.1, mem_univ _⟩)
    have hE : Continuous (fun p : ℝ × ℝ => Complex.exp (-(s:ℂ) * γ p.1)) := by
      fun_prop
    exact hf.mul hE.continuousOn
  have hi : Integrable (Function.uncurry Q) ((volume.restrict D).prod volume) := by
    refine (Integrable.mul_prod hw ha).mono' ?_ ?_
    · rw [Measure.restrict_prod_eq_prod_univ]
      exact hQ.aestronglyMeasurable (hD.prod MeasurableSet.univ)
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (hD.prod MeasurableSet.univ)] with p hp
    change ‖H (γ p.1) p.2 * Complex.exp (-(s:ℂ) * γ p.1)‖ ≤
      Real.exp ((1-s) * (γ p.1).re) * A p.2
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    refine (mul_le_mul_of_nonneg_right (hb _ (hm _ hp.1) p.2) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, show (γ p.1).re + -s * (γ p.1).re =
      (1-s) * (γ p.1).re by ring, mul_comm]
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ t in D, (∫ y, H (γ t) y) * Complex.exp (-(s:ℂ) * γ t)) =
    ∫ y, ∫ t in D, Q t y
  simp_rw [← integral_mul_const]
  exact integral_integral_swap hi

/-- Interchange the logarithmic contour with a real integral. -/
theorem contour_swap (H : ℂ → ℝ → ℂ) (A : ℝ → ℝ) (ha : Integrable A)
    (hc : ContinuousOn (Function.uncurry H) ({z | OnArc z} ×ˢ Set.univ))
    (hb : ∀ z, OnArc z → ∀ y, ‖H z y‖ ≤ A y * Real.exp z.re)
    (s : ℝ) (hs : 1 < s) :
    contour (fun z => ∫ y, H z y) (s:ℂ) = ∫ y, contour (fun z => H z y) (s:ℂ) := by
  have hor (b : ℝ) (hb' : |b| = edge) :
      Integrable (fun y => horizontal (fun z => H z y) b s) ∧
      horizontal (fun z => ∫ y, H z y) b s = ∫ y, horizontal (fun z => H z y) b s := by
    refine contour_piece H A ha hc hb s (fun x => (x:ℂ) + b * Complex.I)
      (by fun_prop) (Ioi 0) measurableSet_Ioi
      (fun x hx => onArc_horiz x b (le_of_lt hx) hb') ?_
    simpa using (integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0)
  have vert : Integrable (fun y => vertical (fun z => H z y) s) ∧
      vertical (fun z => ∫ y, H z y) s = ∫ y, vertical (fun z => H z y) s := by
    simp only [vertical, intervalIntegral.integral_of_le (neg_le_self edge_pos.le)]
    refine contour_piece H A ha hc hb s (fun t => t * Complex.I) (by fun_prop)
      (Ioc (-edge) edge) measurableSet_Ioc
      (fun t ht => onArc_vert t (abs_le.mpr ⟨ht.1.le, ht.2⟩)) ?_
    simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, mul_zero, Real.exp_zero]
    exact integrableOn_const measure_Ioc_lt_top.ne
  obtain ⟨hl, el⟩ := hor (-edge) (by rw [abs_neg, abs_of_pos edge_pos])
  obtain ⟨hr, er⟩ := hor edge (abs_of_pos edge_pos)
  obtain ⟨hv, ev⟩ := vert
  have hlv : Integrable (fun y => Complex.I * horizontal (fun z => H z y) (-edge) s +
      vertical (fun z => H z y) s) := (hl.const_mul Complex.I).add hv
  unfold contour
  rw [el, er, ev, integral_sub hlv (hr.const_mul Complex.I),
    integral_add (hl.const_mul Complex.I) hv, integral_const_mul, integral_const_mul]

end HeatCheck
end

section
open MeasureTheory Set

namespace HeatCheck

theorem hankel_multiplier_cont (c R T x : ℝ) :
    ContinuousOn (Function.uncurry (fun (z : ℂ) (ξ : ℝ) =>
      wave x ξ * damp c ((T : ℂ) + logTime R z) ξ)) ({z | OnArc z} ×ˢ univ) := by
  have h : Continuous (fun p : ℂ × ℝ => freq c p.2) := (fourier_freq_cont c).comp continuous_snd
  apply Continuous.continuousOn
  change Continuous (fun p : ℂ × ℝ =>
    wave x p.2 * damp c ((T : ℂ) + logTime R p.1) p.2)
  unfold wave damp logTime
  fun_prop

theorem hankel_conv_cont (c : ℝ) (hc : 0 < c) (q : ℝ → ℝ) (hq : GoodSlice q)
    (R T : ℝ) (hR : 0 < R) (hT : 2*R ≤ T) (x : ℝ) :
    ContinuousOn (Function.uncurry (fun (z : ℂ) (y : ℝ) =>
      (q y : ℂ) * K c ((T : ℂ) + logTime R z) (y+x))) ({z | OnArc z} ×ˢ univ) := by
  let A : Set (ℂ × ℝ) := {z | OnArc z} ×ˢ univ
  let g (p : ℂ × ℝ) := ((T : ℂ) + logTime R p.1, p.2+x)
  have hq' : ContinuousOn (fun p : ℂ × ℝ => (q p.2 : ℂ)) A :=
    ((Complex.continuous_ofReal.comp hq.1).comp continuous_snd).continuousOn
  have hp : ContinuousOn g A := by
    unfold g logTime
    fun_prop
  have hm : MapsTo g A {p : ℂ × ℝ | 0 < p.1.re} :=
    fun p hp => hR.trans_le (hankel_sector R T hR hT p.1 hp.1).1
  have hK := (K_cont c hc).comp hp hm
  exact hq'.mul hK

theorem hankel_conv_bound (c : ℝ) (hB : SectorBound c) (q : ℝ → ℝ) (hq : GoodSlice q)
    (R T : ℝ) (hR : 0 < R) (hT : 2*R ≤ T) (x : ℝ) :
    ∃ A : ℝ → ℝ, Integrable A ∧ ∀ z : ℂ, OnArc z → ∀ y : ℝ,
      ‖(q y : ℂ) * K c ((T : ℂ) + logTime R z) (y+x)‖ ≤ A y * Real.exp z.re := by
  obtain ⟨C, hC, hb⟩ := hB 3 R (by norm_num) hR 0
  refine ⟨_, hq.2.norm.const_mul (C * (1+T+R) * den x), ?_⟩
  intro z hz y
  obtain ⟨hr, hs, hm⟩ := hankel_sector R T hR hT z hz
  have he := hb _ hr hs (y+x)
  rw [iteratedDeriv_zero] at he
  have ht : 0 < T := by linarith
  have hp := den_pos y
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  rw [div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hm hC.le)
    (inv_den_shift x y) (one_div_nonneg.mpr (den_pos _).le)
    (by positivity)) (abs_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end HeatCheck
end

section
open MeasureTheory Set

namespace HeatCheck

theorem hankel_order_cast (k : ℕ) :
    ((4/3 * (k : ℝ) : ℝ) : ℂ) = 4/3 * (k : ℂ) := by
  push_cast
  rfl

/-- Fubini on the three sides of the contour and the scaled exponential
identity turn the kernel moment into its spatial derivative. -/
theorem contour_K (c : ℝ) (hc : 0 < c) (R T : ℝ) (hR : 0 < R)
    (hT : 2*R ≤ T) (k : ℕ) (hk : 0 < k) (x : ℝ) :
    contour (fun z => K c ((T : ℂ) + logTime R z) x) (4/3 * (k : ℂ)) =
      momentCoef c R k * iteratedDeriv (2*k) (K c T) x := by
  have htp : 0 < T := by linarith
  have hswap := contour_swap
    (fun (z : ℂ) (ξ : ℝ) => wave x ξ * damp c ((T : ℂ) + logTime R z) ξ)
    (fun ξ => ‖wave x ξ * damp c R ξ‖) (K_integrand c hc R hR x).norm
    (hankel_multiplier_cont c R T x) (hankel_fourier_majorant c hc R T hR hT x)
    _ (hankel_order k hk)
  rw [hankel_order_cast] at hswap
  rw [K_iter c hc T htp (2*k) x, ← integral_const_mul]
  refine hswap.trans ?_
  apply integral_congr_ae
  filter_upwards with ξ
  have hsplit : (fun z => wave x ξ * damp c ((T : ℂ) + logTime R z) ξ) =
      fun z => (wave x ξ * damp c T ξ) * damp c (logTime R z) ξ := by
    funext z
    rw [damp_add_time, mul_assoc]
  rw [hsplit, contour_const_mul]
  exact contour_freq_wave c hc R T hR k hk x ξ

/-- The weighted spatial convolution has the same contour coefficient.
The expression on the right is identified with a derivative by conv_iter. -/
theorem contour_conv_integral (c : ℝ) (hc : 0 < c) (hB : SectorBound c)
    (q : ℝ → ℝ) (hq : GoodSlice q) (R T : ℝ) (hR : 0 < R)
    (hT : 2*R ≤ T) (k : ℕ) (hk : 0 < k) (x : ℝ) :
    contour (fun z => convK c q ((T : ℂ) + logTime R z) x) (4/3 * (k : ℂ)) =
      momentCoef c R k * (∫ y : ℝ, (q y : ℂ) * iteratedDeriv (2*k) (K c T) (y+x)) := by
  obtain ⟨A, ha, hb⟩ := hankel_conv_bound c hB q hq R T hR hT x
  have hswap := contour_swap
    (fun (z : ℂ) (y : ℝ) => (q y : ℂ) * K c ((T : ℂ) + logTime R z) (y+x))
    A ha (hankel_conv_cont c hc q hq R T hR hT x) hb _ (hankel_order k hk)
  rw [hankel_order_cast] at hswap
  rw [← integral_const_mul]
  refine hswap.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [contour_const_mul, contour_K c hc R T hR hT k hk (y+x), mul_left_comm]

end HeatCheck
end

section
namespace HeatCheck

/-- The shifted convolution kernel on a smaller contour gives precisely an even
spatial derivative times the scale-dependent constant. -/
theorem contour_convK (c : ℝ) (hc : 0 < c) (hB : SectorBound c)
    (q : ℝ → ℝ) (hq : GoodSlice q) (R T : ℝ) (hR : 0 < R)
    (hT : 2*R ≤ T) (k : ℕ) (hk : 0 < k) (x : ℝ) :
    contour (fun z => convK c q ((T : ℂ) + logTime R z) x) (4/3 * (k : ℂ)) =
      momentCoef c R k * iteratedDeriv (2*k) (convK c q T) x := by
  have ht : 0 < T := by linarith
  rw [conv_iter c hc hB q hq T ht (2*k) x]
  exact contour_conv_integral c hc hB q hq R T hR hT k hk x

end HeatCheck
end

section
namespace HeatCheck

/-- A small contour over the solution can be replaced by the convolution
starting at any anchor earlier than the whole contour. -/
theorem moment_anchor (w : ℝ → ℝ → ℝ) (hw : EvenData (3/2) w)
    (V : ℂ → ℂ) (R : ℝ) (hv : PathData V R)
    (hv0 : ∀ u : ℝ, 0 < u → V u = (w u 0 : ℂ))
    (r : ℝ) (hr : 0 < r)
    (he : ∀ x u : ℝ, r < u → evolved cHeat (w r) r x u = (w u x : ℂ))
    (t a : ℝ) (ha : 0 < a) (hat : 2*a ≤ t-r) (k : ℕ) (hk : 0 < k) :
    contour (lifted V a t) (4/3 * (k : ℂ)) =
      momentCoef cHeat a k * ((iteratedDeriv (2*k) (w t) 0 : ℝ) : ℂ) := by
  have ht : r < t := by linarith
  have hB := sector_bound cHeat cHeat_pos
  have hq := even_good w hw r hr
  have hV : AnalyticOnNhd ℂ V {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hv.diff z hz).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  have heq := extension_eq (fun u => w u 0) 0 r V (evolved cHeat (w r) r 0) hV
    (evolved_analytic cHeat cHeat_pos hB (w r) hq r 0) hv0 (he 0)
  have hrepl : contour (lifted V a t) (4/3 * (k : ℂ)) =
      contour (fun z => mass⁻¹ * convK cHeat (w r)
        (((t - r : ℝ) : ℂ) + logTime a z) 0) (4/3 * (k : ℂ)) := by
    apply contour_congr_arc
    intro z hz
    have hrz : r < ((t : ℂ) + logTime a z).re := by
      have h := (hankel_sector a (t-r) ha hat z hz).1
      rw [Complex.add_re, Complex.ofReal_re] at h ⊢
      linarith
    have hel : (t : ℂ) + logTime a z ∈ {v : ℂ | max 0 r < v.re} :=
      max_lt_iff.mpr ⟨hr.trans hrz, hrz⟩
    rw [lifted, heq hel, evolved, Complex.ofReal_sub, add_sub_right_comm,
      div_eq_mul_inv, mul_comm]
  have hspace : convK cHeat (w r) ((t - r : ℝ) : ℂ) =
      (fun x : ℝ => mass * (w t x : ℂ)) := by
    funext x
    have h := he x t ht
    rw [evolved, div_eq_iff mass_ne] at h
    rw [Complex.ofReal_sub, h, mul_comm]
  rw [hrepl, contour_const_mul, contour_convK cHeat cHeat_pos hB (w r) hq a (t-r) ha hat k hk 0,
    hspace, slice_deriv w hw t (hr.trans ht) mass (2*k) 0, ← mul_assoc, mul_comm mass⁻¹,
    mul_assoc, inv_mul_cancel_left₀ mass_ne]

/-- Shrink to a contour lying strictly after an anchor and then undo the
radius change. The moment coefficient is independent of the chosen time. -/
theorem shifted_of_evolution
    (hevol : ∀ (w : ℝ → ℝ → ℝ), EvenData (3/2) w →
      ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧ r < t ∧
        ∀ x u : ℝ, r < u → evolved cHeat (w r) r x u = (w u x : ℂ)) :
    ShiftedMomentIdentity := by
  intro w hw V R hv hv0 hd k hk
  refine ⟨momentCoef cHeat R k, ?_⟩
  intro t ht htR
  obtain ⟨r, hr, hrt, he⟩ := hevol w hw t ht
  let a := (t-r)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hrt)
  have hat : 2*a ≤ t-r := by unfold a; linarith
  have haR : a ≤ R := by linarith
  have hs : 1 < (4/3 * (k : ℂ)).re := by
    rw [← hankel_order_cast, Complex.ofReal_re]
    exact hankel_order k hk
  rw [contour_radius V R hv hd t ht.le htR _ hs a ha haR,
    moment_anchor w hw V R hv hv0 r hr he t a ha hat k hk,
    momentCoef_radius cHeat R a hv.pos ha k hk, mul_assoc (Complex.exp _)]

end HeatCheck
end

section
namespace HeatCheck

theorem shifted_moment_identity : ShiftedMomentIdentity :=
  shifted_of_evolution evolution

theorem disproof : ¬ Claim :=
  disproof_if_pde local_propagation shifted_moment_identity

end HeatCheck
end


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503995.main) :=
  HeatCheck.disproof
