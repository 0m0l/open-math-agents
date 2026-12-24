import OMAStatements.S_mo_462635
import Mathlib

-- Credit: @seionwon
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_462635
open scoped ENNReal Topology
noncomputable section
namespace OMA.P_mo_462635


private theorem minimum {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (f : K → ℝ≥0∞) (hf : LowerSemicontinuous f) : ∃ t, f t = ⨅ u, f u := by
  obtain ⟨t,_,ht⟩ := LowerSemicontinuousOn.exists_isMinOn (s:=Set.univ)
    Set.univ_nonempty isCompact_univ (hf.lowerSemicontinuousOn _)
  exact ⟨t,le_antisymm (le_iInf fun u => ht (mem_univ u)) (iInf_le _ t)⟩

private theorem lower_min {A K : Type*} [TopologicalSpace A] [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] (f : A × K → ℝ≥0∞) (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun a => ⨅ t : K, f (a,t)) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro v
  have he : (fun a => ⨅ t : K, f (a,t)) ⁻¹' Iic v = Prod.fst '' (f ⁻¹' Iic v) := by
    ext a
    change (⨅ t : K, f (a,t)) ≤ v ↔ _
    obtain ⟨t,ht⟩ := minimum (fun t : K => f (a,t)) (hf.comp (by fun_prop))
    constructor
    · intro h
      exact ⟨(a,t),ht.le.trans h,rfl⟩
    · rintro ⟨⟨a',t'⟩,ht',rfl⟩
      exact (iInf_le (fun t : K => f (a',t)) t').trans ht'
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hf.isClosed_preimage _)

private theorem cost_lower {c : ℝ} {f : ℝ → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun p : ℝ × Stroke => OMA.S_mo_462635.cost c f p.1 p.2) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  apply (lintegral_mono (fun z => ?_)).trans (lintegral_liminf_le (u:=𝓝 p)
    (μ:=OMA.S_mo_462635.normal) (f:=fun p z => f (nextRadius c p.1 p.2 z)) (fun p => ?_))
  · exact (hf.comp (g:=fun p : ℝ × Stroke => nextRadius c p.1 p.2 z)
      (by unfold nextRadius; fun_prop)).le_liminf p
  · apply hf.measurable.comp
    unfold nextRadius
    fun_prop

private theorem step_lower {c : ℝ} {f : ℝ → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (compactStep c f) := by
  have h := lower_min _ (cost_lower (c:=c) hf)
  have hh : LowerSemicontinuous (fun r => 1 + ⨅ t : Stroke, OMA.S_mo_462635.cost c f r t) :=
    lowerSemicontinuous_const.add h
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro v
  have he : (compactStep c f) ⁻¹' Ioi v = Ioi (1:ℝ) ∩ (fun r => 1+⨅ t, OMA.S_mo_462635.cost c f r t) ⁻¹' Ioi v := by
    ext r
    by_cases hr : 1 < r <;> simp [compactStep,hr]
  rw [he]
  exact isOpen_Ioi.inter (hh.isOpen_preimage v)

private theorem horizon_lower (c : ℝ) (n : ℕ) : LowerSemicontinuous (OMA.S_mo_462635.horizon c n) := by
  induction n with
  | zero => exact lowerSemicontinuous_const
  | succ n ih => exact step_lower ih

private theorem step_le {c : ℝ} {f g : ℝ → ℝ≥0∞} (h : f ≤ g) :
    compactStep c f ≤ compactStep c g := by
  intro r
  by_cases hr : 1 < r
  · simp only [compactStep,hr,if_true]
    exact add_le_add_right (iInf_mono fun t => lintegral_mono fun z => h _) _
  · simp [compactStep,hr]

private theorem increasing (c : ℝ) : Monotone (OMA.S_mo_462635.horizon c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ => bot_le
  | succ n ih => exact step_le ih

private theorem radial_mono {c : ℝ} {f : ℝ → ℝ≥0∞} (hf : Monotone f) :
    Monotone (compactStep c f) := by
  intro r s hrs
  by_cases hr : 1 < r
  · simp only [compactStep,hr,hr.trans_le hrs,if_true]
    exact add_le_add_right (iInf_mono fun t => lintegral_mono fun z => hf
      (mul_le_mul_of_nonneg_right hrs (abs_nonneg _))) _
  · simp [compactStep,hr]

private theorem horizon_radial (c : ℝ) (n : ℕ) : Monotone (OMA.S_mo_462635.horizon c n) := by
  induction n with
  | zero => exact monotone_const
  | succ n ih => exact radial_mono ih

private theorem compact_interchange {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (f : ℕ → K → ℝ≥0∞) (hm : Monotone f) (hl : ∀ n, LowerSemicontinuous (f n)) :
    (⨅ t, ⨆ n, f n t) = ⨆ n, ⨅ t, f n t := by
  let b := ⨆ n, ⨅ t, f n t
  let C (n : ℕ) := f n ⁻¹' Iic b
  have hc (n : ℕ) : IsClosed (C n) := (hl n).isClosed_preimage b
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨t,ht⟩ := minimum _ (hl n)
    exact ⟨t,ht.le.trans (le_iSup (fun n => ⨅ t, f n t) n)⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n t h => (hm (Nat.le_succ n) t).trans h) hn (hc 0).isCompact hc
  apply le_antisymm
  · exact iInf_le_of_le t (iSup_le fun n => Set.mem_iInter.mp ht n)
  · exact iSup_le fun n => le_iInf fun t =>
      (iInf_le (f n) t).trans (le_iSup (fun k => f k t) n)

private theorem fixed_radial (c r : ℝ) : radialValue c r = compactStep c (radialValue c) r := by
  have hs : radialValue c r = ⨆ n : ℕ, OMA.S_mo_462635.horizon c (n+1) r := by
    apply le_antisymm
    · exact iSup_le fun n => (increasing c (Nat.le_succ n) r).trans (le_iSup (fun n => OMA.S_mo_462635.horizon c (n+1) r) n)
    · exact iSup_le fun n => le_iSup (fun n => OMA.S_mo_462635.horizon c n r) (n+1)
  rw [hs]
  by_cases hr : 1 < r
  · simp only [OMA.S_mo_462635.horizon,compactStep,hr,if_true]
    have hcost (t : Stroke) : OMA.S_mo_462635.cost c (radialValue c) r t = ⨆ n, OMA.S_mo_462635.cost c (OMA.S_mo_462635.horizon c n) r t := by
      unfold OMA.S_mo_462635.cost radialValue
      apply lintegral_iSup
      · exact fun n => (horizon_lower c n).measurable.comp (by unfold nextRadius; fun_prop)
      · exact fun n m h z => increasing c h _
    simp_rw [hcost]
    rw [compact_interchange (fun n t => OMA.S_mo_462635.cost c (OMA.S_mo_462635.horizon c n) r t)
      (fun i j hij t => lintegral_mono fun _ => increasing c hij _)
      (fun n => (cost_lower (horizon_lower c n)).comp (g:=fun t : Stroke => (r,t)) (by fun_prop))]
    rw [ENNReal.add_iSup]
  · simp [OMA.S_mo_462635.horizon,compactStep,hr]

private theorem reflect_normal (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ z, h (-z) ∂OMA.S_mo_462635.normal) = ∫⁻ z, h z ∂OMA.S_mo_462635.normal := by
  have he : OMA.S_mo_462635.normal.map (fun z : ℝ => -z) = OMA.S_mo_462635.normal := by simp [OMA.S_mo_462635.normal,gaussianReal_map_neg]
  rw [← lintegral_map hh (by fun_prop : Measurable (fun z : ℝ => -z)),he]

private theorem fold_integral (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a b : ℝ) :
    (∫⁻ z, f |a+b*z| ∂OMA.S_mo_462635.normal) = ∫⁻ z, f (abs (abs a + abs b*z)) ∂OMA.S_mo_462635.normal := by
  have negb (u v : ℝ) : (∫⁻ z, f |u+(-v)*z| ∂OMA.S_mo_462635.normal) = ∫⁻ z, f |u+v*z| ∂OMA.S_mo_462635.normal := by
    simpa only [mul_neg,neg_mul] using reflect_normal (fun z => f |u+v*z|) (hf.comp (by fun_prop))
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [abs_of_nonneg ha,abs_of_nonneg hb]
  · simpa only [abs_of_nonneg ha,abs_of_neg (lt_of_not_ge hb),neg_neg] using (negb a b).symm
  · simp only [abs_of_neg (lt_of_not_ge ha),abs_of_nonneg hb]
    rw [← negb (-a) b]
    simp only [neg_mul,← neg_add,abs_neg]
  · simp only [abs_of_neg (lt_of_not_ge ha),abs_of_neg (lt_of_not_ge hb),neg_mul,← neg_add,abs_neg]

private theorem realized (c x : ℝ) (t : Stroke) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    strokeCost c (fun y => f |y|) x (-(t:ℝ)*x) = OMA.S_mo_462635.cost c f |x| t := by
  unfold strokeCost OMA.S_mo_462635.cost nextRadius
  have h (z : ℝ) : x + -(t:ℝ)*x + -(t:ℝ)*x*Real.sqrt c*z =
      x*(1-(t:ℝ)+(t:ℝ)*Real.sqrt c*(-z)) := by ring
  simp_rw [h,abs_mul]
  exact reflect_normal (fun z => f (|x| * abs (1-(t:ℝ)+(t:ℝ)*Real.sqrt c*z))) (hf.comp (by fun_prop))

private theorem dominated (c x μ : ℝ) (hr : 1 < |x|) (f : ℝ → ℝ≥0∞) (hm : Monotone f)
    (hf : Measurable f) : ∃ t : Stroke, OMA.S_mo_462635.cost c f |x| t ≤ strokeCost c (fun y => f |y|) x μ := by
  let A := |x+μ|+|μ|
  have hrA : |x| ≤ A := by simpa [A] using abs_add_le (x+μ) (-μ)
  have hA : 0 < A := lt_trans zero_lt_one (lt_of_lt_of_le hr hrA)
  have ht : (abs μ)/A ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (abs_nonneg _) hA.le,
    (div_le_one hA).mpr (by unfold A; linarith [abs_nonneg (x+μ)])⟩
  let t : Stroke := ⟨_,ht⟩
  refine ⟨t,?_⟩
  unfold strokeCost
  rw [fold_integral f hf (x+μ) (μ*Real.sqrt c),abs_mul,abs_of_nonneg (Real.sqrt_nonneg c)]
  apply lintegral_mono
  intro z
  apply hm
  have he : 1 - (abs μ)/A + (abs μ)/A*Real.sqrt c*z = (abs (x+μ) + abs μ * Real.sqrt c * z)/A := by
    field_simp [hA.ne']
    unfold A
    ring
  change abs x * abs (1-(abs μ)/A+(abs μ)/A*Real.sqrt c*z) ≤ _
  rw [he,abs_div,abs_of_pos hA]
  calc
    |x| * (abs (abs (x+μ) + abs μ * Real.sqrt c * z)/A) ≤ A * (abs (abs (x+μ) + abs μ * Real.sqrt c * z)/A) :=
      mul_le_mul_of_nonneg_right hrA (div_nonneg (abs_nonneg _) hA.le)
    _ = _ := by field_simp

private theorem both_steps (c x : ℝ) (f : ℝ → ℝ≥0∞) (hm : Monotone f) (hf : Measurable f) :
    compactStep c f |x| = fullStep c (fun y => f |y|) x := by
  by_cases h : 1 < |x|
  · simp only [compactStep,fullStep,h,if_true]
    congr 1
    apply le_antisymm
    · refine le_iInf fun μ => ?_
      obtain ⟨t,ht⟩ := dominated c x μ h f hm hf
      exact iInf_le_of_le t ht
    · exact le_iInf fun t => (iInf_le _ (-(t:ℝ)*x)).trans_eq (realized c x t f hf)
  · simp [compactStep,fullStep,h]

private theorem minimal (c : ℝ) (w : ℝ → ℝ≥0∞) (hw : ∀ x, w x = fullStep c w x) :
    ∀ x, OMA.S_mo_462635.value c x ≤ w x := by
  have h (n : ℕ) : ∀ x, OMA.S_mo_462635.horizon c n |x| ≤ w x := by
    induction n with
    | zero => exact fun _ => bot_le
    | succ n ih =>
      intro x
      rw [OMA.S_mo_462635.horizon,both_steps c x _ (horizon_radial c n) (horizon_lower c n).measurable,hw x]
      by_cases hh : 1 < |x|
      · simp only [fullStep,hh,if_true]
        exact add_le_add_right (iInf_mono fun μ => lintegral_mono fun z => ih _) _
      · simp [fullStep,hh]
  exact fun x => iSup_le fun n => h n x

private theorem standard_square : (∫ z : ℝ, z^2 ∂OMA.S_mo_462635.normal) = 1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [OMA.S_mo_462635.normal] using h

private theorem affine_square (a b : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((a+b*z)^2) ∂OMA.S_mo_462635.normal) = ENNReal.ofReal (a^2+b^2) := by
  have h0 : IsProbabilityMeasure OMA.S_mo_462635.normal := by unfold OMA.S_mo_462635.normal; infer_instance
  have hid : MemLp (fun z : ℝ => z) 2 OMA.S_mo_462635.normal := by
    exact memLp_id_gaussianReal' (μ:=0) (v:=1) 2 (by norm_num)
  have he (z : ℝ) : (a+b*z)^2 = (a^2 + (2*a*b)*z) + b^2*z^2 := by ring
  have hl := (hid.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul (2*a*b)
  have hq := hid.integrable_sq.const_mul (b^2)
  have hlin : Integrable (fun z : ℝ => a^2+2*a*b*z) OMA.S_mo_462635.normal := (integrable_const (a^2)).add hl
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [he]
    rw [integral_add hlin hq,integral_add (integrable_const (a^2)) hl,
      integral_const_mul,integral_const_mul,standard_square]
    simp [OMA.S_mo_462635.normal]
  · simp_rw [he]
    exact ((integrable_const _).add hl).add hq
  · exact ae_of_all _ fun _ => sq_nonneg _

private def rho (c : ℝ) := c/(1+c)
private def second (r : ℝ) := ENNReal.ofReal (r^2)
private def geom (c : ℝ) := ENNReal.ofReal (rho c)
private def envTerm (c : ℝ) (k : ℕ) (r : ℝ) := min 1 (second r * (geom c)^k)

private theorem safe_stroke {c : ℝ} (hc : 0 < c) : ∃ t : Stroke, ∀ r : ℝ,
    OMA.S_mo_462635.cost c second r t = second r * geom c := by
  have hd : 0 < 1+c := by linarith
  let t : Stroke := ⟨1/(1+c),⟨by positivity,(div_le_one hd).mpr (by linarith)⟩⟩
  refine ⟨t,fun r => ?_⟩
  have h (z : ℝ) : (nextRadius c r t z)^2 =
      (r*(1-(t:ℝ))+(r*(t:ℝ)*Real.sqrt c)*z)^2 := by
    unfold nextRadius
    rw [mul_pow,sq_abs]; ring
  unfold OMA.S_mo_462635.cost second
  simp_rw [h]
  rw [affine_square,geom,← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  change (r*(1-1/(1+c)))^2 + (r*(1/(1+c))*Real.sqrt c)^2 = r^2*(c/(1+c))
  rw [mul_pow (r*(1/(1+c))) (Real.sqrt c),Real.sq_sqrt hc.le]
  field_simp [hd.ne']
  ring

private theorem env_advance {c : ℝ} (t : Stroke)
    (ht : ∀ r, OMA.S_mo_462635.cost c second r t = second r * geom c) (r : ℝ) (k : ℕ) :
    OMA.S_mo_462635.cost c (envTerm c k) r t ≤ envTerm c (k+1) r := by
  have : IsProbabilityMeasure OMA.S_mo_462635.normal := by unfold OMA.S_mo_462635.normal; infer_instance
  apply le_min
  · exact (lintegral_mono (fun _ => min_le_left _ _)).trans_eq (by simp)
  · have hm : Measurable (fun z => second (nextRadius c r t z)) := by
      unfold second nextRadius
      exact ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
    calc
      OMA.S_mo_462635.cost c (envTerm c k) r t ≤ ∫⁻ z, second (nextRadius c r t z) * (geom c)^k ∂OMA.S_mo_462635.normal :=
        lintegral_mono fun _ => min_le_right _ _
      _ = OMA.S_mo_462635.cost c second r t * (geom c)^k := lintegral_mul_const _ hm
      _ = _ := by rw [ht,pow_succ']; ac_rfl

private theorem upper_partial {c : ℝ} (hc : 0<c) (n : ℕ) (r : ℝ) :
    OMA.S_mo_462635.horizon c n r ≤ ∑ k ∈ Finset.range n, envTerm c k r := by
  obtain ⟨t,ht⟩ := safe_stroke hc
  induction n generalizing r with
  | zero => simp [OMA.S_mo_462635.horizon]
  | succ n ih =>
    by_cases h : 1<r
    · have hz : envTerm c 0 r = 1 := by
        simp only [envTerm,pow_zero,mul_one,min_eq_left_iff,second]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      simp only [OMA.S_mo_462635.horizon, compactStep,h,if_true]
      rw [Finset.sum_range_succ',hz,add_comm (∑ k ∈ Finset.range n, envTerm c (k+1) r) 1]
      apply add_le_add_right
      apply iInf_le_of_le t
      calc
        OMA.S_mo_462635.cost c (OMA.S_mo_462635.horizon c n) r t ≤ ∫⁻ z, ∑ k ∈ Finset.range n,
            envTerm c k (nextRadius c r t z) ∂OMA.S_mo_462635.normal := lintegral_mono fun z => ih _
        _ = ∑ k ∈ Finset.range n, OMA.S_mo_462635.cost c (envTerm c k) r t := by
          apply lintegral_finsetSum
          intro k _
          unfold envTerm second nextRadius
          apply Measurable.min measurable_const
          exact (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).mul_const _
        _ ≤ _ := Finset.sum_le_sum fun k _ => env_advance t ht r k
    · simp [OMA.S_mo_462635.horizon,compactStep,h]

private theorem bound_sum {c : ℝ} (hc : 0<c) (x : ℝ) :
    OMA.S_mo_462635.value c x ≤ explicitBound c x ∧ explicitBound c x < ∞ := by
  have hρ : geom c < 1 := by
    unfold geom rho
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 <| (div_lt_one (by linarith)).mpr (by linarith)
  constructor
  · apply iSup_le
    intro n
    have h := (upper_partial hc n |x|).trans (ENNReal.sum_le_tsum (Finset.range n))
    simpa only [explicitBound,envTerm,second,geom,rho,sq_abs] using h
  · calc
      explicitBound c x ≤ ∑' k : ℕ, second x * (geom c)^k := ENNReal.tsum_le_tsum fun k => min_le_right _ _
      _ = second x * ∑' k : ℕ, (geom c)^k := ENNReal.tsum_mul_left
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((tsum_geometric_lt_top).mpr hρ)

theorem construct_value : ∀ (c : ℝ), 0 < c →
    (∀ x : ℝ, OMA.S_mo_462635.value c x = fullStep c (OMA.S_mo_462635.value c) x ∧
      OMA.S_mo_462635.value c x ≤ explicitBound c x ∧ explicitBound c x < ∞) ∧
    (∀ x : ℝ, 1 < |x| → ∃ μ : ℝ, OMA.S_mo_462635.value c x = 1 + strokeCost c (OMA.S_mo_462635.value c) x μ) ∧
    (∀ w : ℝ → ℝ≥0∞, (∀ x, w x = fullStep c w x) → ∀ x, OMA.S_mo_462635.value c x ≤ w x) := by
  intro c hc
  have hl : LowerSemicontinuous (radialValue c) := lowerSemicontinuous_iSup (horizon_lower c)
  have hm : Monotone (radialValue c) := fun _ _ h => iSup_mono fun n => horizon_radial c n h
  refine ⟨fun x => ⟨(fixed_radial c |x|).trans (both_steps c x _ hm hl.measurable),bound_sum hc x⟩,?_,minimal c⟩
  intro x hx
  obtain ⟨t,ht⟩ := minimum _ ((cost_lower (c:=c) hl).comp (g:=fun t : Stroke => (|x|,t)) (by fun_prop))
  simp only [Function.comp_apply] at ht
  refine ⟨-(t:ℝ)*x,?_⟩
  change radialValue c |x| = 1 + strokeCost c (fun y => radialValue c |y|) x (-(t:ℝ)*x)
  rw [fixed_radial c |x|,compactStep,if_pos hx,← ht,realized c x t _ hl.measurable]

end OMA.P_mo_462635

theorem OMA.solution : type_of% @OMA.S_mo_462635.main := OMA.P_mo_462635.construct_value
