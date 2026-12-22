import OMAStatements.S_mo_209065

open OMA.S_mo_209065
open Set Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_209065

lemma normalized (V : ℝ → ℝ) (a t l d : ℝ) (h : ∃ v w, IsDirEig V a t l v w) :
    ∃ v w : ℝ → ℝ, (∀ x, HasDerivAt v (w x) x) ∧
      (∀ x, HasDerivAt w ((V x-l)*v x) x) ∧ v a = 0 ∧ v t = 0 ∧ w a = d := by
  obtain ⟨v,w,hv,hw,ha,ht,hn,_⟩ := h
  refine ⟨fun x => (d/w a)*v x, fun x => (d/w a)*w x, ?_, ?_, by simp [ha],
    by simp [ht], ?_⟩
  · exact fun x => (hv x).const_mul _
  · intro x
    convert (hw x).const_mul (d/w a) using 1 <;> first | rfl | ring
  · field_simp

set_option maxHeartbeats 1000000 in
lemma right_side (V : ℝ → ℝ) (hV : Continuous V) (a : ℝ) (lam : ℝ → ℝ)
    (hex : ∀ t, a < t → ∃ u u', IsDirEig V a t (lam t) u u')
    (hl : ContinuousOn lam (Ioi a)) (b : ℝ) (hab : a < b)
    (u w : ℝ → ℝ) (hu : IsDirEig V a b (lam b) u w) :
    HasDerivAt lam (-(w b)^2 / ∫ x in a..b, (u x)^2) b := by
  classical
  obtain ⟨hu,hw,hua,hub,hwa,hwb⟩ := hu
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have hselect : ∀ t, ∃ v z : ℝ → ℝ, a < t →
      (∀ x, HasDerivAt v (z x) x) ∧ (∀ x, HasDerivAt z ((V x-lam t)*v x) x) ∧
        v a = 0 ∧ v t = 0 ∧ z a = w a := by
    intro t
    by_cases ht : a < t
    · obtain ⟨v,z,h⟩ := normalized V a t (lam t) (w a) (hex t ht)
      exact ⟨v,z,fun _ => h⟩
    · exact ⟨u,w,fun h => (ht h).elim⟩
  choose v z hv using hselect
  let c := b+1
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a c) hV.continuousOn
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a c) huc.continuousOn
  let K := |M| + |lam b| + 2
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg M, abs_nonneg (lam b)]
  let E := fun t => |lam t-lam b| * |N|
  let G := fun t => gronwallBound 0 K (E t) (c-a)
  have hevent : ∀ᶠ t in 𝓝[≠] b, a < t ∧ t ≤ c ∧ |lam t-lam b| ≤ 1 := by
    have hlt : ContinuousAt lam b := hl.continuousAt (isOpen_Ioi.mem_nhds hab)
    have hzero : ContinuousAt (fun t => |lam t-lam b|) b :=
      (hlt.sub (continuousAt_const (y := lam b))).abs
    have ha : ∀ᶠ t in 𝓝 b, a < t := isOpen_Ioi.mem_nhds hab
    have hbc : b < c := by dsimp [c]; linarith
    have hc : ∀ᶠ t in 𝓝 b, t < c := isOpen_Iio.mem_nhds hbc
    have hm : ∀ᶠ t in 𝓝 b, |lam t-lam b| < 1 :=
      hzero.tendsto.eventually_lt_const (by simp)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds ha,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hc,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hm] with t ht ht' hmt
    exact ⟨ht, le_of_lt ht', le_of_lt hmt⟩
  have hG : Tendsto G (𝓝[≠] b) (𝓝 0) := by
    have hlt := (hl.continuousAt (isOpen_Ioi.mem_nhds hab)).tendsto
    have he : Tendsto E (𝓝 b) (𝓝 0) := by
      simpa [E] using ((hlt.sub (tendsto_const_nhds (x := lam b))).abs.mul
        (tendsto_const_nhds (x := |N|)))
    have hh := (gronwallBound_continuous_ε 0 K (c-a)).continuousAt.tendsto.comp he
    simpa [G,Function.comp_def,gronwallBound_ε0_δ0] using hh.mono_left nhdsWithin_le_nhds
  have hest : ∀ t, a < t → |lam t-lam b| ≤ 1 →
      ∀ x ∈ Icc a c, |v t x-u x| ≤ G t ∧ |z t x-w x| ≤ G t := by
    intro t ht hm
    obtain ⟨hvt,hzt,hva,hvb,hza⟩ := hv t ht
    let f := fun x => (v t x-u x,z t x-w x)
    let f' := fun x => (z t x-w x,(V x-lam t)*v t x-(V x-lam b)*u x)
    have hd : ∀ x, HasDerivAt f (f' x) x := fun x =>
      ((hvt x).sub (hu x)).prodMk ((hzt x).sub (hw x))
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    have hfa : ‖f a‖ ≤ 0 := by simp [f,hva,hua,hza]
    have hbnd : ∀ x ∈ Ico a c, ‖f' x‖ ≤ K*‖f x‖+E t := by
      intro x hx
      have hx' : x ∈ Icc a c := ⟨hx.1,hx.2.le⟩
      have hcoef : |V x-lam t| ≤ K := by
        have h1 := (abs_sub (V x) (lam b))
        have h2 := abs_sub (V x-lam b) (lam t-lam b)
        have h3 : |V x| ≤ |M| := (hM x hx').trans (le_abs_self M)
        dsimp [K]
        rw [show V x-lam t = (V x-lam b)-(lam t-lam b) by ring]
        linarith
      have hn : |u x| ≤ |N| := (hN x hx').trans (le_abs_self N)
      have hbase : |v t x-u x| ≤ ‖f x‖ := by simp [f,Prod.norm_def,Real.norm_eq_abs]
      have hbase' : |z t x-w x| ≤ ‖f x‖ := by simp [f,Prod.norm_def,Real.norm_eq_abs]
      rw [Prod.norm_def, max_le_iff]
      constructor
      · change |z t x-w x| ≤ _
        have h := mul_le_mul_of_nonneg_right hK (norm_nonneg (f x))
        have he : 0 ≤ E t := by dsimp [E]; positivity
        linarith
      · change |(V x-lam t)*v t x-(V x-lam b)*u x| ≤ _
        rw [show (V x-lam t)*v t x-(V x-lam b)*u x =
          (V x-lam t)*(v t x-u x)-(lam t-lam b)*u x by ring]
        calc
          _ ≤ |(V x-lam t)*(v t x-u x)| + |(lam t-lam b)*u x| := abs_sub _ _
          _ ≤ _ := by
            rw [abs_mul,abs_mul]
            exact add_le_add (mul_le_mul hcoef hbase (abs_nonneg _) (by linarith))
              (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
    intro x hx
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le hf.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) hfa hbnd x hx
    have hmono := gronwallBound_mono (δ := 0) (K := K) (ε := E t) le_rfl
      (by dsimp [E]; positivity) (by linarith) (show x-a ≤ c-a from by linarith [hx.2])
    have h := hh.trans hmono
    simpa [f,G, Prod.norm_def, Real.norm_eq_abs,max_le_iff] using h
  have hz : Tendsto (fun t => z t t) (𝓝[≠] b) (𝓝 (w b)) := by
    have hdiff : Tendsto (fun t => z t t-w t) (𝓝[≠] b) (𝓝 0) := by
      apply squeeze_zero_norm' _ hG
      filter_upwards [hevent] with t ht
      simpa [Real.norm_eq_abs] using (hest t ht.1 ht.2.2 t ⟨ht.1.le,ht.2.1⟩).2
    convert hdiff.add (hwc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) using 1
    · ext t; ring
    · ring
  let J := fun t => ∫ x in a..t, u x*v t x
  let I := fun t => ∫ x in a..t, (u x)^2
  have hI : Continuous I := (intervalIntegral.differentiable_integral_of_continuous
    (huc.pow 2)).continuous
  have hJ : Tendsto J (𝓝[≠] b) (𝓝 (I b)) := by
    have hdiff : Tendsto (fun t => J t-I t) (𝓝[≠] b) (𝓝 0) := by
      have hh : Tendsto (fun t => |N| * (G t * |c-a|)) (𝓝[≠] b) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := |N|)).mul
          (hG.mul (tendsto_const_nhds (x := |c-a|))))
      apply squeeze_zero_norm' _ hh
      filter_upwards [hevent] with t ht
      have hvc : Continuous (v t) := continuous_iff_continuousAt.mpr fun x =>
        ((hv t ht.1).1 x).continuousAt
      dsimp [J,I]
      rw [← intervalIntegral.integral_sub (f := fun x => u x*v t x)
        (g := fun x => u x^2) ((huc.mul hvc).intervalIntegrable a t)
        ((huc.pow 2).intervalIntegrable a t)]
      change ‖∫ x in a..t, u x*v t x-u x^2‖ ≤ |N| * (G t * |c-a|)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
        (f := fun x => u x*v t x-u x^2) (C := |N| * G t)
        (fun x hx => ?_)).trans ?_
      · rw [uIoc_of_le ht.1.le] at hx
        have hx' : x ∈ Icc a c := ⟨hx.1.le,hx.2.trans ht.2.1⟩
        rw [show u x*v t x-u x^2 = u x*(v t x-u x) by ring, norm_mul, Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul ((hN x hx').trans (le_abs_self _))
          (hest t ht.1 ht.2.2 x hx').1 (abs_nonneg _) (abs_nonneg _)
      · rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le),abs_of_nonneg (sub_nonneg.mpr (ht.1.le.trans ht.2.1))]
        have hg : 0 ≤ G t := (abs_nonneg _).trans
          (hest t ht.1 ht.2.2 t ⟨ht.1.le,ht.2.1⟩).1
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.1 a) (mul_nonneg (abs_nonneg N) hg)
    convert hdiff.add (hI.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) using 1
    · ext t; ring
    · ring
  have hpos : 0 < I b := by
    apply intervalIntegral.integral_pos hab (huc.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    by_contra! hh
    have heq : ∀ x ∈ Icc a b, u x = 0 := fun x hx => by
      have h := hh x hx
      change (u x)^2 ≤ 0 at h
      exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
    have h0 := (hasDerivWithinAt_const a (Icc a b) (0:ℝ)).congr heq hua
    have hd := (hu a).hasDerivWithinAt (s := Icc a b)
    exact hwa ((hd.derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl,hab.le⟩)).symm.trans
      (h0.derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl,hab.le⟩)))
  have hwr : ∀ t, a < t → (lam t-lam b)*J t = -(z t t)*u t := by
    intro t ht
    obtain ⟨hvt,hzt,hva,hvb,hza⟩ := hv t ht
    have hd : ∀ x, HasDerivAt (fun x => w x*v t x-u x*z t x)
        ((lam t-lam b)*(u x*v t x)) x := by
      intro x
      convert ((hw x).mul (hvt x)).sub ((hu x).mul (hzt x)) using 1 <;> first | rfl | ring
    have hvc : Continuous (v t) := continuous_iff_continuousAt.mpr fun x => (hvt x).continuousAt
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_const.mul (huc.mul hvc)).intervalIntegrable a t)
    rw [intervalIntegral.integral_const_mul] at hh
    simpa [J,hua,hva,hvb,mul_comm (u t) (z t t)] using hh
  have hsl := (hu b).tendsto_slope
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim := (hz.neg.mul hsl).div hJ hpos.ne'
  rw [show -w b * w b / I b = -(w b)^2 / (∫ x in a..b, (u x)^2) by dsimp [I]; ring] at hlim
  apply hlim.congr'
  filter_upwards [hevent, hJ.eventually_ne hpos.ne', (self_mem_nhdsWithin : ({b}ᶜ : Set ℝ) ∈ 𝓝[≠] b)] with t ht hj hn
  have hne : t ≠ b := hn
  have h := hwr t ht.1
  simp only [slope_def_field,hub,sub_zero]
  change (-z t t * (u t / (t-b))) / J t = (lam t-lam b)/(t-b)
  field_simp [hj, sub_ne_zero.mpr hne]
  linarith

lemma reflect (V : ℝ → ℝ) (a b l : ℝ) (u w : ℝ → ℝ) (h : IsDirEig V a b l u w) :
    IsDirEig (fun x => V (-x)) (-b) (-a) l (fun x => u (-x)) (fun x => -w (-x)) := by
  obtain ⟨hu,hw,ha,hb,hwa,hwb⟩ := h
  refine ⟨?_,?_,by simpa using hb,by simpa using ha,by simpa using hwb,by simpa using hwa⟩
  · intro x
    simpa [Function.comp_def] using (hu (-x)).comp x ((hasDerivAt_id x).neg)
  · intro x
    convert ((hw (-x)).comp x ((hasDerivAt_id x).neg)).neg using 1 <;> first | rfl | simp [Function.comp_def]

end OMA.P_mo_209065

open OMA.P_mo_209065

theorem OMA.solution : type_of% @OMA.S_mo_209065.main := by
  intro V hV
  constructor
  · exact right_side V hV
  · intro b lam hex hl a hab u w hu
    have hr : ∀ t, -b < t → ∃ v z, IsDirEig (fun x => V (-x)) (-b) t (lam (-t)) v z := by
      intro t ht
      obtain ⟨v,z,h⟩ := hex (-t) (by linarith)
      exact ⟨fun x => v (-x),fun x => -z (-x),by simpa using reflect V (-t) b (lam (-t)) v z h⟩
    have hc : ContinuousOn (fun x => lam (-x)) (Ioi (-b)) :=
      hl.comp continuous_neg.continuousOn (fun x hx => by simp at hx ⊢; linarith)
    have h := right_side (fun x => V (-x)) (hV.comp continuous_neg) (-b)
      (fun x => lam (-x)) hr hc (-a) (by linarith) (fun x => u (-x))
      (fun x => -w (-x)) (by simpa using reflect V a b (lam a) u w hu)
    have h' := h.comp a ((hasDerivAt_id a).neg)
    simp [Function.comp_def, intervalIntegral.integral_comp_neg] at h'
    have hi : (∫ x in -b..-a, u (-x)^2) = ∫ x in a..b, u x^2 := by
      simpa using (intervalIntegral.integral_comp_neg (f := fun x => u x^2) (a := -b) (b := -a))
    rw [hi] at h'
    simpa [neg_div] using h'
