import OMAStatements.S_mo_307009
import Mathlib

open Real Set MeasureTheory Filter OMA.S_mo_307009
open scoped Topology
noncomputable section
namespace NashProof

lemma mono {L : ℝ} {F f : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt F (f x) x)
    (hp : ∀ x ∈ Ioo 0 L, 0 ≤ f x) : MonotoneOn F (Icc 0 L) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).deriv.symm ▸ hp x hx

lemma constant {D : Set ℝ} {F : ℝ → ℝ} (cv : Convex ℝ D)
    (hc : ContinuousOn F D) (hd : ∀ x ∈ interior D, HasDerivAt F 0 x)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) : F x = F y := by
  have m := monotoneOn_of_deriv_nonneg cv hc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv.ge)
  have a := antitoneOn_of_deriv_nonpos cv hc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv.le)
  rcases le_total x y with h|h
  · exact le_antisymm (m hx hy h) (a hx hy h)
  · exact le_antisymm (a hy hx h) (m hy hx h)

lemma boundary {u s t : ℝ → ℝ} {x v : ℝ}
    (hu : HasDerivAt u v x) (hs : HasDerivAt s (t x) x)
    (ht : Continuous t) (h : t x ≠ 0) (a : u x = 0) (b : s x = 0) :
    ContinuousAt (fun y => u y ^ 2 * t y / s y) x := by
  rw [continuousAt_iff_punctured_nhds]
  have e := ((hu.continuousAt.tendsto.mul (ht.continuousAt (x := x)).tendsto).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))).mul
    ((hasDerivAt_iff_tendsto_slope.mp hu).div (hasDerivAt_iff_tendsto_slope.mp hs) h)
  simp only [a, zero_mul] at e
  simp only [a, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div]
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hn : y - x ≠ 0 := sub_ne_zero.mpr hy
  simp only [Pi.div_apply, slope_def_field, a, b, sub_zero]
  rw [div_div_div_cancel_right₀ hn]
  ring

set_option maxHeartbeats 1400000 in
lemma wir (L : ℝ) (u v : ℝ → ℝ) (l : 0 < L)
    (du : ∀ x ∈ Icc 0 L, HasDerivAt u (v x) x)
    (cv : ContinuousOn v (Icc 0 L)) (a : u 0 = 0) (b : u L = 0) :
    (π / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 ≤ ∫ x in (0 : ℝ)..L, v x ^ 2 ∧
    ((π / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 = ∫ x in (0 : ℝ)..L, v x ^ 2 ↔
      ∃ c : ℝ, ∀ x ∈ Icc 0 L, u x = c * sin (π * x / L)) := by
  let k := π / L
  let s := fun x => sin (k * x)
  let t := fun x => k * cos (k * x)
  have kp : 0 < k := div_pos pi_pos l
  have kl : k * L = π := div_mul_cancel₀ _ l.ne'
  have sa : s 0 = 0 := by simp [s]
  have sb : s L = 0 := by simp [s, kl]
  have ct : Continuous t := by unfold t; fun_prop
  have ds (x) : HasDerivAt s (t x) x := by
    simpa [s, t, mul_comm] using ((hasDerivAt_id' x).const_mul k).sin
  have dt (x) : HasDerivAt t (-(k^2) * s x) x := by
    convert (((hasDerivAt_id' x).const_mul k).cos.const_mul k) using 1 <;> try rfl
    unfold s
    ring
  have nz (x) (hx : x ∈ Ioo 0 L) : s x ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (mul_pos kp hx.1) ((mul_lt_mul_of_pos_left hx.2 kp).trans_eq kl)).ne'
  have ha : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr l.le
  have hb : L ∈ Icc 0 L := right_mem_Icc.mpr l.le
  let f := fun x => v x ^ 2 - k ^ 2 * u x ^ 2
  have cu : ContinuousOn u (Icc 0 L) := fun x hx => (du x hx).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Icc 0 L) := (cv.pow 2).sub (continuousOn_const.mul (cu.pow 2))
  have fi := cf.integrableOn_Icc (μ := volume)
  let F := fun y => (∫ x in (0 : ℝ)..y, f x) - u y ^ 2 * t y / s y
  let g := fun x => (v x - u x * t x / s x)^2
  have fc : ContinuousOn F (Icc 0 L) := by
    apply ContinuousOn.sub
    · simpa [uIcc_of_le l.le] using intervalIntegral.continuousOn_primitive_interval
        (a := 0) (b := L) (μ := volume) (f := f) (by rwa [uIcc_of_le l.le])
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases hx.1.eq_or_lt with h|h
    · subst x
      exact boundary (du 0 ha) (ds 0) ct (by simpa [t] using kp.ne') a sa
    rcases hx.2.eq_or_lt with j|j
    · subst x
      exact boundary (du L hb) (ds L) ct (by simp [t, kl, kp.ne']) b sb
    exact (((du x hx).continuousAt.pow 2).mul ct.continuousAt).div
      (ds x).continuousAt (nz x ⟨h,j⟩)
  have df (x) (hx : x ∈ Ioo 0 L) : HasDerivAt F (g x) x := by
    have m := Icc_mem_nhds hx.1 hx.2
    have i : IntervalIntegrable f volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1.le]
      exact cf.mono (Icc_subset_Icc le_rfl hx.2.le)
    have d := intervalIntegral.integral_hasDerivAt_right i
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem fi.aestronglyMeasurable m) (cf.continuousAt m)
    have n := nz x hx
    convert d.sub ((((du x (Ioo_subset_Icc_self hx)).pow 2).mul (dt x)).div (ds x) n) using 1 <;> try rfl
    simp only [f,g,Pi.mul_apply,Pi.pow_apply]
    field_simp
    ring
  have mon := mono fc df (fun x _ => sq_nonneg _)
  have fa : F 0 = 0 := by simp [F,a]
  have fb : F L = (∫ x in (0 : ℝ)..L, v x ^ 2) - k ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 := by
    have i : IntervalIntegrable (fun x => v x ^ 2) volume 0 L := (cv.pow 2).intervalIntegrable_of_Icc l.le (μ := volume)
    have j : IntervalIntegrable (fun x => u x ^ 2) volume 0 L := (cu.pow 2).intervalIntegrable_of_Icc l.le (μ := volume)
    simp only [F, f, b, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_div, sub_zero, intervalIntegral.integral_sub i (j.const_mul (k^2)),
      intervalIntegral.integral_const_mul]
  have arg (x : ℝ) : π * x / L = k * x := by unfold k; ring
  simp_rw [arg]
  refine ⟨sub_nonneg.mp (by rw [← fb, ← fa]; exact mon ha hb l.le), ?_, ?_⟩
  · intro eq
    have fl : F L = 0 := fb.trans (sub_eq_zero.mpr eq.symm)
    have z (x) (hx : x ∈ Icc 0 L) : F x = 0 :=
      le_antisymm ((mon hx hb hx.2).trans_eq fl) (fa.symm.trans_le (mon ha hx hx.1))
    have r (x) (hx : x ∈ Ioo 0 L) : HasDerivAt (fun y => u y / s y) 0 x := by
      have d : HasDerivAt F 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhds hx.1 hx.2) z)
      have q := (df x hx).unique d
      have w := sub_eq_zero.mp (sq_eq_zero_iff.mp q)
      convert (du x (Ioo_subset_Icc_self hx)).div (ds x) (nz x hx) using 1 <;> try rfl
      rw [w, div_mul_cancel₀ _ (nz x hx), sub_self, zero_div]
    obtain ⟨y,hy,hY⟩ := exists_between l
    refine ⟨u y / s y, fun x hx => ?_⟩
    rcases hx.1.eq_or_lt with h|h
    · subst x; simp [a,s]
    rcases hx.2.eq_or_lt with j|j
    · subst x; simp [b,kl]
    exact (div_eq_iff (nz x ⟨h,j⟩)).mp (constant (convex_Ioo (0:ℝ) L)
      (fun p hp => (r p hp).continuousAt.continuousWithinAt)
      (by rw [isOpen_Ioo.interior_eq]; exact r) ⟨h,j⟩ ⟨hy,hY⟩)
  · rintro ⟨c,h⟩
    have co : F 0 = F L := by
      apply constant (convex_Icc ..) fc _ ha hb
      rw [interior_Icc]
      intro x hx
      have d : HasDerivAt u (c * t x) x := ((ds x).const_mul c).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhds hx.1 hx.2) h)
      have m := Ioo_subset_Icc_self hx
      have q : g x = 0 := by
        change (v x - u x * t x / s x)^2 = 0
        rw [(du x m).unique d, h x m]
        change (c * t x - c * s x * t x / s x)^2 = 0
        have n := nz x hx
        field_simp
        ring
      rw [← q]
      exact df x hx
    rw [fa,fb] at co
    exact (sub_eq_zero.mp co.symm).symm

set_option maxHeartbeats 1000000 in
lemma nash (u v : ℝ → ℝ) (d : ∀ x, HasDerivAt u (v x) x) (cv : Continuous v)
    (ht : Tendsto u atTop (𝓝 0)) (hb : Tendsto u atBot (𝓝 0))
    (iu : Integrable u) (i : Integrable (fun x => u x ^ 2))
    (j : Integrable (fun x => v x ^ 2)) :
    (∫ x, u x ^ 2) ^ 3 ≤ (∫ x, v x ^ 2) * (∫ x, |u x|) ^ 4 := by
  let A := ∫ x, u x ^ 2
  let B := ∫ x, |u x * v x|
  let C := ∫ x, v x ^ 2
  let D := ∫ x, |u x|
  have pa : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have pb : 0 ≤ B := integral_nonneg fun x => abs_nonneg _
  have pc : 0 ≤ C := integral_nonneg fun x => sq_nonneg _
  change A ^ 3 ≤ C * D ^ 4
  rcases pa.eq_or_lt with h|p
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]; positivity
  have m : Integrable (fun x => u x * v x) :=
    ((memLp_two_iff_integrable_sq iu.aestronglyMeasurable).mpr i).integrable_mul
      ((memLp_two_iff_integrable_sq cv.aestronglyMeasurable).mpr j)
  have cs : B ^ 2 ≤ A * C := by
    have e := integral_mono (m.abs.const_mul (2 * B * A))
      ((i.const_mul (B ^ 2)).add (j.const_mul (A ^ 2))) (by
        intro x
        change 2 * B * A * |u x * v x| ≤ B ^ 2 * u x ^ 2 + A ^ 2 * v x ^ 2
        rw [abs_mul]
        nlinarith only [sq_nonneg (B * |u x| - A * |v x|),
          show (B * |u x|)^2 = B^2 * u x^2 by rw [mul_pow,sq_abs],
          show (A * |v x|)^2 = A^2 * v x^2 by rw [mul_pow,sq_abs]])
    simp only [Pi.add_apply, integral_add (i.const_mul (B^2)) (j.const_mul (A^2)),
      integral_const_mul] at e
    apply le_of_mul_le_mul_left _ p
    change 2 * B * A * B ≤ B^2 * A + A^2 * C at e
    nlinarith only [e]
  have du (x) : HasDerivAt (fun y => u y ^ 2 / 2) (u x * v x) x := by
    convert ((d x).pow 2).div_const 2 using 1 <;> try rfl
    ring
  have sup (x) : u x ^ 2 ≤ B := by
    have e := integral_Iic_of_hasDerivAt_of_tendsto
      (du x).continuousAt.continuousWithinAt (fun y _ => du y) m.integrableOn
      ((hb.pow 2).div_const 2)
    have f := integral_Ioi_of_hasDerivAt_of_tendsto
      (du x).continuousAt.continuousWithinAt (fun y _ => du y) m.integrableOn
      ((ht.pow 2).div_const 2)
    have r := integral_add_compl (measurableSet_Iic (a := x)) m.abs
    rw [compl_Iic] at r
    have l := integral_mono (m.integrableOn (s := Iic x)) m.abs.integrableOn
      (fun y => le_abs_self _)
    have k := integral_mono (m.integrableOn (s := Ioi x)).neg m.abs.integrableOn
      (fun y => neg_le_abs _)
    simp only [Pi.neg_apply, integral_neg] at k
    unfold B
    linarith only [e,f,r,l,k]
  have w : A ≤ √B * D := by
    unfold A D
    rw [← integral_const_mul]
    apply integral_mono i (iu.abs.const_mul _)
    intro x
    have h := Real.sqrt_le_sqrt (sup x)
    rw [sqrt_sq_eq_abs] at h
    simpa [← sq, sq_abs] using mul_le_mul_of_nonneg_right h (abs_nonneg (u x))
  apply le_of_mul_le_mul_left _ p
  calc
    A * A ^ 3 = A ^ 4 := by ring
    _ ≤ (√B * D)^4 := pow_le_pow_left₀ pa w _
    _ = B^2 * D^4 := by rw [mul_pow, show (4:ℕ) = 2*2 by decide, pow_mul (√B), sq_sqrt pb]
    _ ≤ A * C * D^4 := mul_le_mul_of_nonneg_right cs (by positivity)
    _ = _ := by ring

lemma cut {a b : ℝ} (ab : a < b) {f g h : ℝ → ℝ}
    (d : ∀ x, HasDerivAt f (g x) x) (e : ∀ x, HasDerivAt g (h x) x)
    (fa : f a = 0) (fb : f b = 0) (ga : g a = 0) (gb : g b = 0) (nz : h b ≠ 0) :
    (∀ x, HasDerivAt ((Icc a b).indicator f) ((Icc a b).indicator g x) x) ∧
    Continuous ((Icc a b).indicator g) ∧
    ¬ DifferentiableAt ℝ ((Icc a b).indicator g) b ∧
    (∀ x ∈ Ioo a b, HasDerivAt ((Icc a b).indicator g) (h x) x) := by
  let S := Icc a b
  have inside (u : ℝ → ℝ) (x) (hx : x ∈ Ioo a b) : S.indicator u =ᶠ[𝓝 x] u :=
    eventually_of_mem (Icc_mem_nhds hx.1 hx.2) (fun _ hy => indicator_of_mem hy _)
  have bd (x) (hx : x ∈ S) (fx : f x = 0) (gx : g x = 0) :
      HasDerivAt (S.indicator f) (S.indicator g x) x := by
    rw [indicator_of_mem hx]
    have l : HasDerivWithinAt (S.indicator f) (g x) S x :=
      (d x).hasDerivWithinAt.congr (fun _ hy => indicator_of_mem hy _) (indicator_of_mem hx _)
    have r : HasDerivWithinAt (S.indicator f) (g x) Sᶜ x := by
      rw [gx]
      exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr
        (fun _ hy => indicator_of_notMem hy _) ((indicator_of_mem hx f).trans fx)
    simpa using l.union r
  refine ⟨?_, ?_, ?_, fun x hx => (e x).congr_of_eventuallyEq (inside g x hx)⟩
  · intro x
    by_cases hx : x ∈ S
    · rcases hx.1.eq_or_lt with q|q
      · subst x; exact bd a hx fa ga
      rcases hx.2.eq_or_lt with r|r
      · subst x; exact bd b hx fb gb
      rw [indicator_of_mem hx]
      exact (d x).congr_of_eventuallyEq (inside f x ⟨q,r⟩)
    rw [indicator_of_notMem hx]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx)
        (fun _ hy => indicator_of_notMem hy _))
  · apply continuous_indicator
    · rw [frontier_Icc ab.le]
      simp [ga,gb]
    exact (show Continuous g from continuous_iff_continuousAt.mpr
      fun x => (e x).continuousAt).continuousOn
  · intro hd
    have m := right_mem_Icc.mpr ab.le
    have l : HasDerivWithinAt (S.indicator g) (h b) S b :=
      (e b).hasDerivWithinAt.congr (fun _ hy => indicator_of_mem hy _) (indicator_of_mem m _)
    have r : HasDerivWithinAt (S.indicator g) 0 (Ioi b) b :=
      (hasDerivAt_const b (0:ℝ)).hasDerivWithinAt.congr
        (fun y hy => indicator_of_notMem (show y ∉ S from fun w => not_lt_of_ge w.2 hy) _)
        ((indicator_of_mem m g).trans gb)
    have q := uniqueDiffOn_Icc ab b m
    have p := uniqueDiffWithinAt_Ioi b
    exact nz ((l.derivWithin q).symm.trans ((hd.hasDerivAt.hasDerivWithinAt.derivWithin q).trans
      ((hd.hasDerivAt.hasDerivWithinAt.derivWithin p).symm.trans (r.derivWithin p))))

lemma moment {a b : ℝ} (ab : a ≤ b) {u f F : ℝ → ℝ}
    (onS : ∀ x ∈ Icc a b, u x = f x) (offS : ∀ x ∉ Icc a b, u x = 0)
    (cf : Continuous f) (d : ∀ x, HasDerivAt F (f x) x) :
    Integrable u ∧ (∫ x, u x) = F b - F a := by
  have eq : u = (Icc a b).indicator f := by
    ext x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, onS x hx]
    rw [indicator_of_notMem hx, offS x hx]
  rw [eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ab]
  exact ⟨(integrable_indicator_iff measurableSet_Icc).mpr cf.integrableOn_Icc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      (cf.intervalIntegrable _ _)⟩

set_option maxHeartbeats 800000 in
lemma trig {a b k : ℝ} (ab : a ≤ b) (kp : 0 < k) {s t : ℝ → ℝ}
    (ds : ∀ x, HasDerivAt s (k * t x) x) (dt : ∀ x, HasDerivAt t (-k * s x) x)
    (sa : s a = 0) (sb : s b = 0) (A B C : ℝ) (u : ℝ → ℝ)
    (onS : ∀ x ∈ Icc a b, u x = A + B * t x + C * (t x ^ 2 - s x ^ 2))
    (offS : ∀ x ∉ Icc a b, u x = 0) :
    Integrable u ∧ (∫ x, u x) = A * (b - a) := by
  let F := fun x => A * x + B / k * s x + C / k * (s x * t x)
  have cs : Continuous s := continuous_iff_continuousAt.mpr fun x => (ds x).continuousAt
  have ct : Continuous t := continuous_iff_continuousAt.mpr fun x => (dt x).continuousAt
  have d (x) : HasDerivAt F (A + B * t x + C * (t x ^ 2 - s x ^ 2)) x := by
    convert (((hasDerivAt_id' x).const_mul A).add ((ds x).const_mul (B/k))).add
      (((ds x).mul (dt x)).const_mul (C/k)) using 1 <;> try rfl
    field_simp
    ring
  have e := moment ab onS offS (by fun_prop) d
  exact ⟨e.1, e.2.trans (by simp [F,sa,sb]; ring)⟩

set_option maxHeartbeats 1800000 in
lemma extremal (c R o : ℝ) (cp : 0 < c) (rp : 0 < R) :
    ∃ v : ℝ → ℝ,
      (∀ x, HasDerivAt (carlenLossExtremal c R o) (v x) x) ∧ Continuous v ∧
      v (o - R) = 0 ∧ v (o + R) = 0 ∧ ¬ DifferentiableAt ℝ v (o + R) ∧
      (∀ x ∈ Ioo (o - R) (o + R),
        HasDerivAt v (-c * (π / R) ^ 2 * cos (π * (x - o) / R)) x) ∧
      Integrable (carlenLossExtremal c R o) ∧
      Integrable (fun x => carlenLossExtremal c R o x ^ 2) ∧
      Integrable (fun x => v x ^ 2) ∧
      (∫ x, carlenLossExtremal c R o x ^ 2) ^ 3 =
        (27 / (16 * π ^ 2)) * (∫ x, v x ^ 2) * (∫ x, |carlenLossExtremal c R o x|) ^ 4 := by
  let a := o - R
  let b := o + R
  let S := Icc a b
  let k := π / R
  let z := fun x => π * (x - o) / R
  let s := fun x => sin (z x)
  let t := fun x => cos (z x)
  let f := fun x => c * (1 + t x)
  let g := fun x => (-c * k) * s x
  let u := S.indicator f
  let v := S.indicator g
  have ab : a < b := by unfold a b; linarith
  have kp : 0 < k := div_pos pi_pos rp
  have za : z a = -π := by unfold z a; field_simp; ring
  have zb : z b = π := by unfold z b; field_simp; ring
  have sa : s a = 0 := by simp [s,za]
  have sb : s b = 0 := by simp [s,zb]
  have ta : t a = -1 := by simp [t,za]
  have tb : t b = -1 := by simp [t,zb]
  have dz (x) : HasDerivAt z k x := by
    simpa [k,z] using (((hasDerivAt_id' x).sub_const o).const_mul π).div_const R
  have ds (x) : HasDerivAt s (k * t x) x := by
    simpa [s,t,mul_comm] using (dz x).sin
  have dt (x) : HasDerivAt t (-k * s x) x := by
    simpa [s,t,mul_comm] using (dz x).cos
  have df (x) : HasDerivAt f (g x) x := by
    convert ((dt x).const_add 1).const_mul c using 1 <;> try rfl
    unfold g
    ring
  have dg (x) : HasDerivAt g (-c * k^2 * t x) x := by
    convert (ds x).const_mul (-c*k) using 1 <;> try rfl
    ring
  have h := cut ab df dg (by simp [f,ta]) (by simp [f,tb]) (by simp [g,sa])
    (by simp [g,sb]) (by simp [tb,cp.ne',kp.ne'])
  have eq : carlenLossExtremal c R o = u := by
    ext x
    have m : |x - o| ≤ R ↔ x ∈ S := by
      rw [abs_le]
      change _ ↔ o - R ≤ x ∧ x ≤ o + R
      constructor <;> intro hx <;> constructor <;> linarith
    by_cases hx : x ∈ S
    · rw [carlenLossExtremal, if_pos (m.mpr hx)]
      exact (indicator_of_mem hx f).symm
    rw [carlenLossExtremal, if_neg (mt m.mp hx)]
    exact (indicator_of_notMem hx f).symm
  rw [eq]
  refine ⟨v,h.1,h.2.1,?_,?_,h.2.2.1,h.2.2.2,?_⟩
  · change S.indicator g a = 0
    rw [indicator_of_mem (left_mem_Icc.mpr ab.le)]
    simp [g,sa]
  · change S.indicator g b = 0
    rw [indicator_of_mem (right_mem_Icc.mpr ab.le)]
    simp [g,sb]
  have tri := trig ab.le kp ds dt sa sb
  have one := tri c c 0 u (by
    intro x hx
    rw [show u x = f x from indicator_of_mem hx f]
    unfold f
    ring) (fun _ hx => indicator_of_notMem hx f)
  have st (x) : s x ^ 2 + t x ^ 2 = 1 := sin_sq_add_cos_sq _
  have two := tri (3*c^2/2) (2*c^2) (c^2/2) (fun x => u x ^ 2) (by
    intro x hx
    rw [show u x = f x from indicator_of_mem hx f]
    unfold f
    rw [show s x ^ 2 = 1 - t x ^ 2 by linarith [st x]]
    ring) (by intro x hx; simp [u,indicator_of_notMem (show x ∉ S from hx)])
  have three := tri (c^2*k^2/2) 0 (-(c^2*k^2/2)) (fun x => v x ^ 2) (by
    intro x hx
    rw [show v x = g x from indicator_of_mem hx g]
    unfold g
    rw [show t x ^ 2 = 1 - s x ^ 2 by linarith [st x]]
    ring) (by intro x hx; simp [v,indicator_of_notMem (show x ∉ S from hx)])
  have pos (x) : |u x| = u x := by
    apply abs_of_nonneg
    by_cases hx : x ∈ S
    · rw [show u x = f x from indicator_of_mem hx f]
      exact mul_nonneg cp.le (by unfold t; linarith [neg_one_le_cos (z x)])
    exact le_of_eq (indicator_of_notMem hx f).symm
  refine ⟨one.1,two.1,three.1,?_⟩
  simp_rw [pos,one.2,two.2,three.2]
  rw [show b - a = 2*R by unfold a b; ring]
  unfold k
  have pp := pi_pos
  field_simp
  ring

end NashProof

theorem OMA.solution : type_of% @OMA.S_mo_307009.main :=
  ⟨NashProof.wir, NashProof.nash, NashProof.extremal⟩
