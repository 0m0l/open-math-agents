import OMAStatements.S_mo_347232

open Real Set Filter
open scoped ContDiff Topology ComplexConjugate

namespace OMA.S_mo_347232

section

@[simp] theorem roll_zero (x : State) : roll x 0 = x := by
  simp [roll]

theorem roll_add (x : State) (u v : ℝ) : roll x (u+v) = roll (roll x u) v := by
  apply Prod.ext <;> simp only [roll, cos_add, sin_add] <;> module

theorem roll_pi (x : State) : roll x π = -x := by
  apply Prod.ext <;> simp [roll]

@[simp] theorem spin_zero (x : State) : spin 0 x = x := by
  simp [spin, rot]

theorem spin_add (x : State) (a b : ℝ) : spin (a+b) x = spin b (spin a x) := by
  rw [add_comm]
  simp [spin, rot, add_mul, Complex.exp_add, mul_assoc]

theorem roll_spin (x : State) (a u : ℝ) : roll (spin a x) u = spin a (roll x u) := by
  ext <;> simp [spin, rot, roll, Complex.real_smul] <;> ring

@[simp] theorem J_spin (x : State) (a : ℝ) : J (spin a x) = J x := by
  have hw : conj (Complex.exp (a * Complex.I)) * Complex.exp (a * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  unfold J
  simp only [spin, rot, map_mul]
  congr 1
  conv_rhs => rw [← one_mul (conj _ * _), ← hw]
  ring

@[simp] theorem J_roll (x : State) (u : ℝ) : J (roll x u) = J x := by
  simp [J, roll, Complex.real_smul, -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination (x.1.1.re * x.2.1.im - x.1.1.im * x.2.1.re) * sin_sq_add_cos_sq u

@[simp] theorem J_flow (h : ℝ → ℝ) (x : State) (u : ℝ) :
    J (flow h x u) = J x := by simp [flow]

@[simp] theorem flow_zero (h : ℝ → ℝ) (x : State) : flow h x 0 = x := by
  simp [flow, turn]

@[simp] theorem clock_zero (h : ℝ → ℝ) (x : State) : clock h x 0 = 0 := by
  simp [clock]

@[simp] theorem pos_zero (h : ℝ → ℝ) (x : State) : pos h x 0 = x.1 := by
  simp [pos]

end

section

theorem Frame.roll {x : State} (hx : Frame x) (u : ℝ) : Frame (roll x u) := by
  rcases hx with ⟨hp,hv,hperp⟩
  simp [Frame, Sphere, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    OMA.S_mo_347232.roll, Complex.real_smul, -Complex.ofReal_cos, -Complex.ofReal_sin] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination cos u ^ 2 * hp + sin u ^ 2 * hv +
      (2*cos u*sin u) * hperp + sin_sq_add_cos_sq u
  · linear_combination sin u ^ 2 * hp + cos u ^ 2 * hv -
      (2*cos u*sin u) * hperp + sin_sq_add_cos_sq u
  · linear_combination -(cos u*sin u) * hp + (cos u*sin u) * hv +
      (cos u ^ 2 - sin u ^ 2) * hperp

theorem Frame.spin {x : State} (hx : Frame x) (a : ℝ) : Frame (spin a x) := by
  rcases hx with ⟨hp,hv,hperp⟩
  have hw : conj (Complex.exp (a * Complex.I)) * Complex.exp (a * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simpa [Sphere, OMA.S_mo_347232.spin, rot, norm_mul] using hp
  · simpa [Sphere, OMA.S_mo_347232.spin, rot, norm_mul] using hv
  · simp only [OMA.S_mo_347232.spin, rot, map_mul]
    rw [mul_mul_mul_comm, hw, one_mul]
    exact hperp

theorem Frame.flow {x : State} (hx : Frame x) (h : ℝ → ℝ) (u : ℝ) :
    Frame (flow h x u) := (hx.roll u).spin _

theorem Frame.pos {x : State} (hx : Frame x) (h : ℝ → ℝ) (u : ℝ) :
    Sphere (pos h x u) := (hx.flow h u).1

theorem Frame.flip {x : State} (hx : Frame x) : Frame (x.1,-x.2) := by
  rcases hx with ⟨hp,hv,hperp⟩
  refine ⟨hp, by simpa [Sphere] using hv, ?_⟩
  simp at hperp ⊢
  linarith

end

section

variable {h : ℝ → ℝ}

theorem Profile.twist_cont (hh : Profile h) : Continuous (twist h) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : 1/2 < |z|
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hz)] with t ht
    simp [twist, hh.2.2.1 t (le_of_lt ht)]
  · apply hh.1.continuous.continuousAt.div (by fun_prop)
    rw [not_lt, abs_le] at hz
    nlinarith [hz.1,hz.2]

theorem height_cont (x : State) : Continuous fun u => (roll x u).1.2 := by
  unfold roll
  fun_prop

theorem Profile.time_cont (hh : Profile h) (x : State) :
    Continuous fun u => 1 + h (roll x u).1.2 :=
  continuous_const.add (hh.1.continuous.comp (height_cont x))

theorem Profile.time_deriv (hh : Profile h) (x : State) (u : ℝ) :
    HasDerivAt (clock h x) (1 + h (roll x u).1.2) u := by
  have hf := hh.time_cont x
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem Profile.mono (hh : Profile h) (x : State) : StrictMono (clock h x) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(hh.time_deriv x u).deriv]
  exact hh.2.2.2 _

theorem Profile.turn_deriv (hh : Profile h) (x : State) (u : ℝ) :
    HasDerivAt (turn h x) (J x * twist h (roll x u).1.2) u := by
  have hf : Continuous fun u => twist h (roll x u).1.2 := hh.twist_cont.comp (height_cont x)
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_mul _

end

section

theorem rot_deriv {a : ℝ → ℝ} {f : ℝ → Pt} {a' u : ℝ} {f' : Pt}
    (ha : HasDerivAt a a' u) (hf : HasDerivAt f f' u) :
    HasDerivAt (fun s => rot (a s) (f s)) (rot (a u) f' + axial a' (rot (a u) (f u))) u := by
  have h₁ : HasDerivAt (fun s => (f s).1) f'.1 u :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u hf
  have h₂ : HasDerivAt (fun s => (f s).2) f'.2 u :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u hf
  convert (((ha.ofReal_comp.mul_const Complex.I).cexp.mul h₁).prodMk h₂) using 1
  · rfl
  apply Prod.ext <;> simp [rot, axial]
  ring

theorem Profile.equations {h : ℝ → ℝ} (hh : Profile h) : Equations h := by
  intro x hx
  refine ⟨flow_zero _ _, clock_zero _ _, hh.mono x, ?_⟩
  intro u
  refine ⟨hx.flow h u, hh.time_deriv x u, ?_⟩
  rw [J_flow]
  have hp : HasDerivAt (fun s => (roll x s).1) (roll x u).2 u :=
    ((hasDerivAt_cos u).smul_const x.1).add ((hasDerivAt_sin u).smul_const x.2)
  have hv : HasDerivAt (fun s => (roll x s).2) (-(roll x u).1) u := by
    convert (((hasDerivAt_sin u).neg.smul_const x.1).add
      ((hasDerivAt_cos u).smul_const x.2)) using 1
    all_goals first | rfl | (unfold roll; dsimp; module)
  have ht := hh.turn_deriv x u
  have hn (p : Pt) : rot (turn h x u) (-p) = -rot (turn h x u) p := by
    apply Prod.ext <;> simp [rot]
  have hvv := rot_deriv ht hv
  rw [hn] at hvv
  exact (rot_deriv ht hp).prodMk hvv

end

section

variable {h : ℝ → ℝ}

theorem phase_cocycle {f : ℝ → ℝ} (hf : Continuous f) (h : ℝ → ℝ) (x : State) (u v : ℝ) :
    (∫ s in (0:ℝ)..u+v, f (roll x s).1.2) =
      (∫ s in (0:ℝ)..u, f (roll x s).1.2) +
      (∫ s in (0:ℝ)..v, f (roll (flow h x u) s).1.2) := by
  have hc : Continuous fun s => f (roll x s).1.2 := hf.comp (height_cont x)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := u)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  congr 1
  have he := intervalIntegral.integral_comp_add_left (a := 0) (b := v)
    (fun s => f (roll x s).1.2) u
  rw [add_zero] at he
  rw [← he]
  simp only [flow, roll_add, roll_spin]
  rfl

theorem Profile.clock_add (hh : Profile h) (x : State) (u v : ℝ) :
    clock h x (u+v) = clock h x u + clock h (flow h x u) v :=
  phase_cocycle (continuous_const.add hh.1.continuous) h x u v

theorem Profile.turn_add (hh : Profile h) (x : State) (u v : ℝ) :
    turn h x (u+v) = turn h x u + turn h (flow h x u) v := by
  unfold turn
  rw [phase_cocycle hh.twist_cont h x u v, mul_add, J_flow]

theorem Profile.flow_add (hh : Profile h) (x : State) (u v : ℝ) :
    flow h x (u+v) = flow h (flow h x u) v := by
  conv_lhs => unfold flow; rw [hh.turn_add, spin_add, roll_add, ← roll_spin]
  rfl

end

section

theorem zero_integral {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ s ∈ uIcc a b, f s = 0) :
    (∫ s in a..b, f s) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => 0) hf]
  simp

theorem odd_half {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) (r : ℝ) :
    (∫ s in (0:ℝ)..π, f (r*cos s)) = 0 := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
    (fun s => f (r*cos s)) π
  simp only [sub_self, sub_zero, cos_pi_sub, mul_neg, hf, intervalIntegral.integral_neg] at e
  linarith

theorem shifted_half {g : ℝ → ℝ} (hg : Continuous g) (hg' : ∀ s, g (π+s) = -g s)
    (a : ℝ) (h0 : ∀ s ∈ uIcc 0 a, g s = 0)
    (ha : (∫ s in a..a+π, g s) = 0) : (∫ s in (0:ℝ)..π, g s) = 0 := by
  have e := intervalIntegral.integral_comp_add_left (a := 0) (b := a) g π
  simp only [hg', intervalIntegral.integral_neg, zero_integral h0, neg_zero, add_zero] at e
  have e₁ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hg.intervalIntegrable 0 a)
    (hg.intervalIntegrable a (a+π))
  have e₂ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hg.intervalIntegrable 0 π)
    (hg.intervalIntegrable π (a+π))
  rw [add_comm π a] at e
  rw [ha, zero_integral h0, zero_add] at e₁
  rwa [← e, add_zero, ← e₁] at e₂

end

section

theorem cap_integral {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, f (-t) = -f t)
    (hz : ∀ t, 1/2 ≤ |t| → f t = 0) {x : State} (hx : 1/2 < |x.1.2|) :
    (∫ s in (0:ℝ)..π, f (roll x s).1.2) = 0 := by
  let a := arctan (x.2.2 / x.1.2)
  let r := x.1.2 / cos a
  have ha : a ∈ Ioo (-(π/2)) (π/2) :=
    ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  have hc := cos_pos_of_mem_Ioo ha
  have hx0 := abs_pos.mp (lt_trans (by norm_num) hx)
  have hr : r*cos a = x.1.2 := div_mul_cancel₀ _ hc.ne'
  have hs : r*sin a = x.2.2 := by
    calc r*sin a = x.1.2 * tan a := by
          rw [tan_eq_sin_div_cos]
          unfold r
          ring
         _ = x.2.2 := by unfold a; rw [tan_arctan, mul_div_cancel₀ _ hx0]
  have hroll (s : ℝ) : (roll x s).1.2 = r*cos (s-a) := by
    rw [cos_sub]
    change cos s*x.1.2 + sin s*x.2.2 = _
    linear_combination -cos s * hr - sin s * hs
  refine shifted_half (hf.comp (height_cont x)) ?_ a ?_ ?_
  · intro s
    rw [hroll, hroll, add_sub_assoc, add_comm π, cos_add_pi, mul_neg, hn]
  · intro s hs'
    apply hz
    rw [hroll]
    have ha' : |a| ≤ π := abs_le.mpr ⟨by linarith [ha.1,pi_pos], by linarith [ha.2,pi_pos]⟩
    have hsa : |s-a| ≤ |a| := by
      rcases mem_uIcc.mp hs' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonneg (h₁.trans h₂)]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (h₁.trans h₂)]
        linarith
    have hcos := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha' hsa
    rw [cos_abs, cos_abs] at hcos
    have hh := mul_le_mul_of_nonneg_left hcos (abs_nonneg r)
    rw [← hr, abs_mul, abs_of_pos hc] at hx
    rw [abs_mul, abs_of_pos (hc.trans_le hcos)]
    exact hx.le.trans hh
  · have he := intervalIntegral.integral_comp_add_left (a := 0) (b := π)
      (fun s => f (roll x s).1.2) a
    rw [add_zero] at he
    change (∫ s in a..a+π, f (roll x s).1.2) = 0
    rw [← he]
    simp only [hroll, add_sub_cancel_left]
    exact odd_half hn r

end

section

variable {h : ℝ → ℝ} {x : State}

theorem Profile.cap_clock (hh : Profile h) (hx : 1/2 < |x.1.2|) : clock h x π = π := by
  have hc : Continuous fun s => h (roll x s).1.2 := hh.1.continuous.comp (height_cont x)
  unfold clock
  rw [intervalIntegral.integral_add (intervalIntegrable_const) (hc.intervalIntegrable _ _),
    cap_integral hh.1.continuous hh.2.1 hh.2.2.1 hx]
  simp

theorem Profile.cap_turn (hh : Profile h) (hx : 1/2 < |x.1.2|) : turn h x π = 0 := by
  have hn (t : ℝ) : twist h (-t) = -twist h t := by
    simp [twist, hh.2.1, neg_div]
  have hz (t : ℝ) (ht : 1/2 ≤ |t|) : twist h t = 0 := by
    simp [twist, hh.2.2.1 t ht]
  unfold turn
  rw [cap_integral hh.twist_cont hn hz hx, mul_zero]

theorem Profile.cap_flow (hh : Profile h) (hx : 1/2 < |x.1.2|) : flow h x π = -x := by
  rw [flow, hh.cap_turn hx, spin_zero, roll_pi]

theorem Profile.cap_pos (hh : Profile h) (hx : 1/2 < |x.1.2|) : pos h x π = -x.1 := by
  rw [pos, hh.cap_flow hx]
  rfl

theorem cap_tail {u s : ℝ} (hu : 0 < u) (hus : u ≤ s) (hs : s ≤ π)
    (hup : u < π) (hz : (roll x u).1.2 = -x.1.2) : |x.1.2| ≤ |(roll x s).1.2| := by
  change cos u * x.1.2 + sin u * x.2.2 = -x.1.2 at hz
  have hsu := sin_nonneg_of_nonneg_of_le_pi (hu.le.trans hus) hs
  have hsu' := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hus) (by linarith : s-u ≤ π)
  have hle : sin u ≤ sin s + sin (s-u) := by
    have he : sin u = sin s * cos (s-u) - cos s * sin (s-u) := by
      rw [← sin_sub, sub_sub_cancel]
    rw [he]
    nlinarith [cos_le_one (s-u), neg_one_le_cos s]
  have hpos := sin_pos_of_pos_of_lt_pi hu hup
  have he : sin u * (roll x s).1.2 = -(sin s + sin (s-u)) * x.1.2 := by
    change sin u * (cos s * x.1.2 + sin s * x.2.2) = _
    rw [sin_sub]
    linear_combination sin s * hz
  apply le_of_mul_le_mul_left _ hpos
  rw [← abs_of_pos hpos, ← abs_mul, ← abs_mul, he, abs_mul, abs_mul, abs_neg, abs_of_pos hpos,
    abs_of_pos (hpos.trans_le hle)]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

end

section

variable {h : ℝ → ℝ} {x : State}

theorem roll_cos (hx : Frame x) (u : ℝ) :
    (conj x.1.1 * (roll x u).1.1).re + x.1.2 * (roll x u).1.2 = cos u := by
  rcases hx with ⟨hp,_,hperp⟩
  simp [roll, Sphere, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.real_smul, -Complex.ofReal_cos, -Complex.ofReal_sin] at *
  linear_combination cos u * hp + sin u * hperp

theorem roll_first (hx : Frame x) {u : ℝ} (hu : 0 ≤ u) (hup : u < π) :
    (roll x u).1 ≠ -x.1 := by
  intro he
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi hu le_rfl hup
  have h₂ := roll_cos hx π
  have h₃ := roll_cos hx u
  rw [roll_pi] at h₂
  rw [he] at h₃
  exact h₁.ne (h₂.symm.trans h₃)

theorem Profile.cap_first (hh : Profile h) (hx : Frame x) (hc : 1/2 < |x.1.2|)
    {u : ℝ} (hu : 0 ≤ u) (hup : u < π) : pos h x u ≠ -x.1 := by
  intro he
  apply roll_first hx hu hup
  by_cases hu0 : u = 0
  · simpa [hu0] using he
  have hz : (roll x u).1.2 = -x.1.2 := congrArg Prod.snd he
  have ht : (∫ s in u..π, twist h (roll x s).1.2) = 0 := by
    refine zero_integral ?_
    rw [uIcc_of_le hup.le]
    intro s hs
    have htail := cap_tail (hu.lt_of_ne (Ne.symm hu0)) hs.1 hs.2 hup hz
    simp [twist, hh.2.2.1 _ (hc.le.trans htail)]
  have hf : Continuous fun s => twist h (roll x s).1.2 := hh.twist_cont.comp (height_cont x)
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u π)
  rw [ht, add_zero] at e
  have heq : turn h x u = 0 := by
    rw [turn, e]
    exact hh.cap_turn hc
  rw [pos, flow, heq, spin_zero] at he
  exact he

theorem Profile.wiedersehen (hh : Profile h) {p : Pt} (hc : 1/2 < |p.2|) :
    Wiedersehen h p := by
  rintro x hx rfl
  refine ⟨hh.cap_clock hc, hh.cap_pos hc, fun u hu hut => hh.cap_first hx hc hu ?_⟩
  exact (hh.mono x).lt_iff_lt.mp (hut.trans_eq (hh.cap_clock hc).symm)

end

section

variable {h : ℝ → ℝ} {d : Pt → Pt → ℝ} {x y : State}

theorem Profile.backwards (hh : Profile h) {a b u : ℝ}
    (he : flow h y u = flow h x b)
    (ht : clock h y u = clock h x b - clock h x a) :
    u = b - a ∧ ∀ s ∈ Icc 0 u, pos h y s = pos h x (a+s) := by
  have heq : u = b-a := by
    have e₁ := hh.clock_add y u (-u)
    have e₂ := hh.clock_add x b (a-b)
    rw [he, ht, add_neg_cancel, clock_zero] at e₁
    rw [add_sub_cancel] at e₂
    have e : -u = a-b := (hh.mono _).injective (by linarith)
    linarith
  have hy : y = flow h x a := by
    rw [← flow_zero h y, ← add_neg_cancel u, hh.flow_add, he, ← hh.flow_add]
    rw [show b + -u = a by linarith]
  refine ⟨heq, fun s _ => ?_⟩
  rw [pos, pos, hy, hh.flow_add]

theorem Comparison.dist_le (hd : Comparison h d) (hx : Frame x) {u : ℝ} (hu : 0 ≤ u) :
    d x.1 (pos h x u) ≤ clock h x u := by
  simpa using hd.2.2.2.1 x hx 0 u hu

theorem Comparison.antipodal (hd : Comparison h d) (hh : Profile h)
    {p : Pt} (hp : Sphere p) (hc : 1/2 < |p.2|) : d p (-p) = π := by
  have hp' : Sphere (-p) := by simpa [Sphere] using hp
  obtain ⟨x,hx,rfl,u,hu,he,ht⟩ := hd.2.2.1 p (-p) hp hp'
  apply le_antisymm
  · have e := hd.dist_le hx pi_pos.le
    rwa [hh.cap_clock hc,hh.cap_pos hc] at e
  · rw [ht, ← hh.cap_clock hc]
    apply (hh.mono x).monotone
    exact le_of_not_gt fun hl => hh.cap_first hx hc hu hl he

theorem Frame.velocity_ne {x : State} (hx : Frame x) : -x.2 ≠ x.2 := by
  intro he
  have h0 : x.2 = 0 := by
    calc x.2 = (1/2:ℝ) • (x.2 + x.2) := by module
         _ = 0 := by rw [neg_eq_iff_add_eq_zero.mp he, smul_zero]
  have hv := hx.2.1
  simp [Sphere, h0] at hv

end

section

variable {h : ℝ → ℝ} {d : Pt → Pt → ℝ} {x : State} {p : Pt}

theorem Comparison.cap_cut (hd : Comparison h d) (hh : Profile h)
    (hx : Frame x) (hc : 1/2 < |x.1.2|) {u : ℝ}
    (ht : d x.1 (pos h x u) = clock h x u) : u ≤ π := by
  by_contra! hu
  let y : State := (x.1,-x.2)
  have hy : Frame y := hx.flip
  have hc' : 1/2 < |y.1.2| := hc
  have he : pos h y π = pos h x π := by rw [hh.cap_pos hc, hh.cap_pos hc']
  have hv := hd.2.2.2.2 y x hy hx 0 π π u pi_pos hu he (by
    rw [pos_zero, clock_zero, hh.cap_clock hc, hh.cap_clock hc']
    change d x.1 _ = _
    rw [ht]
    ring)
  rw [hh.cap_flow hc, hh.cap_flow hc'] at hv
  exact hx.velocity_ne (neg_injective hv)

theorem Comparison.sum_dist (hd : Comparison h d) (hh : Profile h)
    (hp : Sphere p) (hc : 1/2 < |p.2|) {q : Pt} (hq : Sphere q) :
    d p q + d (-p) q ≤ π := by
  obtain ⟨x,hx,rfl,u,_,rfl,ht⟩ := hd.2.2.1 p q hp hq
  have hcut := hd.cap_cut hh hx hc ht
  have hd' := hd.2.2.2.1 x hx u π hcut
  rw [hh.cap_clock hc, hh.cap_pos hc] at hd'
  have hneg : Sphere (-x.1) := by simpa [Sphere] using hp
  rw [hd.1 _ _ hneg hq, ht]
  linarith

theorem Comparison.diameter (hd : Comparison h d) (hh : Profile h)
    (hp : Sphere p) (hc : 1/2 < |p.2|) {q r : Pt} (hq : Sphere q) (hr : Sphere r) :
    d q r ≤ π := by
  have hneg : Sphere (-p) := by simpa [Sphere] using hp
  have h₁ := hd.2.1 _ _ _ hq hp hr
  have h₂ := hd.2.1 _ _ _ hq hneg hr
  rw [hd.1 _ _ hq hp] at h₁
  rw [hd.1 _ _ hq hneg] at h₂
  linarith [hd.sum_dist hh hp hc hq, hd.sum_dist hh hp hc hr]

end

section

variable {h : ℝ → ℝ} {d : Pt → Pt → ℝ} {x : State}

theorem Comparison.segment (hd : Comparison h d) (hh : Profile h)
    (hx : Frame x) (hc : 1/2 < |x.1.2|) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ π) :
    d (pos h x a) (pos h x b) = clock h x b - clock h x a := by
  apply le_antisymm (hd.2.2.2.1 x hx a b hab)
  have h₁ := hd.2.1 _ _ _ hx.1 (hx.pos h a) (hx.pos h π)
  have h₂ := hd.2.1 _ _ _ (hx.pos h a) (hx.pos h b) (hx.pos h π)
  have h₃ := hd.2.2.2.1 x hx b π hb
  rw [hh.cap_pos hc, hd.antipodal hh hx.1 hc] at h₁
  rw [hh.cap_pos hc] at h₂
  rw [hh.cap_pos hc, hh.cap_clock hc] at h₃
  linarith [hd.dist_le hx ha]

theorem Comparison.blaschke (hd : Comparison h d) (hh : Profile h)
    {p : Pt} (hp : Sphere p) (hc : 1/2 < |p.2|) : Blaschke h d p := by
  refine ⟨hd.antipodal hh hp hc, fun _ _ => hd.diameter hh hp hc, ?_⟩
  rintro x hx rfl a b ha hab hb
  have hb' := (hh.mono x).lt_iff_lt.mp (hb.trans_eq (hh.cap_clock hc).symm)
  refine ⟨hd.segment hh hx hc ha hab hb'.le, ?_⟩
  intro y hy he u hu hq ht
  rcases hu.eq_or_lt with hu0 | hup
  · have hab' : a = b := (hh.mono x).injective (by rw [← hu0, clock_zero] at ht; linarith)
    rw [← hu0, hab', sub_self]
    refine ⟨rfl, ?_⟩
    intro s hs
    have es := le_antisymm hs.2 hs.1
    rw [es, pos_zero, he, hab', add_zero]
  · have hv := hd.2.2.2.2 y x hy hx 0 u b π hup hb' hq (by
      rw [pos_zero, he, hd.segment hh hx hc ha (hab.trans hb'.le) le_rfl, clock_zero, ht]
      ring)
    exact hh.backwards (Prod.ext hq hv) ht

end

section

theorem nonround : ∃ h : ℝ → ℝ, Profile h ∧ curvature h 0 ≠ curvature h (1/8) := by
  let b : ContDiffBump (0:ℝ) := ⟨1/4,1/2, by norm_num, by norm_num⟩
  let h (z : ℝ) := z * b z
  have hz (z : ℝ) (h₁ : 1/2 ≤ |z|) : h z = 0 := by
    have he : b.rOut ≤ dist z 0 := by rw [Real.dist_eq, sub_zero]; exact h₁
    exact mul_eq_zero_of_right _ (b.zero_of_le_dist he)
  have hp (z : ℝ) : 0 < 1 + h z := by
    by_cases h₁ : 1/2 ≤ |z|
    · rw [hz z h₁]; norm_num
    have h₂ := (abs_lt.mp (lt_of_not_ge h₁)).1
    have h₃ : 0 ≤ b z := b.nonneg
    have h₄ : b z ≤ 1 := b.le_one
    unfold h
    nlinarith
  have hodd (z : ℝ) : h (-z) = -h z := by simp [h, b.neg]
  have hsm : ContDiff ℝ ∞ h := contDiff_id.mul b.contDiff
  refine ⟨h, ⟨hsm, hodd, hz, hp⟩, ?_⟩
  have he : h =ᶠ[𝓝 (1/8)] id := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by norm_num : |(1:ℝ)/8| < 1/4))] with z hz'
    have he' : z ∈ Metric.closedBall (0:ℝ) b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (show |z| < 1/4 from hz').le
    simp [h, b.one_of_mem_closedBall he']
  have h0 : h 0 = 0 := by simp [h]
  unfold curvature
  rw [h0, he.eq_of_nhds, he.deriv_eq]
  norm_num

theorem many (n : ℕ) : ∃ f : Fin n → Pt, Function.Injective f ∧
    ∀ i, Sphere (f i) ∧ 1/2 < |(f i).2| := by
  let z (i : Fin n) : ℝ := 1 - 1 / ((i.val:ℝ) + 3)
  have hz (i : Fin n) : 1/2 < z i ∧ z i ≤ 1 := by
    have h : 1 / ((i.val:ℝ)+3) < 1/2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    unfold z
    constructor
    · linarith
    · exact sub_le_self _ (by positivity)
  refine ⟨fun i => ((√(1-z i^2):ℝ),z i), ?_, ?_⟩
  · intro i j e
    have he : z i = z j := congrArg Prod.snd e
    simp [z] at he
    exact Fin.ext he
  · intro i
    have hs : 0 ≤ 1 - z i ^ 2 := by nlinarith [(hz i).1,(hz i).2]
    refine ⟨?_, (hz i).1.trans_le (le_abs_self _)⟩
    simp [Sphere, Complex.norm_real, sq_abs, Real.sq_sqrt hs]

end

end OMA.S_mo_347232

open OMA.S_mo_347232

theorem OMA.solution : type_of% @OMA.S_mo_347232.main := by
  obtain ⟨h, hh, hk⟩ := nonround
  refine ⟨h, hh, hk, hh.equations, ?_, ?_⟩
  · intro p hp hc
    exact ⟨hh.wiedersehen hc, fun _ hd => hd.blaschke hh hp hc⟩
  · intro n
    obtain ⟨f, hinj, hf⟩ := many n
    refine ⟨f, hinj, fun i => ?_⟩
    obtain ⟨hp,hc⟩ := hf i
    exact ⟨hp, hh.wiedersehen hc, fun _ hd => hd.blaschke hh hp hc⟩
