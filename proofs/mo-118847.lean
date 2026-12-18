import OMAStatements.S_mo_118847

open OMA.S_mo_118847
open Set MeasureTheory

namespace OMA.P_mo_118847

lemma characteristic {T : ℝ} {w₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hw : IsClassicalSolution T w₀ w)
    {t x : ℝ} (ht : t ∈ Ico 0 T) (hx : x ∈ Ioo 0 1) :
    w x t = w₀ (x * ((T-t)/T)) := by
  rcases hw with ⟨hc, hi, hd⟩
  rcases ht with ⟨ht0, htT⟩
  rcases hx with ⟨hx0, hx1⟩
  by_cases ht' : t = 0
  · subst t
    simpa [hT.ne'] using hi x ⟨hx0.le, hx1.le⟩
  let z (s : ℝ) := x * (T-t) / (T-s)
  have hz (s : ℝ) (hs : s ∈ Icc 0 t) : z s ∈ Ioo 0 1 := by
    have hp : 0 < T-s := by linarith [hs.2]
    constructor
    · exact div_pos (mul_pos hx0 (sub_pos.mpr htT)) hp
    · apply (div_lt_one hp).2
      nlinarith [mul_pos (sub_pos.mpr hx1) (sub_pos.mpr htT), hs.2]
  have hzc : ContinuousOn z (Icc 0 t) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun s hs => by
      dsimp; linarith [hs.2])
  have hgc : ContinuousOn (fun s => w (z s) s) (Icc 0 t) :=
    hc.comp (hzc.prodMk continuousOn_id) (fun s hs =>
      ⟨⟨(hz s hs).1.le, (hz s hs).2.le⟩, ⟨hs.1, hs.2.trans htT.le⟩⟩)
  have hgd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun r => w (z r) r) 0 s := by
    have hsT : s < T := hs.2.trans htT
    have hz' := hz s ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hdf, heq⟩ := hd (z s) hz' s ⟨hs.1, hsT⟩
    have hdz : HasDerivAt z (z s / (T-s)) s := by
      convert (hasDerivAt_const s (x*(T-t))).div
        ((hasDerivAt_const s T).sub (hasDerivAt_id s)) (sub_ne_zero.mpr hsT.ne') using 1
      all_goals try dsimp [z, id]
      all_goals try rfl
      all_goals field_simp <;> ring
    let D := fderiv ℝ (fun p : ℝ × ℝ => w p.1 p.2) (z s, s)
    have hpx : deriv (fun y => w y s) (z s) = D (1,0) := by
      exact (hdf.hasFDerivAt.comp_hasDerivAt (z s)
        ((hasDerivAt_id (z s)).prodMk (hasDerivAt_const (z s) s))).deriv
    have hpt : deriv (fun r => w (z s) r) s = D (0,1) := by
      exact (hdf.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s (z s)).prodMk (hasDerivAt_id s))).deriv
    have hcurve : HasDerivAt (fun r => (z r, r)) (z s / (T-s), (1 : ℝ)) s :=
      hdz.prodMk (hasDerivAt_id s)
    have hh := hdf.hasFDerivAt.comp_hasDerivAt_of_eq s hcurve rfl
    change HasDerivAt (fun r => w (z r) r) (D (z s / (T-s),1)) s at hh
    have hde : D (z s / (T-s),1) = 0 := by
      have hv : (z s / (T-s), (1 : ℝ)) = (z s / (T-s)) • ((1 : ℝ), (0 : ℝ)) + (0,1) := by
        ext <;> simp
      rw [hv, map_add, map_smul, ← hpx, ← hpt]
      rw [smul_eq_mul]
      linarith
    rwa [hde] at hh
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun r => w (z r) r)
    (fun _ => 0) (lt_of_le_of_ne ht0 (Ne.symm ht')) hgc hgd
  have he' : w (z t) t = w (z 0) 0 := by
    have hn := sub_ne_zero.mpr ht'
    simp only [sub_zero] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right ht')
  have hzt : z t = x := by dsimp [z]; field_simp
  rw [hzt, hi _ ⟨(hz 0 ⟨le_rfl, ht0⟩).1.le, (hz 0 ⟨le_rfl, ht0⟩).2.le⟩] at he'
  simpa [z, div_eq_mul_inv, mul_assoc] using he'

lemma bound {T : ℝ} (hT : 0 < T) {w₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsClassicalSolution T w₀ w) {t : ℝ} (ht : t ∈ Ico 0 T) :
    L2sq (fun x => w x t) ≤ T / (T-t) * L2sq w₀ := by
  let a := (T-t)/T
  have ha : 0 < a := div_pos (sub_pos.mpr ht.2) hT
  have ha1 : a ≤ 1 := (div_le_one hT).2 (by linarith [ht.1])
  have hi : ContinuousOn w₀ (Icc 0 1) := by
    have h := hw.1.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => show (x,0) ∈ Icc (0:ℝ) 1 ×ˢ Icc 0 T from ⟨hx, le_rfl, hT.le⟩)
    exact h.congr (fun x hx => (hw.2.1 x hx).symm)
  unfold L2sq
  calc
    _ = ∫ x in (0:ℝ)..1, w₀ (x*a)^2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      change w x t ^ 2 = w₀ (x*a)^2
      rw [characteristic hT hw ht hx]
    _ = a⁻¹ * ∫ x in (0:ℝ)..a, w₀ x^2 := by
      simpa using intervalIntegral.integral_comp_mul_right (a:=0) (b:=1)
        (fun x => w₀ x^2) ha.ne'
    _ ≤ a⁻¹ * ∫ x in (0:ℝ)..1, w₀ x^2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
      exact intervalIntegral.integral_mono_interval le_rfl ha.le ha1
        (Filter.Eventually.of_forall (fun x => sq_nonneg (w₀ x)))
        ((hi.pow 2).intervalIntegrable_of_Icc zero_le_one)
    _ = _ := by simp [a, inv_div]

lemma example_sol (T : ℝ) (hT : 0 < T) (n : ℕ) :
    IsClassicalSolution T (fun x => (1-x)^n) (fun x t => (1-x*((T-t)/T))^n) := by
  have h : Differentiable ℝ (fun p : ℝ × ℝ => (1-p.1*((T-p.2)/T))^n) := by
    fun_prop
  refine ⟨h.continuous.continuousOn, ?_, ?_⟩
  · intro x hx
    simp [hT.ne']
  · intro x hx t ht
    refine ⟨h (x,t), ?_⟩
    have d1 : HasDerivAt (fun s => 1-x*((T-s)/T)) (x/T) t := by
      have hh := (hasDerivAt_const t (1:ℝ)).sub
        (HasDerivAt.const_mul x (((hasDerivAt_const t T).sub (hasDerivAt_id t)).div_const T))
      change HasDerivAt (fun s => 1-x*((T-s)/T)) (0-x*((0-1)/T)) t at hh
      convert hh using 1 <;> ring
    have d2 : HasDerivAt (fun y => 1-y*((T-t)/T)) (-((T-t)/T)) x := by
      have hh := (hasDerivAt_const x (1:ℝ)).sub
        ((hasDerivAt_id x).mul_const ((T-t)/T))
      change HasDerivAt (fun y => 1-y*((T-t)/T)) (0-1*((T-t)/T)) x at hh
      simpa using hh
    have hd1 := d1.fun_pow n
    have hd2 := d2.fun_pow n
    rw [hd1.deriv, hd2.deriv]
    field_simp [hT.ne', sub_ne_zero.mpr ht.2.ne']
    <;> ring

lemma power_integral (n : ℕ) (a : ℝ) :
    (∫ x in (0:ℝ)..a, ((1-x)^n)^2) = (1-(1-a)^(n*2+1))/(↑(n*2)+1) := by
  simp_rw [← pow_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(n*2)) 1, integral_pow]
  simp

lemma sharp {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Ico 0 T)
    (c : ℝ) (hc : c < T/(T-t)) :
    ∃ (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ), IsClassicalSolution T w₀ w ∧
      c * L2sq w₀ < L2sq (fun x => w x t) := by
  let a := (T-t)/T
  have ha : 0 < a := div_pos (sub_pos.mpr ht.2) hT
  have ha1 : a ≤ 1 := (div_le_one hT).2 (by linarith [ht.1])
  have hc' : c*a < 1 := by
    have he : a⁻¹ = T/(T-t) := by simp [a]
    rw [← he, inv_eq_one_div, lt_div_iff₀ ha] at hc
    exact hc
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hc') (show 1-a < 1 by linarith)
  have hn' : (1-a)^(n*2+1) < 1-c*a :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)) hn
  refine ⟨_, _, example_sol T hT n, ?_⟩
  unfold L2sq
  rw [intervalIntegral.integral_comp_mul_right (fun x : ℝ => ((1-x)^n)^2) ha.ne']
  simp only [zero_mul, one_mul, smul_eq_mul]
  rw [power_integral, power_integral]
  simp only [sub_self, zero_pow (show n*2+1 ≠ 0 by omega), sub_zero]
  have hp : 0 < (↑(n*2):ℝ)+1 := by positivity
  rw [inv_mul_eq_div, div_div, mul_one_div, lt_div_iff₀ (mul_pos hp ha)]
  have he : c / (↑(n*2)+1) * ((↑(n*2)+1)*a) = c*a := by
    field_simp [hp.ne']
  rw [he]
  linarith

end OMA.P_mo_118847

open OMA.P_mo_118847

theorem OMA.solution : type_of% @OMA.S_mo_118847.main := by
  intro T hT
  refine ⟨fun w₀ w hw t ht => bound hT hw ht, fun t ht c hc => sharp hT ht c hc, ?_⟩
  rintro ⟨C, hC⟩
  let a := 1 / (max C 1 + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := (div_le_one (by positivity : 0 < max C 1 + 1)).2 (by linarith [le_max_right C 1])
  let t := T - T*a
  have ht : t ∈ Ico 0 T := by
    constructor <;> dsimp [t] <;> nlinarith [mul_pos hT ha, mul_nonneg hT.le (sub_nonneg.mpr ha1)]
  have hc : C < T/(T-t) := by
    have he : T/(T-t) = max C 1 + 1 := by
      dsimp [t,a]
      field_simp [hT.ne', show max C 1 + 1 ≠ 0 by positivity]
      <;> ring
    rw [he]
    linarith [le_max_left C (1:ℝ)]
  obtain ⟨w₀,w,hw,hh⟩ := sharp hT ht C hc
  exact (not_lt_of_ge (hC w₀ w hw t ⟨ht.1,ht.2.le⟩)) hh
