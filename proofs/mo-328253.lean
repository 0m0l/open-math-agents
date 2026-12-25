import OMAStatements.S_mo_328253

open OMA.S_mo_328253
open Filter Set
open scoped Topology

private theorem baseD (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c + t ^ 2) (2 * x) x := by
  exact (((hasDerivAt_id x).pow 2).const_add c).congr_deriv (by simp [id])

private theorem radial1 (f p q : ℝ → ℝ) (c x : ℝ) (hx : 0 < c + x ^ 2)
    (hp : ∀ r > 0, HasDerivAt f (p r) r)
    (hq : ∀ r > 0, HasDerivAt p (q r) r) :
    deriv (fun s => deriv (fun t => f (c + t ^ 2)) s) x =
      2 * p (c + x ^ 2) + 4 * x ^ 2 * q (c + x ^ 2) := by
  have hprod : HasDerivAt (fun s => p (c + s ^ 2) * (2 * s))
      (q (c + x ^ 2) * (2 * x) * (2 * x) + p (c + x ^ 2) * (2 * 1)) x := ((hq _ hx).comp x (baseD c x)).mul ((hasDerivAt_id x).const_mul 2)
  have he : (fun s => deriv (fun t => f (c + t ^ 2)) s) =ᶠ[𝓝 x]
      (fun s => p (c + s ^ 2) * (2 * s)) := by
    filter_upwards [ContinuousAt.eventually_lt continuousAt_const (baseD c x).continuousAt hx] with s hs
    exact ((hp _ hs).comp s (baseD c s)).deriv
  rw [he.deriv_eq, hprod.deriv]
  ring

private theorem radial (f p q : ℝ → ℝ) (c x y : ℝ) (h : 0 < c + x ^ 2 + y ^ 2)
    (hp : ∀ r > 0, HasDerivAt f (p r) r)
    (hq : ∀ r > 0, HasDerivAt p (q r) r) :
    lap2 (fun a b => f (c + a ^ 2 + b ^ 2)) x y =
      4 * p (c + x ^ 2 + y ^ 2) + 4 * (x ^ 2 + y ^ 2) * q (c + x ^ 2 + y ^ 2) := by
  have e (s : ℝ) : c + s ^ 2 + y ^ 2 = (c + y ^ 2) + s ^ 2 := by ring
  unfold lap2
  simp only [e]
  rw [radial1 f p q _ _ (by rwa [← e]) hp hq,
      radial1 f p q _ _ h hp hq, ← e]
  ring

private theorem logLap (c x y : ℝ) (h : 0 < c + x ^ 2 + y ^ 2) :
    lap2 (fun a b => Real.log (c + a ^ 2 + b ^ 2)) x y =
      4 * c / (c + x ^ 2 + y ^ 2) ^ 2 := by
  have hp r (hr : 0 < r) := Real.hasDerivAt_log hr.ne'
  have hq (r : ℝ) (hr : 0 < r) : HasDerivAt (fun s : ℝ => s⁻¹) (-1 / r ^ 2) r := by
    exact ((hasDerivAt_id r).inv hr.ne').congr_deriv (by simp [id])
  rw [radial Real.log (fun s => s⁻¹) _ c x y h hp hq]
  field_simp
  <;> ring

private theorem coneMetric (a x y : ℝ) (ha : 0 < a) (h : 0 < x ^ 2 + y ^ 2) :
    lap2 (conePot a) x y / 4 = (x ^ 2 + y ^ 2) ^ (a - 1) / 4 := by
  let k := 4 * a ^ 2
  have hp (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun s : ℝ => s ^ a / k) (a * r ^ (a - 1) / k) r := by
    convert (Real.hasDerivAt_rpow_const (p := a) (Or.inl hr.ne')).div_const k using 1 <;> ring
  have hq (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun s : ℝ => a * s ^ (a - 1) / k)
        (a * ((a - 1) * r ^ (a - 1 - 1)) / k) r := by
    convert ((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hr.ne')).const_mul a).div_const k using 1 <;> ring
  have hl := radial _ _ _ 0 x y (by simpa using h) hp hq
  simp only [zero_add] at hl
  change lap2 (fun u v => (u ^ 2 + v ^ 2) ^ a / k) x y / 4 = _
  rw [hl]
  generalize x ^ 2 + y ^ 2 = r at h ⊢
  have es : r * r ^ (a - 1 - 1) = r ^ (a - 1) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (a - 1 - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add h]; congr 1; ring
  rw [show 4 * r * (a * ((a - 1) * r ^ (a - 1 - 1)) / k) =
      4 * a * (a - 1) * (r * r ^ (a - 1 - 1)) / k by ring, es]
  dsimp [k]
  field_simp
  <;> ring

private theorem lapCongr (f g : ℝ → ℝ → ℝ) (x y : ℝ)
    (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), f z.1 z.2 = g z.1 z.2) :
    lap2 f x y = lap2 g x y := by
  have hx : (fun a => f a y) =ᶠ[𝓝 x] (fun a => g a y) :=
    ((continuous_id.prodMk continuous_const).continuousAt : ContinuousAt (fun a : ℝ => (a,y)) x).eventually h
  have hy : (fun b => f x b) =ᶠ[𝓝 y] (fun b => g x b) :=
    ((continuous_const.prodMk continuous_id).continuousAt : ContinuousAt (fun b : ℝ => (x,b)) y).eventually h
  unfold lap2
  rw [hx.deriv.deriv_eq, hy.deriv.deriv_eq]

private theorem lapLinear (f : ℝ → ℝ → ℝ) (x y k b : ℝ)
    (hx : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun s => f s y) u)
    (hy : ∀ᶠ v in 𝓝 y, DifferentiableAt ℝ (fun s => f x s) v)
    (hxx : DifferentiableAt ℝ (fun u => deriv (fun s => f s y) u) x)
    (hyy : DifferentiableAt ℝ (fun v => deriv (fun s => f x s) v) y) :
    lap2 (fun u v => k * f u v + b) x y = k * lap2 f x y := by
  have ex : (fun u => deriv (fun s => k * f s y + b) u) =ᶠ[𝓝 x]
      (fun u => k * deriv (fun s => f s y) u) := by
    filter_upwards [hx] with u hu
    exact (hu.hasDerivAt.const_mul k |>.add_const b).deriv
  have ey : (fun v => deriv (fun s => k * f x s + b) v) =ᶠ[𝓝 y]
      (fun v => k * deriv (fun s => f x s) v) := by
    filter_upwards [hy] with v hv
    exact (hv.hasDerivAt.const_mul k |>.add_const b).deriv
  unfold lap2
  rw [ex.deriv_eq, ey.deriv_eq, (hxx.hasDerivAt.const_mul k).deriv,
      (hyy.hasDerivAt.const_mul k).deriv, mul_add]

private theorem logLinear (c x y k b : ℝ) (h : 0 < c + x ^ 2 + y ^ 2) :
    lap2 (fun u v => k * Real.log (c + u ^ 2 + v ^ 2) + b) x y =
      k * (4 * c / (c + x ^ 2 + y ^ 2) ^ 2) := by
  have aux (d z : ℝ) (hz : 0 < d + z ^ 2) :
      (∀ᶠ u in 𝓝 z, DifferentiableAt ℝ (fun s => Real.log (d+s^2)) u) ∧
      DifferentiableAt ℝ (fun u => deriv (fun s => Real.log (d+s^2)) u) z := by
    have hn := ContinuousAt.eventually_lt continuousAt_const (baseD d z).continuousAt hz
    have hd (u : ℝ) (hu : 0 < d + u ^ 2) :=
      (Real.hasDerivAt_log hu.ne').comp u (baseD d u)
    refine ⟨hn.mono fun u hu => (hd u hu).differentiableAt, ?_⟩
    have he : (fun u => deriv (fun s => Real.log (d+s^2)) u) =ᶠ[𝓝 z]
        (fun u => (d+u^2)⁻¹ * (2*u)) := hn.mono fun u hu => (hd u hu).deriv
    exact ((((baseD d z).inv hz.ne').mul ((hasDerivAt_id z).const_mul 2)).congr_of_eventuallyEq he).differentiableAt
  have e (s : ℝ) : c + s ^ 2 + y ^ 2 = (c + y ^ 2) + s ^ 2 := by ring
  have hx := aux (c + y ^ 2) x (by rwa [← e])
  have hy := aux (c + x ^ 2) y h
  rw [lapLinear _ x y k b (by simpa only [e] using hx.1) hy.1
      (by simpa only [e] using hx.2) hy.2, logLap c x y h]

theorem OMA.solution : type_of% @OMA.S_mo_328253.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have hp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) h.symm
    simpa using logLap 0 x y (by simpa using hp)
  · intro a x y ha h
    dsimp
    refine ⟨coneMetric a x y ha h, ?_⟩
    have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), 0 < z.1 ^ 2 + z.2 ^ 2 :=
      ContinuousAt.eventually_lt continuousAt_const
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt h
    rw [lapCongr _ (fun u v => (a - 1) * Real.log (0 + u ^ 2 + v ^ 2) + (-Real.log 4)) x y ?_]
    · simpa using logLinear 0 x y (a-1) (-Real.log 4) (by simpa using h)
    · filter_upwards [hn] with z hz
      rw [coneMetric a _ _ ha hz, Real.log_div (Real.rpow_pos_of_pos hz _).ne' (by norm_num),
        Real.log_rpow hz]
      simp [sub_eq_add_neg]
  · intro x y
    dsimp
    have hg (u v : ℝ) : lap2 fsPot u v / 4 = 1 / (1 + u ^ 2 + v ^ 2) ^ 2 := by
      unfold fsPot
      rw [logLap 1 u v (by positivity)]
      ring
    refine ⟨hg x y, ?_, by rw [hg]; positivity⟩
    rw [lapCongr _ (fun u v => (-2) * Real.log (1 + u ^ 2 + v ^ 2) + 0) x y ?_,
      logLinear 1 x y (-2) 0 (by positivity), hg]
    · ring
    · filter_upwards with z
      rw [hg, one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
  · intro m O S dS t hm hS
    let w (s : ℝ) (i : Fin m) := Real.exp (-S s i)
    have hw (i : Fin m) : HasDerivAt (fun s => w s i) (w t i * -dS i) t :=
      (hS i).neg.exp
    have hN := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hw i).const_mul (O i))
    have hD := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hw i)
    have hpos : 0 < ∑ i, w t i := by
      haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
      exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
    refine (hN.div hD hpos.ne').congr_deriv ?_
    unfold boltzExp
    change _ = -((∑ i, O i * dS i * w t i) / (∑ i, w t i) -
      (∑ i, O i * w t i) / (∑ i, w t i) * ((∑ i, dS i * w t i) / (∑ i, w t i)))
    have eN : (∑ i, O i * (w t i * -dS i)) = -(∑ i, O i * dS i * w t i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have eD : (∑ i, w t i * -dS i) = -(∑ i, dS i * w t i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eN, eD]
    field_simp
    <;> ring
