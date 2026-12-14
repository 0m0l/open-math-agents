import OMAStatements.S_mo_265173

open Set Filter
open scoped Topology
noncomputable section

namespace D7Tetration265173
open OMA.S_mo_265173

def step (x : ℝ) : ℝ := Real.exp (1-x)
def doubleStep (x : ℝ) : ℝ := step (step x)
def doubleDeriv (x : ℝ) : ℝ := step x*doubleStep x

lemma step_pos (x : ℝ) : 0 < step x := Real.exp_pos _
lemma double_pos (x : ℝ) : 0 < doubleStep x := Real.exp_pos _
@[simp] lemma step_one : step 1 = 1 := by simp [step]
@[simp] lemma double_one : doubleStep 1 = 1 := by simp [doubleStep]

lemma hstep (x : ℝ) : HasDerivAt step (-step x) x := by
  change HasDerivAt (fun y : ℝ => Real.exp (1-y)) (-Real.exp (1-x)) x
  simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
    (Real.hasDerivAt_exp (1-x)).comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))

lemma hdouble (x : ℝ) : HasDerivAt doubleStep (doubleDeriv x) x := by
  change HasDerivAt (fun y => step (step y)) (step x*step (step x)) x
  exact ((hstep (step x)).comp x (hstep x)).congr_deriv (by ring)

lemma hdoubleDeriv (x : ℝ) :
    HasDerivAt doubleDeriv (doubleDeriv x*(step x-1)) x := by
  change HasDerivAt (fun y => step y*doubleStep y) (step x*doubleStep x*(step x-1)) x
  refine ((hstep x).mul (hdouble x)).congr_deriv ?_
  dsimp [doubleDeriv]
  ring

lemma double_continuous : Continuous doubleStep :=
  continuous_iff_continuousAt.mpr (fun x => (hdouble x).continuousAt)

lemma step_strictAnti : StrictAnti step := by
  intro x y hxy
  exact Real.exp_lt_exp.mpr (by linarith)

lemma double_strictMono : StrictMono doubleStep := by
  intro x y hxy
  exact step_strictAnti (step_strictAnti hxy)

lemma step_gt_one {x : ℝ} (hx : x < 1) : 1 < step x :=
  Real.one_lt_exp_iff.mpr (sub_pos.mpr hx)

lemma double_maps : MapsTo doubleStep (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro x hx
  refine ⟨(double_pos x).le, ?_⟩
  have hs : 1 ≤ step x := Real.one_le_exp (sub_nonneg.mpr hx.2)
  exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr hs)

lemma doubleDeriv_lt_one {x : ℝ} (hx : x < 1) : doubleDeriv x < 1 := by
  have hr : 1 < step x := step_gt_one hx
  have he : step x < Real.exp (step x-1) := by
    simpa only [sub_add_cancel] using Real.add_one_lt_exp (show step x-1 ≠ 0 by linarith)
  have hm := mul_lt_mul_of_pos_right he (Real.exp_pos (1-step x))
  have heq : Real.exp (step x-1)*Real.exp (1-step x) = 1 := by
    rw [← Real.exp_add, show step x-1+(1-step x) = 0 by ring, Real.exp_zero]
  rw [heq] at hm
  exact hm

lemma double_gt {x : ℝ} (hx : x < 1) : x < doubleStep x := by
  have hanti : StrictAntiOn (fun y : ℝ => doubleStep y-y) (Iic (1 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic 1) (double_continuous.sub continuous_id).continuousOn
    intro y hy
    rw [interior_Iic] at hy
    rw [((hdouble y).sub (hasDerivAt_id y)).deriv]
    linarith [doubleDeriv_lt_one hy]
  have h := hanti (show x ∈ Iic (1 : ℝ) from hx.le) (show (1 : ℝ) ∈ Iic 1 by simp) hx
  simpa only [double_one, sub_self, sub_pos] using h

lemma double_ge {x : ℝ} (hx : x ≤ 1) : x ≤ doubleStep x := by
  rcases hx.eq_or_lt with h | h
  · subst x; simp
  · exact (double_gt h).le

lemma deriv_double : deriv doubleStep = doubleDeriv := funext (fun x => (hdouble x).deriv)

lemma double_convex : ConvexOn ℝ (Icc (0 : ℝ) 1) doubleStep := by
  apply convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
    (fun x _ => (hdouble x).differentiableAt.differentiableWithinAt)
  · rw [deriv_double]
    exact fun x _ => (hdoubleDeriv x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv doubleStep) x
    rw [deriv_double, (hdoubleDeriv x).deriv]
    apply mul_nonneg
    · exact mul_nonneg (step_pos x).le (double_pos x).le
    · exact sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hx.2))

lemma double_iter_maps (n : ℕ) :
    MapsTo (doubleStep^[n]) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro x hx
  induction n with
  | zero => exact hx
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using double_maps ih

lemma double_iter_convex (n : ℕ) : ConvexOn ℝ (Icc (0 : ℝ) 1) (doubleStep^[n]) := by
  induction n with
  | zero => simpa only [Function.iterate_zero] using convexOn_id (convex_Icc (0 : ℝ) 1)
  | succ n ih =>
    rw [show doubleStep^[n+1] = doubleStep ∘ doubleStep^[n] from
      funext (fun x => Function.iterate_succ_apply' doubleStep n x)]
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    exact (double_strictMono.monotone (ih.2 hx hy ha hb hab)).trans
      (double_convex.2 (double_iter_maps n hx) (double_iter_maps n hy) ha hb hab)

lemma double_orbit_tendsto : Tendsto (fun n : ℕ => (doubleStep^[n]) 0) atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun n => (doubleStep^[n]) 0
  have hb (n : ℕ) : u n ∈ Icc (0 : ℝ) 1 := double_iter_maps n ⟨le_rfl, zero_le_one⟩
  have hm : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    change (doubleStep^[n]) 0 ≤ (doubleStep^[n+1]) 0
    rw [Function.iterate_succ_apply']
    exact double_ge (hb n).2
  have hbd : BddAbove (range u) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩
  let l : ℝ := ⨆ n, u n
  have hl : Tendsto u atTop (𝓝 l) := tendsto_atTop_ciSup hm hbd
  have hlmem : l ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall hb)
  have hshift : StrictMono (fun n : ℕ => n+1) := by
    intro a b hab
    exact Nat.add_lt_add_right hab 1
  have hs : Tendsto (fun n : ℕ => u (n+1)) atTop (𝓝 l) := hl.comp hshift.tendsto_atTop
  have hc : Tendsto (fun n : ℕ => doubleStep (u n)) atTop (𝓝 (doubleStep l)) :=
    (double_continuous.tendsto l).comp hl
  have hueq : (fun n : ℕ => doubleStep (u n)) = (fun n => u (n+1)) := by
    funext n
    exact (Function.iterate_succ_apply' doubleStep n 0).symm
  rw [hueq] at hc
  have hfix : doubleStep l = l := tendsto_nhds_unique hc hs
  have hl1 : l = 1 := by
    apply le_antisymm hlmem.2
    by_contra hn
    have hlt := double_gt (lt_of_not_ge hn)
    rw [hfix] at hlt
    exact (lt_irrefl l) hlt
  simpa only [hl1] using hl

lemma double_deriv_tendsto :
    Tendsto (fun n : ℕ => deriv (doubleStep^[n]) 0) atTop (𝓝 0) := by
  have hd : Differentiable ℝ doubleStep := fun x => (hdouble x).differentiableAt
  have hnonneg (n : ℕ) : 0 ≤ deriv (doubleStep^[n]) 0 :=
    (double_strictMono.monotone.iterate n).deriv_nonneg
  have hupper (n : ℕ) : deriv (doubleStep^[n]) 0 ≤ 1-(doubleStep^[n]) 0 := by
    have h := (double_iter_convex n).le_slope_of_hasDerivAt
      (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      zero_lt_one ((hd.iterate n 0).hasDerivAt)
    simpa [slope, Function.iterate_fixed double_one] using h
  apply squeeze_zero hnonneg hupper
  simpa only [sub_self] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub double_orbit_tendsto)

def orbit (n : ℕ) : ℝ := (step^[n]) 0
def jacobian (n : ℕ) : ℝ := Real.exp (∑ k ∈ Finset.range (2*n), (1-orbit k))
def seriesPartial (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, (orbit (k+2)-1)

lemma hstep_iter (n : ℕ) (x : ℝ) :
    HasDerivAt (step^[n]) ((-1 : ℝ)^n * Real.exp
      (∑ k ∈ Finset.range n, (1-(step^[k]) x))) x := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero, Finset.range_zero, Finset.sum_empty,
      pow_zero, Real.exp_zero, one_mul] using hasDerivAt_id x
  | succ n ih =>
    rw [show step^[n+1] = step ∘ step^[n] from
      funext (fun y => Function.iterate_succ_apply' step n y)]
    refine ((hstep ((step^[n]) x)).comp x ih).congr_deriv ?_
    simp only [Finset.sum_range_succ, Real.exp_add, pow_succ, step]
    ring

lemma double_iter_eq (n : ℕ) : doubleStep^[n] = step^[2*n] := by
  have hg : doubleStep = step^[2] := by funext x; rfl
  rw [hg, Function.iterate_mul step 2 n]

lemma hdouble_iter (n : ℕ) : HasDerivAt (doubleStep^[n]) (jacobian n) 0 := by
  rw [double_iter_eq]
  simpa only [jacobian, orbit, pow_mul, neg_one_sq, one_pow, one_mul] using hstep_iter (2*n) 0

lemma derivative_formula (n : ℕ) : deriv (doubleStep^[n]) 0 = jacobian n := (hdouble_iter n).deriv

lemma jacobian_tendsto : Tendsto jacobian atTop (𝓝 0) := by
  simpa only [derivative_formula] using double_deriv_tendsto

lemma jacobian_succ (n : ℕ) :
    jacobian (n+1) = Real.exp (2-Real.exp 1-seriesPartial (2*n)) := by
  unfold jacobian
  rw [show 2*(n+1) = 2+2*n by omega, Finset.sum_range_add]
  have hfirst : (∑ k ∈ Finset.range 2, (1-orbit k)) = 2-Real.exp 1 := by
    norm_num [Finset.sum_range_succ, orbit, step]
  have htail : (∑ k ∈ Finset.range (2*n), (1-orbit (2+k))) = -seriesPartial (2*n) := by
    unfold seriesPartial
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm 2 k]
    ring
  rw [hfirst, htail]
  simp only [sub_eq_add_neg]

lemma no_limit : ¬ ∃ L : ℝ, Tendsto seriesPartial atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hmul : StrictMono (fun n : ℕ => 2*n) := by
    intro a b hab
    change 2*a < 2*b
    omega
  have hsub : Tendsto (fun n : ℕ => seriesPartial (2*n)) atTop (𝓝 L) :=
    hL.comp hmul.tendsto_atTop
  have he : Tendsto (fun n : ℕ => Real.exp (2-Real.exp 1-seriesPartial (2*n))) atTop
      (𝓝 (Real.exp (2-Real.exp 1-L))) :=
    (Real.continuous_exp.tendsto (2-Real.exp 1-L)).comp
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => 2-Real.exp 1) atTop
        (𝓝 (2-Real.exp 1))).sub hsub)
  have he' : Tendsto (fun n : ℕ => jacobian (n+1)) atTop (𝓝 (Real.exp (2-Real.exp 1-L))) := by
    simpa only [jacobian_succ] using he
  have hshift : StrictMono (fun n : ℕ => n+1) := by
    intro a b hab
    exact Nat.add_lt_add_right hab 1
  have hz : Tendsto (fun n : ℕ => jacobian (n+1)) atTop (𝓝 0) :=
    jacobian_tendsto.comp hshift.tendsto_atTop
  exact (Real.exp_ne_zero _) (tendsto_nhds_unique he' hz)

def criticalBase : ℝ := (1/Real.exp 1)^Real.exp 1
def offset : ℝ := 1/Real.exp 1

lemma offset_pos : 0 < offset := one_div_pos.mpr (Real.exp_pos 1)
lemma offset_lt_one : offset < 1 :=
  (div_lt_one (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr zero_lt_one)

lemma base_pos : 0 < criticalBase :=
  Real.rpow_pos_of_pos (one_div_pos.mpr (Real.exp_pos 1)) _

lemma log_base : Real.log criticalBase = -Real.exp 1 := by
  unfold criticalBase
  rw [Real.log_rpow (one_div_pos.mpr (Real.exp_pos 1)), one_div, Real.log_inv, Real.log_exp]
  ring

lemma scale_offset : Real.exp 1*offset = 1 := by
  unfold offset
  field_simp

lemma scaled_step (y : ℝ) : Real.exp 1*(criticalBase^y) = step (Real.exp 1*y) := by
  rw [Real.rpow_def_of_pos base_pos, log_base, ← Real.exp_add]
  unfold step
  congr 1
  ring

lemma scaled_iter (n : ℕ) (y : ℝ) :
    Real.exp 1*((fun y : ℝ => criticalBase^y)^[n]) y = (step^[n]) (Real.exp 1*y) := by
  have hc : Function.Semiconj (fun y : ℝ => Real.exp 1*y) (fun y => criticalBase^y) step := scaled_step
  exact hc.iterate_right n y

lemma critical_fixed : criticalBase^offset = offset := by
  have h := scaled_step offset
  rw [scale_offset, step_one] at h
  exact (mul_left_cancel₀ (Real.exp_ne_zero 1)) (h.trans scale_offset.symm)

lemma ultra_nat_add (a : ℝ) (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ultra a ((n : ℝ)+r) = ((fun y : ℝ => a^y)^[n+1]) r := by
  have hh : 0 ≤ (n : ℝ)+r := add_nonneg (Nat.cast_nonneg n) hr0
  have hf : ⌊(n : ℝ)+r⌋₊ = n := (Nat.floor_eq_iff hh).mpr ⟨by linarith, by linarith⟩
  rw [ultra, if_neg (by linarith : ¬ (n : ℝ)+r < -1), if_neg (not_lt.mpr hh), hf]
  rw [show (n : ℝ)+r-(n : ℝ) = r by ring]

lemma scaled_ultra (k : ℕ) :
    Real.exp 1*ultra criticalBase ((k : ℝ)+1) = orbit (k+2) := by
  calc
    _ = Real.exp 1*((fun y : ℝ => criticalBase^y)^[k+2]) 0 := by
      congr 1
      simpa only [Nat.cast_add, Nat.cast_one, add_zero, Nat.add_assoc] using
        ultra_nat_add criticalBase (k+1) 0 le_rfl zero_lt_one
    _ = orbit (k+2) := by simpa only [mul_zero, orbit] using scaled_iter (k+2) 0

lemma offset_ultra (k : ℕ) : ultra criticalBase ((k : ℝ)+1+offset) = offset := by
  calc
    _ = ((fun y : ℝ => criticalBase^y)^[k+2]) offset := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_assoc] using
        ultra_nat_add criticalBase (k+1) offset offset_pos.le offset_lt_one
    _ = offset := Function.iterate_fixed critical_fixed (k+2)

lemma scaled_term (k : ℕ) :
    Real.exp 1*(ultra criticalBase ((k : ℝ)+1)-ultra criticalBase ((k : ℝ)+1+offset)) =
      orbit (k+2)-1 := by
  rw [mul_sub, scaled_ultra, offset_ultra, scale_offset]

lemma scaled_sum (N : ℕ) :
    Real.exp 1*(∑ k ∈ Finset.range N,
      (ultra criticalBase ((k : ℝ)+1)-ultra criticalBase ((k : ℝ)+1+offset))) = seriesPartial N := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => scaled_term k)

lemma whole : ¬ (let a : ℝ := (1/Real.exp 1)^Real.exp 1
    ∀ x : ℝ, -2 < x → ∃ L : ℝ, Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        (ultra a ((k : ℝ)+1)-ultra a ((k : ℝ)+1+x))) atTop (𝓝 L)) := by
  intro h
  change (∀ x : ℝ, -2 < x → ∃ L : ℝ, Tendsto
    (fun N : ℕ => ∑ k ∈ Finset.range N,
      (ultra criticalBase ((k : ℝ)+1)-ultra criticalBase ((k : ℝ)+1+x))) atTop (𝓝 L)) at h
  obtain ⟨L, hL⟩ := h offset (by linarith [offset_pos])
  apply no_limit
  refine ⟨Real.exp 1*L, ?_⟩
  have hc := (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.exp 1) atTop
    (𝓝 (Real.exp 1))).mul hL
  simpa only [scaled_sum] using hc

end D7Tetration265173

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265173.main) := D7Tetration265173.whole
