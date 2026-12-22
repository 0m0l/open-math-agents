import OMAStatements.S_mo_481432

open Real Set MeasureTheory
open scoped ContDiff
namespace OMA_Helpers

open OMA.S_mo_481432

noncomputable section

-- The two complex coordinates have radii proportional to cos u and sin u.
-- Their phase difference is t. Subtracting the primitive of w from both
-- phases makes motion in t orthogonal to the common phase direction.
def u (c t : ℝ) := π / 4 + c * sin (5*t)
def du (c t : ℝ) := 5*c*cos (5*t)
def w (c t : ℝ) := sin (u c t) ^ 2
def speed (c t : ℝ) := √(du c t ^ 2 + (sin (u c t) * cos (u c t)) ^ 2)
def prim (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x

lemma pos {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/2)) (t : ℝ) :
    0 < sin (u c t) ∧ 0 < cos (u c t) := by
  have h := abs_le.mp (abs_sin_le_one (5*t))
  have p := Real.pi_gt_three
  have q := mul_le_mul_of_nonneg_left h.1 hc.1
  have r := mul_le_mul_of_nonneg_left h.2 hc.1
  unfold u
  constructor
  · apply sin_pos_of_pos_of_lt_pi <;> linarith [hc.2]
  · apply cos_pos_of_mem_Ioo
    constructor <;> linarith [hc.2]

lemma rad {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/2)) (t : ℝ) :
    0 < du c t ^ 2 + (sin (u c t) * cos (u c t)) ^ 2 := by
  obtain ⟨h,k⟩ := pos hc t
  positivity

lemma ds {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/2)) : ContDiff ℝ ∞ (speed c) := by
  unfold speed
  apply ContDiff.sqrt
  · unfold du u
    fun_prop
  · exact fun t => (rad hc t).ne'

lemma dp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
    (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt

lemma cp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (prim f) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (dp hf t).differentiableAt, by rwa [show deriv (prim f) = f from funext fun t => (dp hf t).deriv]⟩

-- Tune the length of one horizontal period by varying the amplitude.
lemma chooseC : ∃ c ∈ Icc (0:ℝ) (1/2), prim (speed c) (2*π) = π * √3 := by
  have ct : Continuous (fun c => prim (speed c) (2*π)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := speed)
    unfold Function.uncurry speed du u
    fun_prop
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) ct.continuousOn
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · have e : speed 0 = fun _ => 1/2 := by
      ext t
      simp only [speed, du, u, mul_zero, zero_mul, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_add, sin_pi_div_four, cos_pi_div_four, Real.sqrt_sq_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [e, prim, intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ √3 by nlinarith [sqrt_nonneg (3:ℝ)]) pi_pos.le]
  · have b : ∀ t : ℝ, 2 * cos (5*t)^2 ≤ speed (1/2) t := by
      intro t
      have l := Real.abs_cos_le_one (5*t)
      unfold speed
      apply Real.le_sqrt_of_sq_le
      unfold du
      have j : cos (5*t)^2 ≤ 1 := by nlinarith [sq_abs (cos (5*t)), abs_nonneg (cos (5*t))]
      nlinarith [sq_nonneg (sin (u (1/2) t) * cos (u (1/2) t)),
        mul_le_mul_of_nonneg_left j (sq_nonneg (cos (5*t)))]
    refine le_trans ?_ (intervalIntegral.integral_mono_on (by positivity : 0 ≤ 2*π)
      (Continuous.intervalIntegrable (by fun_prop : Continuous (fun t : ℝ => 2 * cos (5*t)^2)) _ _)
      ((ds (c := 1/2) (by constructor <;> norm_num)).continuous.intervalIntegrable _ _) (fun t _ => b t))
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) (by norm_num : (5:ℝ) ≠ 0),
      smul_eq_mul, integral_cos_sq, mul_zero, sin_zero, show 5*(2*π) = (10:ℕ)*π by push_cast; ring,
      sin_nat_mul_pi]
    nlinarith [mul_le_mul_of_nonneg_left (show √3 ≤ 2 by nlinarith) pi_pos.le]

lemma cw (c : ℝ) : ContDiff ℝ ∞ (w c) := by unfold w u; fun_prop

lemma pu (c : ℝ) : Function.Periodic (u c) (2*π) := by
  intro t
  unfold u
  rw [show 5*(t+2*π) = 5*t + (5:ℤ)*(2*π) by push_cast; ring, sin_add_int_mul_two_pi]

lemma ps (c : ℝ) : Function.Periodic (speed c) (2*π) := by
  intro t
  unfold speed du
  rw [pu c t, show 5*(t+2*π) = 5*t + (5:ℤ)*(2*π) by push_cast; ring, cos_add_int_mul_two_pi]

-- Opposite half-periods have complementary values of w.
lemma hw (c : ℝ) : prim (w c) (2*π) = π := by
  have i := (cw c).continuous.intervalIntegrable (μ := volume)
  unfold prim
  rw [two_mul, ← intervalIntegral.integral_add_adjacent_intervals (i 0 π) (i π _)]
  have e : (∫ t in π..π+π, w c t) = ∫ t in (0:ℝ)..π, w c (t+π) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
  rw [e, ← intervalIntegral.integral_add (i _ _) ((show Continuous (fun t => w c (t+π)) from
    (cw c).continuous.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
  have l : (fun t => w c t + w c (t+π)) = fun _ => (1:ℝ) := by
    ext t
    have j : u c (t+π) = π/2 - u c t := by
      unfold u
      rw [show 5*(t+π) = (5*t+π)+(2:ℤ)*(2*π) by push_cast; ring,
        sin_add_int_mul_two_pi, sin_add_pi]
      ring
    unfold w
    rw [j, sin_pi_div_two_sub, sin_sq_add_cos_sq]
  rw [l, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma shift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : Function.Periodic f (2*π))
    (t : ℝ) (n : ℤ) :
    prim f (t + n*(2*π)) = prim f t + n * prim f (2*π) := by
  have i := hf.continuous.intervalIntegrable (μ := volume)
  have e (x : ℝ) : prim f (x+2*π) = prim f x + prim f (2*π) := by
    unfold prim
    rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 x) (i x _),
      p.intervalIntegral_add_eq x 0, zero_add]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at *
    rw [show t + (↑n+1)*(2*π) = t + ↑n*(2*π) + 2*π by ring, e, ih]
    ring
  | pred n ih =>
    push_cast at *
    have h := e (t + (-↑n-1)*(2*π))
    rw [show t + (-↑n-1)*(2*π) + 2*π = t + -↑n*(2*π) by ring, ih] at h
    linarith

-- Invert the horizontal arc length on the whole real line.
lemma inverse {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/2)) (hl : prim (speed c) (2*π) = π * √3) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ y, prim (speed c) (g y) = y) ∧
      (∀ y, HasDerivAt g (speed c (g y))⁻¹ y) ∧ Function.Injective (prim (speed c)) := by
  have hp (t : ℝ) : 0 < speed c t := Real.sqrt_pos.2 (rad hc t)
  have d := dp (ds hc)
  have m : StrictMono (prim (speed c)) := strictMono_of_deriv_pos fun t => by
    rw [(d t).deriv]; exact hp t
  have sur : Function.Surjective (prim (speed c)) := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt (|y| / (π * √3))
    have hn' := (div_lt_iff₀ (by positivity : 0 < π * √3)).mp hn
    have e (k : ℤ) : prim (speed c) (k*(2*π)) = k*(π * √3) := by
      simpa [hl, show prim (speed c) 0 = 0 by simp [prim]] using shift (ds hc) (ps c) 0 k
    have k := e (-n)
    have j := e n
    push_cast at k j
    obtain ⟨x, _, h⟩ := intermediate_value_Icc (show -(n:ℝ)*(2*π) ≤ n*(2*π) by
      rw [neg_mul]; exact neg_le_self (by positivity)) (cp (ds hc)).continuous.continuousOn
      (show y ∈ Icc _ _ from ⟨by rw [k]; linarith [neg_le_abs y], by rw [j]; linarith [le_abs_self y]⟩)
    exact ⟨x,h⟩
  let e := (StrictMono.orderIsoOfSurjective _ m sur).toHomeomorph
  refine ⟨e.symm, contDiff_iff_contDiffAt.mpr fun y => ?_, e.apply_symm_apply, fun y => ?_, m.injective⟩
  · exact e.toOpenPartialHomeomorph.contDiffAt_symm_deriv (hp (e.symm y)).ne'
      (mem_univ _) (d _) (cp (ds hc)).contDiffAt
  · exact e.toOpenPartialHomeomorph.hasDerivAt_symm (mem_univ _) (hp (e.symm y)).ne' (d _)

abbrev Four := EuclideanSpace ℝ (Fin 4)

lemma polar {r s x y : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r*cos x = s*cos y) (k : r*sin x = s*sin y) :
    ∃ n : ℤ, x = y + n*(2*π) := by
  have e : r^2 = s^2 := by
    calc
      _ = (r*cos x)^2 + (r*sin x)^2 := by linear_combination -r^2 * cos_sq_add_sin_sq x
      _ = s^2 := by rw [h,k]; linear_combination s^2 * cos_sq_add_sin_sq y
  have z : r = s := by nlinarith
  subst s
  have l : cos (x-y) = 1 := by
    rw [cos_sub, mul_left_cancel₀ hr.ne' h, mul_left_cancel₀ hr.ne' k]
    nlinarith [cos_sq_add_sin_sq y]
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp l
  exact ⟨n,by linarith⟩

lemma polarD {r b : Plane → ℝ} {x : Plane} {R B : Plane →L[ℝ] ℝ}
    (hr : HasFDerivAt r R x) (hb : HasFDerivAt b B x) (v : Plane) :
    (fderiv ℝ (fun z => r z * cos (b z)) x v)^2 +
    (fderiv ℝ (fun z => r z * sin (b z)) x v)^2 =
    (R v)^2 + (r x)^2 * (B v)^2 := by
  erw [(hr.mul hb.cos).fderiv, (hr.mul hb.sin).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination ((R v)^2 + (r x)^2 * (B v)^2) * cos_sq_add_sin_sq (b x)

lemma projD {f : Plane → Four} (hf : ContDiff ℝ ∞ f) (x v : Plane) (i : Fin 4) :
    fderiv ℝ f x v i = fderiv ℝ (fun z => f z i) x v := by
  have d := (EuclideanSpace.proj i : Four →L[ℝ] ℝ).hasFDerivAt.comp x
    ((hf.differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) d.fderiv.symm

-- T is the derivative of the angular parameter in direction (X,Y).
lemma metric (k C S D V X Y T : ℝ) (hk : k ≠ 0) (e : C^2 + S^2 = 1)
    (h : V^2 = D^2 + (S*C)^2) (z : V*T = k*Y) :
    ((k⁻¹*(-S*(D*T)))^2 + (k⁻¹*C)^2 * (k*X-S^2*T)^2) +
    ((k⁻¹*(C*(D*T)))^2 + (k⁻¹*S)^2 * (k*X-S^2*T+T)^2) = X^2 + Y^2 := by
  field_simp
  linear_combination ((D*T)^2 + (k*X-S^2*T)^2 - S^2*T^2) * e - T^2 * h +
    (V*T+k*Y)*z

lemma ud (c t : ℝ) : HasDerivAt (u c) (du c t) t := by
  convert ((((hasDerivAt_id' t).const_mul 5).sin.const_mul c).const_add (π/4)) using 1
  all_goals first | rfl | (unfold du; ring)

end
end OMA_Helpers

open OMA_Helpers OMA.S_mo_481432

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_481432.main := by
  intro a ha
  obtain ⟨c,hc,hl⟩ := chooseC
  obtain ⟨g,cg,ig,dg,inj⟩ := inverse hc hl
  let k := 2*π/a
  have hk : 0 < k := by unfold k; positivity
  have ka : k*a = 2*π := div_mul_cancel₀ _ ha.ne'
  let t (x : Plane) := g (k*x 1)
  let A (x : Plane) := k*x 0 - prim (w c) (t x)
  let B (x : Plane) := A x + t x
  let R (x : Plane) := k⁻¹ * cos (u c (t x))
  let S (x : Plane) := k⁻¹ * sin (u c (t x))
  let f (x : Plane) : Four := !₂[R x * cos (A x), R x * sin (A x),
    S x * cos (B x), S x * sin (B x)]
  have ct : ContDiff ℝ ∞ t := by unfold t; fun_prop
  have ca : ContDiff ℝ ∞ A := by
    have := cp (cw c)
    unfold A
    fun_prop
  have cb : ContDiff ℝ ∞ B := ca.add ct
  have cr : ContDiff ℝ ∞ R := by unfold R u; fun_prop
  have cs : ContDiff ℝ ∞ S := by unfold S u; fun_prop
  have cf : ContDiff ℝ ∞ f := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact cr.mul ca.cos
    · exact cr.mul ca.sin
    · exact cs.mul cb.cos
    · exact cs.mul cb.sin
  refine ⟨f, cf, ?_, ?_⟩
  · intro x v
    let P (i : Fin 2) := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)
    have dx (i : Fin 2) : HasFDerivAt (fun z : Plane => k*z i) (k • P i) x :=
      (P i).hasFDerivAt.const_mul k
    have dt : HasFDerivAt t ((speed c (t x))⁻¹ • (k • P 1)) x :=
      (dg _).comp_hasFDerivAt x (dx 1)
    have da := (dx 0).sub ((dp (cw c) (t x)).comp_hasFDerivAt x dt)
    have db := da.add dt
    have d := (ud c (t x)).comp_hasFDerivAt x dt
    have dr := d.cos.const_mul k⁻¹
    have ds' := d.sin.const_mul k⁻¹
    have h1 := polarD (r := R) (b := A) dr da v
    have h2 := polarD (r := S) (b := B) ds' db v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Real.norm_eq_abs, sq_abs, projD cf]
    rw [← add_assoc]
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    simp only [add_apply, sub_apply,
      smul_apply, smul_eq_mul, R, S, w]
    apply metric k _ _ (du c (t x)) (speed c (t x)) (v 0) (v 1)
      ((speed c (t x))⁻¹ * (k*v 1)) hk.ne' (cos_sq_add_sin_sq _)
      (Real.sq_sqrt (rad hc _).le)
    exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (rad hc _)).ne' _
  · intro x y
    have it (z : Plane) : prim (speed c) (t z) = k*z 1 := ig _
    have pw : Function.Periodic (w c) (2*π) := by
      intro z
      unfold w
      rw [pu c z]
    have sw (n : ℤ) := shift (cw c) pw (t y) n
    have ss (n : ℤ) := shift (ds hc) (ps c) (t y) n
    have pr (z : Plane) : 0 < R z := mul_pos (inv_pos.mpr hk) (pos hc _).2
    have pq (z : Plane) : 0 < S z := mul_pos (inv_pos.mpr hk) (pos hc _).1
    constructor
    · intro h
      have hh (i : Fin 4) := congrArg (fun z : Four => z i) h
      obtain ⟨m, hm⟩ := polar (x := A x) (y := A y) (pr x) (pr y) (hh 0) (hh 1)
      obtain ⟨l, hl'⟩ := polar (x := B x) (y := B y) (pq x) (pq y) (hh 2) (hh 3)
      let n := l-m
      have ht : t x = t y + n*(2*π) := by
        unfold B at hl'
        unfold n
        push_cast
        linarith
      have h0 := sw n
      rw [← ht, hw] at h0
      have h1 := ss n
      rw [← ht, hl, it, it] at h1
      unfold A at hm
      refine ⟨m,n,?_⟩
      ext i
      fin_cases i <;> simp [zsmul_eq_mul]
      · apply mul_left_cancel₀ hk.ne'
        linear_combination hm + h0 - ((m:ℝ) + n/2) * ka
      · apply mul_left_cancel₀ hk.ne'
        linear_combination h1 - ((n:ℝ) * √3 / 2) * ka
    · rintro ⟨m,n,h⟩
      have h0 := congrArg (fun z : Plane => z 0) h
      have h1 := congrArg (fun z : Plane => z 1) h
      simp [zsmul_eq_mul] at h0 h1
      have ht : t x = t y + n*(2*π) := by
        apply inj
        rw [ss n, hl, it, it]
        linear_combination k * h1 + ((n:ℝ) * √3 / 2) * ka
      have hu : u c (t x) = u c (t y) := by
        rw [ht]
        simpa [zsmul_eq_mul] using (pu c).zsmul n (t y)
      have hA : A x = A y + m*(2*π) := by
        unfold A
        rw [ht, sw n, hw]
        linear_combination k * h0 + ((m:ℝ) + n/2) * ka
      have hB : B x = B y + ((m+n:ℤ):ℝ)*(2*π) := by
        unfold B
        rw [hA, ht]
        push_cast
        ring
      unfold f R S
      rw [hu, hA, hB, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
        cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
