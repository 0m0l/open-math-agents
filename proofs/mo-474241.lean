import OMAStatements.S_mo_474241

open OMA.S_mo_474241

namespace InformationScore

/- A supporting line for the entropy summand, including the endpoint zero. -/
private theorem tangent {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ha : 0 < a) :
    y * Real.log (y/a) + (1 + Real.log (y/a)) * (x-y) ≤ x * Real.log (x/a) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    nlinarith
  have hh := mul_le_mul_of_nonneg_right
    (Real.self_sub_one_le_mul_log (div_nonneg hx hy.le)) hy.le
  have ht : (x/y)*y = x := div_mul_cancel₀ x hy.ne'
  have hh' : x-y ≤ x * Real.log (x/y) := by
    calc
      x-y = (x/y-1)*y := by rw [sub_mul, ht, one_mul]
      _ ≤ (x/y*Real.log (x/y))*y := hh
      _ = x*Real.log (x/y) := by rw [mul_right_comm, ht]
  rw [Real.log_div h.ne' hy.ne'] at hh'
  rw [Real.log_div hy.ne' ha.ne', Real.log_div h.ne' ha.ne']
  linarith

private theorem minimizes {u v w m : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hm : 0 < m) (hz : 0 < 1-2*m)
    (hs : Real.log (m/u) + Real.log (m/v) = 2*Real.log ((1-2*m)/w)) :
    ∀ r ∈ Set.Icc (0:ℝ) (1/2), kl u v w m ≤ kl u v w r := by
  intro r hr
  have hres : 0 ≤ 1-2*r := by linarith [hr.2]
  have he := congrArg (fun x : ℝ => (r-m)*x) hs
  unfold kl
  linarith only [tangent hr.1 hm hu, tangent hr.1 hm hv, tangent hres hz hw, he]

private theorem affinity (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hn : A^2/2+B^2=7/8) :
    IsLeast ((fun r : ℝ => 2-2*(A*Real.sqrt r+B*Real.sqrt (1-2*r))) ''
      Set.Icc (0:ℝ) (1/2)) (2-2*Real.sqrt (7/8)) := by
  let D : ℝ := Real.sqrt (7/8)
  have hd : 0 < D := Real.sqrt_pos.2 (by norm_num)
  have hd2 : D^2 = 7/8 := Real.sq_sqrt (by norm_num)
  let p := A/(2*D)
  let q := B/D
  have hp : 0 ≤ p := div_nonneg ha (by positivity)
  have hq : 0 ≤ q := div_nonneg hb hd.le
  have hpq : 2*p^2+q^2=1 := by
    dsimp only [p,q]
    field_simp
    nlinarith only [hn,hd2]
  have hatt : A*p+B*q=D := by
    dsimp only [p,q]
    field_simp
    nlinarith only [hn,hd2]
  constructor
  · refine ⟨p^2, ⟨sq_nonneg _, by nlinarith [sq_nonneg q]⟩, ?_⟩
    change 2-2*(A*Real.sqrt (p^2)+B*Real.sqrt (1-2*p^2))=2-2*D
    rw [show 1-2*p^2=q^2 by linarith, Real.sqrt_sq hp, Real.sqrt_sq hq, hatt]
  · rintro _ ⟨r,hr,rfl⟩
    let x := Real.sqrt r
    let y := Real.sqrt (1-2*r)
    have hx : x^2=r := Real.sq_sqrt hr.1
    have hy : y^2=1-2*r := Real.sq_sqrt (by linarith [hr.2])
    have hc : 2*x^2+y^2=1 := by linarith
    have hi : (A*x+B*y)^2 + (A*y-2*B*x)^2/2 = (A^2/2+B^2)*(2*x^2+y^2) := by ring
    rw [hn,hc,mul_one,←hd2] at hi
    have hs : (A*x+B*y)^2 ≤ D^2 := by linarith [sq_nonneg (A*y-2*B*x)]
    have hl : A*x+B*y ≤ D := (abs_le_of_sq_le_sq' hs hd.le).2
    change 2-2*D ≤ 2-2*(A*x+B*y)
    linarith

theorem result : type_of% @OMA.S_mo_474241.main := by
  intro L
  let t : ℝ := min (1/16) (Real.exp L/16)
  let a := t+1/2
  let w := 1-a^2-t^2
  let m := (4/3:ℝ)*a*t
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have hs : t≤1/16 := min_le_left _ _
  have he : t≤Real.exp L/16 := min_le_right _ _
  have ha : 0<a := by dsimp only [a]; positivity
  have hw : 0<w := by
    dsimp only [w,a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1/16+t by linarith)]
  have hm : 0 < m := by dsimp only [m]; positivity
  have hz : 1-2*m=(4/3:ℝ)*w := by dsimp only [m,w,a]; ring
  have hzp : 0<1-2*m := by rw [hz]; positivity
  have hu : 0<a^2 := sq_pos_of_pos ha
  have hv : 0<t^2 := sq_pos_of_pos ht
  refine ⟨a^2,t^2,w,m,hu,hv,hw,by dsimp only [w]; ring,⟨hm.le, by linarith⟩,?_,?_,?_⟩
  · apply minimizes hu hv hw hm hzp
    rw [←Real.log_mul (div_pos hm hu).ne' (div_pos hm hv).ne']
    have hprod : m/a^2*(m/t^2)=(4/3:ℝ)^2 := by
      dsimp only [m]
      field_simp
    rw [hprod, Real.log_pow, hz, mul_div_cancel_right₀ _ hw.ne']
    norm_num
  · have hn : (a+t)^2/2+(Real.sqrt w)^2=7/8 := by
      rw [Real.sq_sqrt hw.le]
      dsimp only [w,a]
      ring
    have hf : hell (a^2) (t^2) w = (fun r : ℝ => 2-2*((a+t)*Real.sqrt r+Real.sqrt w*Real.sqrt (1-2*r))) := by
      funext r
      simp only [hell, Real.sqrt_sq ha.le, Real.sqrt_sq ht.le]
    rw [hf]
    exact
      affinity (a+t) (Real.sqrt w) (add_nonneg ha.le ht.le) (Real.sqrt_nonneg _) hn
  · have hh : (4/3:ℝ)*t < Real.exp L*a := by
      dsimp only [a]
      nlinarith [mul_nonneg (Real.exp_pos L).le ht.le]
    have hscore : m/a^2 < Real.exp L := by
      apply (div_lt_iff₀ hu).2
      dsimp only [m]
      nlinarith only [mul_lt_mul_of_pos_right hh ha]
    simpa only [Real.log_exp] using Real.log_lt_log (div_pos hm hu) hscore

end InformationScore

theorem OMA.solution : type_of% @OMA.S_mo_474241.main := InformationScore.result
