import OMAStatements.S_mo_433182

open OMA.S_mo_433182 MeasureTheory Set

namespace OMA.P_mo_433182

noncomputable def d (x : ℝ) := Real.sqrt (1 - x^2/4)
noncomputable def h (x : ℝ) := Real.sqrt (1 - x^2) / d x
noncomputable def G (v : Plane) : Plane := (v.1, v.2 / d v.1)
noncomputable def z (v : Plane) : ℝ := (G v).1 * (G v).2 / 2
def D : Set Plane := {v | v.1^2 ≤ 1 ∧ v.2^2 ≤ 1 ∧
  v.1^2 + v.2^2 ≤ 1 + v.1^2 * v.2^2 / 4}

lemma d_sq {x : ℝ} (hx : x^2 ≤ 1) : d x ^ 2 = 1 - x^2/4 :=
  Real.sq_sqrt (by linarith)
lemma d_pos {x : ℝ} (hx : x^2 ≤ 1) : 0 < d x := Real.sqrt_pos.2 (by linarith)
lemma h_nonneg {x : ℝ} (hx : x^2 ≤ 1) : 0 ≤ h x :=
  div_nonneg (Real.sqrt_nonneg _) (d_pos hx).le
lemma h_sq {x : ℝ} (hx : x^2 ≤ 1) : h x ^ 2 * d x ^ 2 = 1-x^2 := by
  unfold h
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (d_pos hx).ne'), Real.sq_sqrt (by linarith)]

lemma y_bound {x y : ℝ} (hx : x^2 ≤ 1) (hh : y^2*d x^2 ≤ 1-x^2) : y^2 ≤ 1 := by
  by_contra! H
  have := mul_lt_mul_of_pos_right H (sq_pos_of_pos (d_pos hx))
  rw [one_mul, d_sq hx] at this
  rw [d_sq hx] at hh
  linarith [sq_nonneg x]

lemma section_eq (x : ℝ) : {y : ℝ | (x,y) ∈ D} =
    if x^2 ≤ 1 then Icc (-h x) (h x) else ∅ := by
  classical
  by_cases hx : x^2 ≤ 1
  · rw [if_pos hx]
    ext y
    change (x^2 ≤ 1 ∧ y^2 ≤ 1 ∧ x^2+y^2 ≤ 1+x^2*y^2/4) ↔ _
    have hp := d_pos hx
    have hs := h_sq hx
    have hn := h_nonneg hx
    have he : y^2*d x^2 ≤ 1-x^2 ↔ y^2 ≤ h x^2 := by
      rw [← hs, mul_le_mul_iff_left₀ (sq_pos_of_pos hp)]
    constructor
    · rintro ⟨_,_,hy⟩
      have hy' : y^2*d x^2 ≤ 1-x^2 := by rw [d_sq hx]; linarith
      have := he.mp hy'
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hl,hr⟩
      have hy' := he.mpr (show y^2 ≤ h x^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ y+h x by linarith)])
      refine ⟨hx,y_bound hx hy',?_⟩
      rw [d_sq hx] at hy'
      linarith
  · rw [if_neg hx]
    ext y
    change (_ ∧ _ ∧ _) ↔ y ∈ (∅ : Set ℝ)
    simp only [hx, false_and, mem_empty_iff_false]

lemma image_D : G '' disk = D := by
  ext v
  rcases v with ⟨x,y⟩
  constructor
  · rintro ⟨⟨a,b⟩, hv, e⟩
    change a^2+b^2 ≤ 1 at hv
    have ha : a^2 ≤ 1 := by nlinarith
    change (a,b/d a) = (x,y) at e
    rw [← e]
    have hh : (b/d a)^2*d a^2 ≤ 1-a^2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (d_pos ha).ne')]; linarith
    refine ⟨ha,y_bound ha hh,?_⟩
    rw [d_sq ha] at hh
    linarith
  · rintro ⟨hx,hy,hh⟩
    refine ⟨(x,y*d x), ?_, ?_⟩
    · change x^2+(y*d x)^2 ≤ 1
      rw [mul_pow,d_sq hx]; linarith
    · change (x,y*d x/d x) = (x,y)
      rw [mul_div_cancel_right₀ _ (d_pos hx).ne']

lemma swap_D : Prod.swap ⁻¹' D = D := by
  ext v
  simp only [mem_preimage, D, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨b,a,by simpa only [add_comm, mul_comm] using c⟩

lemma endpoint {x : ℝ} (hx : x^2 ≤ 1) (y : ℝ) (hy : y^2 = h x^2) :
    ∃ v, normSq v = 1 ∧ G v = (x,y) := by
  refine ⟨(x,y*d x), ?_, ?_⟩
  · change x^2+(y*d x)^2 = 1
    rw [mul_pow, hy, h_sq hx]; ring
  · change (x,y*d x/d x) = (x,y)
    rw [mul_div_cancel_right₀ _ (d_pos hx).ne']

lemma boundary : Boundary G z := by
  have hc : ∀ t : ℝ, (Real.cos t)^2 ≤ 1 := fun t => by nlinarith [Real.sin_sq_add_cos_sq t]
  have hd : ∀ t : ℝ, 0 < d (Real.cos t) := fun t => d_pos (hc t)
  have dc : ContDiff ℝ 1 (fun t : ℝ => d (Real.cos t)) := by
    unfold d
    apply ContDiff.sqrt
    · fun_prop
    · intro t; have := hc t; linarith
  have yc : ContDiff ℝ 1 (fun t : ℝ => Real.sin t / d (Real.cos t)) :=
    Real.contDiff_sin.div dc (fun t => (hd t).ne')
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change ContinuousOn (fun v : Plane => (v.1,v.2 / d v.1)) disk
    apply ContinuousOn.prodMk continuousOn_fst
    apply continuousOn_snd.div
    · unfold d; fun_prop
    · intro v hv
      change v.1^2+v.2^2 ≤ 1 at hv
      exact (d_pos (by nlinarith : v.1^2 ≤ 1)).ne'
  · intro a ha b hb e
    have ex : a.1 = b.1 := by
      change (G a).1 = (G b).1
      exact congrArg Prod.fst e
    have ey : a.2/d a.1 = b.2/d b.1 := congrArg Prod.snd e
    rw [← ex] at ey
    change a.1^2+a.2^2 ≤ 1 at ha
    exact Prod.ext ex ((div_left_inj' (d_pos (by nlinarith : a.1^2 ≤ 1)).ne').mp ey)
  · exact ⟨(0,0), by norm_num [normSq], by simp [G]⟩
  · intro v hv
    change v.1^2+v.2^2 = 1 at hv
    have hx : v.1^2 ≤ 1 := by nlinarith
    have e : (v.2/d v.1)^2*d v.1^2 = v.2^2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (d_pos hx).ne')]
    rw [d_sq hx] at e
    change v.1^2+(v.2/d v.1)^2 = 1+(v.1*(v.2/d v.1)/2)^2
    linarith [show (v.1*(v.2/d v.1)/2)^2 = v.1^2*(v.2/d v.1)^2/4 by ring]
  · exact Real.contDiff_cos.prodMk yc
  · change ContDiff ℝ 1 (fun t : ℝ => Real.cos t*(Real.sin t/d (Real.cos t))/2)
    fun_prop
  · intro t
    let X := Real.cos
    let Y := fun s : ℝ => Real.sin s/d (Real.cos s)
    have hx : HasDerivAt X (-Real.sin t) t := Real.hasDerivAt_cos t
    have hy : HasDerivAt Y (deriv Y t) t := (yc.differentiable_one t).hasDerivAt
    have hz := ((hx.mul hy).div_const 2).deriv
    change (deriv (fun s : ℝ => X s*Y s/2) t)^2 < (deriv X t)^2+(deriv Y t)^2
    change deriv (fun s : ℝ => X s*Y s/2) t = _ at hz
    rw [hz,hx.deriv]
    have hmem : G (circle t) ∈ D := by
      rw [← image_D]
      exact ⟨circle t, by change (Real.cos t)^2+(Real.sin t)^2 ≤ 1; linarith [Real.sin_sq_add_cos_sq t], rfl⟩
    have hyb : (Y t)^2 ≤ 1 := hmem.2.1
    have hxb : (X t)^2 ≤ 1 := hc t
    have hn : (Real.sin t)^2+(deriv Y t)^2 > 0 := by
      by_contra! hh
      have hs : Real.sin t = 0 := by nlinarith
      have hdy : deriv Y t = 0 := by nlinarith
      have hd' := (dc.differentiable_one t).hasDerivAt
      have e := (hy.mul hd').deriv
      have eq : (fun s : ℝ => Y s*d (Real.cos s)) = Real.sin := by
        funext s; exact div_mul_cancel₀ _ (hd s).ne'
      change deriv (fun s : ℝ => Y s*d (Real.cos s)) t = _ at e
      rw [eq, (Real.hasDerivAt_sin t).deriv, hdy] at e
      have : Y t = 0 := by simp [Y,hs]
      rw [this] at e
      have : Real.cos t = 0 := by linarith
      nlinarith [Real.sin_sq_add_cos_sq t]
    have hy' := mul_nonneg (sq_nonneg (Real.sin t)) (sub_nonneg.mpr hyb)
    have hx' := mul_nonneg (sq_nonneg (deriv Y t)) (sub_nonneg.mpr hxb)
    nlinarith [sq_nonneg (-Real.sin t*Y t-X t*deriv Y t)]

lemma D_meas : MeasurableSet D := by
  have h₁ := measurableSet_le (f := fun v : Plane => v.1^2) (g := fun _ => (1:ℝ)) (by fun_prop) (by fun_prop)
  have h₂ := measurableSet_le (f := fun v : Plane => v.2^2) (g := fun _ => (1:ℝ)) (by fun_prop) (by fun_prop)
  have h₃ := measurableSet_le (f := fun v : Plane => v.1^2+v.2^2) (g := fun v => 1+v.1^2*v.2^2/4) (by fun_prop) (by fun_prop)
  exact h₁.inter (h₂.inter h₃)

lemma D_fin : volume D < ⊤ := by
  have hs : D ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
    intro v hv
    rcases hv with ⟨hx,hy,_⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩,⟨by nlinarith, by nlinarith⟩⟩
  refine (measure_mono hs).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma bounded_int {f : Plane → ℝ} (hf : Measurable f) {C : ℝ}
    (hh : ∀ v ∈ D, |f v| ≤ C) : IntegrableOn f D := by
  apply IntegrableOn.of_bound D_fin hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem D_meas] with v hv
  exact (Real.norm_eq_abs _).trans_le (hh v hv)

noncomputable def cal (f : Plane → ℝ) (v : Plane) := (1-v.1*f v/2)/d v.1

lemma cal_int {f : Plane → ℝ} (hf : Measurable f) (hb : ∀ v, (f v)^2 ≤ 1) :
    IntegrableOn (cal f) D := by
  apply bounded_int (C := 3)
  · unfold cal d; fun_prop
  · intro v hv
    have hx := hv.1
    have hd := d_pos hx
    have hd' := d_sq hx
    have hmin : 1/2 ≤ d v.1 := by nlinarith
    have hq := hb v
    rw [cal,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
    constructor <;> nlinarith [sq_nonneg (v.1-f v),sq_nonneg (v.1+f v)]

lemma cal_integral (u f : Plane → ℝ) (hf : Measurable f) (hb : ∀ v, (f v)^2 ≤ 1)
    (hs : Slice D u f) (hu : ∀ x y, x^2 ≤ 1 → y^2 = h x^2 → u (x,y) = x*y/2) :
    (∫ v in D, cal f v) = Real.pi := by
  classical
  rw [← integral_indicator D_meas, Measure.volume_eq_prod]
  rw [integral_prod _ ((integrable_indicator_iff D_meas).2 (cal_int hf hb))]
  have he : (∫ x : ℝ, ∫ y : ℝ, D.indicator (cal f) (x,y)) =
      ∫ x : ℝ, (Icc (-1:ℝ) 1).indicator (fun x => 2*Real.sqrt (1-x^2)) x := by
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    have ee : (fun y : ℝ => D.indicator (cal f) (x,y)) =
        ({y : ℝ | (x,y) ∈ D}).indicator (fun y => cal f (x,y)) := by
      funext y
      by_cases hy : (x,y) ∈ D <;> simp [hy]
    rw [ee, section_eq]
    by_cases hx' : x^2 ≤ 1
    · rw [if_pos hx', integral_indicator measurableSet_Icc, indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨by nlinarith,by nlinarith⟩)]
      have hn := h_nonneg hx'
      have hq := hx (-h x) (h x) (by linarith) (by
        intro y hy
        have : y ∈ {y : ℝ | (x,y) ∈ D} := by
          rw [section_eq,if_pos hx']; exact hy
        exact this)
      rw [hu x (h x) hx' rfl, hu x (-h x) hx' (by ring)] at hq
      have hm : Measurable (fun y : ℝ => f (x,y)) := hf.comp (by fun_prop)
      have hi : IntegrableOn (fun y : ℝ => f (x,y)) (Icc (-h x) (h x)) := by
        apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; simp) hm.aestronglyMeasurable 1
        exact Filter.Eventually.of_forall (fun y => by rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [hb (x,y)])
      change (∫ y in Icc (-h x) (h x), (1-x*f (x,y)/2)/d x) = _
      simp_rw [show ∀ y : ℝ, x*f (x,y)/2 = (x/2)*f (x,y) by intro; ring]
      have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-h x) (h x)) := integrableOn_const (by simp [Real.volume_Icc])
      rw [integral_div, integral_sub hc (hi.const_mul _), integral_const_mul, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith), hq]
      simp only [smul_eq_mul, mul_one]
      have hd := d_pos hx'
      have hd' := d_sq hx'
      have hh : h x*d x = Real.sqrt (1-x^2) := div_mul_cancel₀ _ hd.ne'
      apply (div_eq_iff hd.ne').2
      rw [← hh]
      linear_combination -2*h x*hd'
    · rw [if_neg hx', indicator_of_notMem (show x ∉ Icc (-1:ℝ) 1 from fun hh => hx' (by nlinarith [hh.1,hh.2]))]
      simp
  rw [he, integral_indicator measurableSet_Icc, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_sqrt_one_sub_sq]
  ring

lemma cal_swap (f : Plane → ℝ) :
    (∫ v in D, cal (f ∘ Prod.swap) v) =
      ∫ v in D, (1-v.2*f v/2)/d v.2 := by
  rw [← integral_indicator D_meas, ← integral_indicator D_meas, Measure.volume_eq_prod, ← integral_prod_swap]
  congr 1
  funext v
  have hh : v.swap ∈ D ↔ v ∈ D := by
    change v ∈ Prod.swap ⁻¹' D ↔ _; rw [swap_D]
  by_cases hv : v ∈ D <;> simp [cal, hv, hh]

lemma gap {x p q : ℝ} (hx : x^2 ≤ 1) (hpq : p^2+q^2 ≤ 1) :
    Real.sqrt (1-p^2-q^2) + (p^2+(q-x/2)^2)/2 ≤ (1-x*q/2)/d x := by
  let a := Real.sqrt (1-p^2-q^2)
  let g := (1-x*q/2)/d x-a
  have ha : a^2 = 1-p^2-q^2 := Real.sq_sqrt (by linarith)
  have hd := d_pos hx
  have hd' := d_sq hx
  have hd1 : d x ≤ 1 := by nlinarith [sq_nonneg x]
  have hg : d x*g = 1-x*q/2-d x*a := by dsimp [g]; field_simp
  have h₁ : (p^2+(q-x/2)^2)/2 ≤ d x*g := by nlinarith [sq_nonneg (a-d x)]
  have h₂ : 0 ≤ g := by
    by_contra! hh
    have := mul_neg_of_pos_of_neg hd hh
    nlinarith [sq_nonneg p, sq_nonneg (q-x/2)]
  have h₃ := mul_le_mul_of_nonneg_right hd1 h₂
  change a + (p^2+(q-x/2)^2)/2 ≤ _
  dsimp [g] at h₃
  linarith

lemma moment_int : IntegrableOn (fun v : Plane => v.1^2/16) D := by
  apply bounded_int (C := 1)
  · fun_prop
  · intro v hv
    rw [abs_of_nonneg (by positivity)]
    linarith [hv.1]

lemma moment_pos : 0 < ∫ v in D, v.1^2/16 := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun v : Plane => show 0 ≤ v.1^2/16 by positivity)) moment_int).2
  have hh : Icc (1/4:ℝ) (1/2) ×ˢ Icc (1/4:ℝ) (1/2) ⊆
      Function.support (fun v : Plane => v.1^2/16) ∩ D := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hxx : x^2 ≤ 1/4 := by nlinarith [hx.1,hx.2]
    have hyy : y^2 ≤ 1/4 := by nlinarith [hy.1,hy.2]
    exact ⟨by simp [Function.mem_support,show x ≠ 0 by linarith [hx.1]],by
      refine ⟨by linarith,by linarith,?_⟩
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]⟩
  apply lt_of_lt_of_le _ (measure_mono hh)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

end OMA.P_mo_433182

open OMA.P_mo_433182

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433182.main) := by
  intro H
  let B := Real.pi - (∫ v in D, v.1^2/16)/2
  have hB : B < Real.pi := by dsimp [B]; linarith [moment_pos]
  apply (not_le.mpr hB) (H G z boundary B ?_)
  intro S
  have mp := S.measurable_p
  have mq := S.measurable_q
  have hp : ∀ v, (S.p v)^2 ≤ 1 := fun v => by nlinarith [S.slopes v]
  have hq : ∀ v, (S.q v)^2 ≤ 1 := fun v => by nlinarith [S.slopes v]
  have ht : ∀ x y, x^2 ≤ 1 → y^2 = h x^2 → S.height (x,y) = x*y/2 := by
    intro x y hx hy
    obtain ⟨v,hv,e⟩ := endpoint hx y hy
    rw [← e, S.boundary_height v hv]
    simp [z,e]
  have hv := S.vertical
  rw [image_D] at hv
  have vv := cal_integral S.height S.q S.measurable_q hq hv ht
  have hh := S.horizontal
  rw [image_D,swap_D] at hh
  have hh' : ∀ x y, x^2 ≤ 1 → y^2 = h x^2 → (S.height ∘ Prod.swap) (x,y) = x*y/2 := by
    intro x y hx hy
    have e : (x,y) ∈ D := by
      change y ∈ {y : ℝ | (x,y) ∈ D}
      rw [section_eq,if_pos hx]
      exact ⟨by nlinarith [h_nonneg hx], by nlinarith [h_nonneg hx]⟩
    have e' : (y,x) ∈ D := by
      change (x,y) ∈ Prod.swap ⁻¹' D
      rw [swap_D]; exact e
    have eq : x^2 = h y^2 := by
      have h₁ := h_sq hx
      have h₂ := h_sq e'.1
      rw [← hy,d_sq hx] at h₁
      rw [d_sq e'.1] at h₂
      apply (mul_left_cancel₀ (show 1-y^2/4 ≠ 0 by have := e'.1; dsimp at this; linarith))
      linarith
    simpa [Function.comp_def,mul_comm] using ht y x e'.1 eq
  have ww := cal_integral _ _ (S.measurable_p.comp measurable_swap) (fun v => hp v.swap) hh hh'
  rw [cal_swap] at ww
  let a := fun v : Plane => Real.sqrt (1-(S.p v)^2-(S.q v)^2)
  have ai : IntegrableOn a D := by
    apply bounded_int (C := 1)
    · dsimp [a]; fun_prop
    · intro v hv
      dsimp [a]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_iff).2 (by constructor <;> nlinarith [sq_nonneg (S.p v), sq_nonneg (S.q v)])
  have c₁ := cal_int S.measurable_q hq
  have c₂ : IntegrableOn (fun v : Plane => (1-v.2*S.p v/2)/d v.2) D := by
    apply bounded_int (C := 3)
    · unfold d; fun_prop
    · intro v hv
      have hx := hv.2.1
      have hd := d_pos hx
      have hd' := d_sq hx
      have hmin : 1/2 ≤ d v.2 := by nlinarith
      rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
      constructor <;> nlinarith [hp v,sq_nonneg (v.2-S.p v),sq_nonneg (v.2+S.p v)]
  have e := setIntegral_mono_on ((ai.const_mul 2).add moment_int) (c₁.add c₂) D_meas (fun v hv => by
    have e₁ := gap hv.1 (S.slopes v)
    have e₂ := gap hv.2.1 (show (S.q v)^2+(S.p v)^2 ≤ 1 by linarith [S.slopes v])
    rw [show 1-(S.q v)^2-(S.p v)^2 = 1-(S.p v)^2-(S.q v)^2 by ring] at e₂
    dsimp [a,cal,Pi.add_apply,Pi.mul_apply]
    nlinarith [sq_nonneg (S.q v-v.1/4),sq_nonneg (S.p v-v.2/2),sq_nonneg (S.p v)])
  rw [integral_add' (ai.const_mul 2) moment_int,integral_const_mul,integral_add' c₁ c₂,vv,ww] at e
  unfold area
  rw [image_D]
  change (∫ v in D, a v) ≤ B
  dsimp [B]
  linarith
