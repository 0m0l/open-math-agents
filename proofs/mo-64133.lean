import OMAStatements.S_mo_64133

/-!
# An analytic obstruction to continuous choices for unitary words

Source: https://mathoverflow.net/questions/64133
Credit: @RGerhardt-Pressmind

The exponents are 2 and −1. The real part of an SU(2) coordinate is forced
by the word equation. Its imaginary part would have to pass two barriers
in an order incompatible with continuity.
-/

namespace AnalyticWord
open OMA.S_mo_64133 Set Matrix
open scoped Matrix ComplexConjugate Topology
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- The standard coordinates of a special unitary matrix when the squared norms sum to one. -/
noncomputable def pair (z w : ℂ) : M := !![z,w; -conj w,conj z]
def C (x y : ℝ) : ℂ := ⟨x,y⟩
@[simp] theorem Cre (x y : ℝ) : (C x y).re = x := rfl
@[simp] theorem Cim (x y : ℝ) : (C x y).im = y := rfl

theorem pair_mul (z w s t : ℂ) :
    pair z w * pair s t = pair (z*s-w*conj t) (z*t+w*conj s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem pair_star (z w : ℂ) : star (pair z w) = pair (conj z) (-w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair,Matrix.star_apply]

@[simp] theorem pair_one : pair 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair, Matrix.one_apply]

theorem pair_det (z w : ℂ) : (pair z w).det = z*conj z+w*conj w := by
  simp [pair,Matrix.det_fin_two]

theorem pair_mem {z w : ℂ} (h : z*conj z + w*conj w = 1) :
    pair z w ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,pair_star,pair_mul]
  simpa [mul_comm] using congrArg (fun x : ℂ => pair x 0) h

/-- Equals one at both ends of the obstruction interval and zero at the required final time. -/
noncomputable def u (t : ℝ) := 1-t^2*(2*t-1)^2
noncomputable def c (r : ℝ) := (1-r^2)/(1+r^2)
noncomputable def s (r : ℝ) := 2*r/(1+r^2)
noncomputable def H (t : ℝ) := t^2+(1/2-t)^2
noncomputable def h (t : ℝ) := (t^2-(1/2-t)^2)/H t
noncomputable def l (t : ℝ) := 2*t*(1/2-t)/H t
theorem Hpos (t : ℝ) : 0 < H t := by
  dsimp [H]
  nlinarith [sq_nonneg (t-1/4)]
theorem unit_cs (r : ℝ) : c r ^2+s r ^2=1 := by
  unfold c s
  field_simp
  ring
theorem unit_hl (t : ℝ) : h t ^2 + l t ^2=1 := by
  unfold h l
  field_simp [(Hpos t).ne']
  unfold H
  ring
noncomputable def az (t : ℝ) := C (c (u t)) (s (u t)*h t)
noncomputable def aw (t : ℝ) := C (s (u t)*l t) 0
noncomputable def bz (t : ℝ) := C (c (u t/2)) (s (u t/2))

theorem azw_unit (t : ℝ) : az t*conj (az t)+aw t*conj (aw t) = 1 := by
  apply Complex.ext
  · simp [az,aw,Complex.mul_re]
    linear_combination unit_cs (u t) + s (u t)^2 * unit_hl t
  · simp [az,aw,Complex.mul_im]; ring
theorem bz_unit (t : ℝ) : bz t*conj (bz t)+0*conj 0 = 1 := by
  apply Complex.ext
  · simp [bz,Complex.mul_re]
    linear_combination unit_cs (u t/2)
  · simp [bz,Complex.mul_im]; ring
noncomputable def A (t : ℝ) : U 2 := ⟨pair (az t) (aw t),pair_mem (azw_unit t)⟩
noncomputable def B (t : ℝ) : U 2 := ⟨pair (bz t) 0,pair_mem (bz_unit t)⟩

theorem coe_smooth : ContDiff ℝ ⊤ (Complex.ofReal) :=
  Complex.ofRealCLM.contDiff

theorem Cexpr (x y : ℝ) : C x y = x + y * Complex.I := by
  apply Complex.ext <;> simp [C,Complex.mul_re,Complex.mul_im]


theorem u_bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    63/64 ≤ u t ∧ u t ≤ 1 := by
  have ht0 := ht.1
  have ht1 := ht.2
  have lo : 0 ≤ t*(1-2*t) := mul_nonneg ht0 (by linarith)
  have hi : t*(1-2*t) ≤ 1/8 := by nlinarith [sq_nonneg (t-1/4)]
  unfold u
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1/8+t*(1-2*t) by linarith)]
  · nlinarith only [sq_nonneg (t*(1-2*t))]

theorem coeff_bounds {r : ℝ} (hr : 63/64 ≤ r) (hr' : r ≤ 1) :
    0 ≤ c r ∧ c r ≤ 1/32 ∧ 3/4 ≤ s (r/2) ∧ s (r/2) ≤ 1 ∧
    0 ≤ c (r/2) ∧ c (r/2) ≤ 1 := by
  have hr0 : 0 ≤ r := by linarith
  have hsq : r^2 ≤ 1 := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr')]
  have hlow : (63/64:ℝ)^2 ≤ r^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 63/64) hr]
  have dp : 0 < 1+r^2 := by positivity
  have dq : 0 < 1+(r/2)^2 := by positivity
  unfold c s
  refine ⟨div_nonneg (by linarith) dp.le,(div_le_iff₀ dp).2 (by nlinarith),
    (le_div_iff₀ dq).2 (by nlinarith), (div_le_iff₀ dq).2 (by nlinarith [sq_nonneg (1-r/2)]),
    div_nonneg (by nlinarith) dq.le, (div_le_iff₀ dq).2 (by nlinarith [sq_nonneg r])⟩

noncomputable def phi (C s c d : ℝ) : ℝ := d-4*(1-C^2-d^2)*(s^2*d+C*s*c)

theorem signs {x a b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/32)
    (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 < phi x a b (-1/2) ∧ phi x a b (1/2) < 0 := by
  have a0 : 0 ≤ a := by linarith
  have x2 : x^2 ≤ (1/32:ℝ)^2 := by nlinarith [mul_self_le_mul_self h0 h1]
  have a2 : (3/4:ℝ)^2 ≤ a^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3/4) ha]
  have ub : x*a*b ≤ 1/32 := by
    calc x*a*b ≤ x*a*1 := by gcongr
         _ ≤ x*1 := by rw [mul_one]; gcongr
         _ ≤ 1/32 := by rw [mul_one]; exact h1
  have j : (2/3:ℝ) ≤ 3/4-x^2 := by nlinarith
  have p : (1/4:ℝ) ≤ a^2/2-x*a*b := by nlinarith
  have q : (1/4:ℝ) ≤ a^2/2+x*a*b := by nlinarith [mul_nonneg (mul_nonneg h0 a0) hb]
  constructor
  · unfold phi
    nlinarith only [mul_le_mul j p (by norm_num) (by linarith : 0 ≤ 3/4-x^2)]
  · unfold phi
    nlinarith only [mul_le_mul j q (by norm_num) (by linarith : 0 ≤ 3/4-x^2)]

/-- The forced scalar equation cannot hold continuously even on the first half of the path. -/
theorem no_height (d : ℝ → ℝ) (hd : ContinuousOn d (Icc 0 1))
    (eq : ∀ t ∈ Icc (0:ℝ) 1, s (u t)*h t = phi (c (u t)) (s (u t/2)) (c (u t/2)) (d t)) :
    False := by
  have left := eq 0 (by norm_num)
  have right := eq (1/2) (by norm_num)
  norm_num [s,c,u,h,H,phi] at left right
  have d0 : d 0 = -1 := by
    have e : (d 0+1)*(64*(d 0-1/2)^2+9)=0 := by linear_combination -25*left
    exact (by have := (mul_eq_zero.mp e).resolve_right (by positivity); linarith)
  have d1 : d (1/2) = 1 := by
    have e : (d (1/2)-1)*(64*(d (1/2)+1/2)^2+9)=0 := by linear_combination -25*right
    exact (by have := (mul_eq_zero.mp e).resolve_right (by positivity); linarith)
  have sg {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) := by
    obtain ⟨r,r'⟩ := u_bounds ht
    obtain ⟨h0,h1,ha,ha',hb,hb'⟩ := coeff_bounds r r'
    exact signs h0 h1 ha ha' hb hb'
  have sn {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : 0 ≤ s (u t) := by
    unfold s
    exact div_nonneg (by linarith [(u_bounds ht).1]) (by positivity)
  have ml : d (1/4) < -1/2 := by
    by_contra! hmid
    have images := intermediate_value_Icc (f:=d) (show (0:ℝ) ≤ 1/4 by norm_num)
      (hd.mono (Icc_subset_Icc le_rfl (by norm_num)))
    obtain ⟨t,ht,et⟩ := images (show -1/2 ∈ Icc (d 0) (d (1/4)) from ⟨by rw [d0]; norm_num,hmid⟩)
    have ht' : t ∈ Icc (0:ℝ) (1/2) := ⟨ht.1,by linarith [ht.2]⟩
    have es := eq t ⟨ht.1,by linarith [ht.2]⟩
    rw [et] at es
    have hh : h t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.2]) (Hpos t).le
    linarith [(sg ht').1,mul_nonpos_of_nonneg_of_nonpos (sn ht') hh]
  have images := intermediate_value_Icc (f:=d) (show (1/4:ℝ) ≤ 1/2 by norm_num)
    (hd.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
  obtain ⟨t,ht,et⟩ := images (show 1/2 ∈ Icc (d (1/4)) (d (1/2)) from ⟨by linarith, by rw [d1]; norm_num⟩)
  have ht' : t ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [ht.1],ht.2⟩
  have es := eq t ⟨ht'.1,by linarith [ht.2]⟩
  rw [et] at es
  have hh : 0 ≤ h t := div_nonneg (by nlinarith [ht.1]) (Hpos t).le
  linarith [(sg ht').2, mul_nonneg (sn ht') hh]

noncomputable def detU : U 2 →* ℂ :=
  Matrix.detMonoidHom.comp (unitary M).subtype

theorem det_conj (v x : U 2) : detU (v*x*v⁻¹) = detU x := by
  calc detU (v*x*v⁻¹) = detU (v*v⁻¹*x) := by simp only [map_mul]; ring
       _ = detU x := by simp

theorem shape {V : U 2} (d : detU V = 1) :
    (V : M) = pair (V.val 0 0) (V.val 0 1) := by
  have hd : V.val.det = 1 := d
  have hl : V.val.adjugate * V.val = 1 := by rw [Matrix.adjugate_mul,hd,one_smul]
  have hr : V.val * star V.val = 1 := V.property.2
  have matEq : V.val.adjugate = star V.val := by
    calc V.val.adjugate = V.val.adjugate * (V.val * star V.val) := by rw [hr,mul_one]
         _ = star V.val := by rw [←mul_assoc,hl,one_mul]
  have e0 := congrArg (fun T : M => T 0 0) matEq
  have e1 := congrArg (fun T : M => T 1 0) matEq
  simp [Matrix.adjugate_fin_two,Matrix.star_apply] at e0 e1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair] <;> first | exact e0 | linear_combination -e1

/-- Compute the top left entry of the conjugate, using the special unitary coordinates. -/
theorem entry_formula {z w b : ℂ} (hn : z*conj z + w*conj w = 1) (hb : b*conj b=1) :
    (pair z w * (star (pair b 0) * pair z w * pair b 0) * star (pair z w)) 0 0 =
      z + (w*conj w)*(z*((conj b)^2-1) - conj (z*((conj b)^2-1))) := by
  have inner : star (pair b 0) * pair z w * pair b 0 = pair z ((conj b)^2*w) := by
    rw [pair_star,pair_mul,pair_mul]
    simp
    congr 1
    · linear_combination z*hb
    · ring
  rw [inner,pair_star,pair_mul,pair_mul]
  simp [pair]
  linear_combination z*hn

theorem scalar_entry {z w b a : ℂ} (hn : z*conj z + w*conj w = 1) (hb : b*conj b=1)
    (e : a = z + (w*conj w)*(z*((conj b)^2-1) - conj (z*((conj b)^2-1)))) :
    a.re = z.re ∧ a.im = phi z.re b.im b.re z.im := by
  have yr := congrArg Complex.re hn
  have br := congrArg Complex.re hb
  simp [Complex.mul_re] at yr br
  have wr : w*conj w = C (1 - z.re^2-z.im^2) 0 := by
    apply Complex.ext
    · simp [Complex.mul_re]; nlinarith only [yr]
    · simp [Complex.mul_im]; ring
  have kr : ((conj b)^2-1).re = -2*b.im^2 := by
    simp [pow_two,Complex.mul_re]; nlinarith only [br]
  have ki : ((conj b)^2-1).im = -2*b.re*b.im := by
    simp [pow_two,Complex.mul_im]; ring
  let v : ℂ := z*((conj b)^2-1)
  have vi : v.im = z.re*(-2*b.re*b.im) + z.im*(-2*b.im^2) := by
    change (z * _).im = _
    rw [Complex.mul_im,ki,kr]
  change a = z + (w*conj w)*(v-conj v) at e
  rw [wr] at e
  constructor
  · rw [e]
    simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.conj_re,Cre,Cim,
      sub_self,mul_zero,zero_mul,sub_zero,add_zero]
  · rw [e]
    simp only [Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.conj_im,Cre,Cim,zero_mul,
      add_zero,vi,phi]
    ring

/-- The matrix equation forces its prospective solution to obey the scalar equation. -/
theorem eq_height {t : ℝ} (Y : U 2)
    (e : A t = Y * ((B t)⁻¹ * Y * B t) * Y⁻¹) :
    s (u t)*h t = phi (c (u t)) (s (u t/2)) (c (u t/2)) (Y.val 0 0).im := by
  have hdA : detU (A t) = 1 := by
    change (pair (az t) (aw t)).det = 1
    rw [pair_det]
    exact azw_unit t
  have hd : detU Y = 1 := by
    rw [e,det_conj] at hdA
    have dc := det_conj (B t)⁻¹ Y
    rw [inv_inv] at dc
    rwa [dc] at hdA
  have m := shape hd
  have zn := hd
  change Y.val.det = 1 at zn
  rw [m,pair_det] at zn
  have bn : bz t*conj (bz t)=1 := by simpa using bz_unit t
  have me := congrArg (fun x : U 2 => x.val) e
  simp only [Matrix.UnitaryGroup.mul_val,Matrix.UnitaryGroup.inv_val] at me
  change pair (az t) (aw t) =
    Y.val * (star (pair (bz t) 0) * Y.val * pair (bz t) 0) * star Y.val at me
  rw [m] at me
  have ce := congrArg (fun T : M => T 0 0) me
  change az t = _ at ce
  rw [entry_formula zn bn] at ce
  obtain ⟨re,im⟩ := scalar_entry zn bn ce
  change c (u t) = _ at re
  change s (u t)*h t = phi _ _ _ _ at im
  rwa [←re] at im

theorem smooth_u : ContDiff ℝ ⊤ u := by unfold u; fun_prop
theorem smooth_c : ContDiff ℝ ⊤ c := by
  unfold c; fun_prop (disch := intro x; positivity)
theorem smooth_s : ContDiff ℝ ⊤ s := by
  unfold s; fun_prop (disch := intro x; positivity)
theorem smooth_H : ContDiff ℝ ⊤ H := by unfold H; fun_prop
theorem smooth_h : ContDiff ℝ ⊤ h := by
  unfold h; exact ContDiff.div (by fun_prop) smooth_H (fun x => (Hpos x).ne')
theorem smooth_l : ContDiff ℝ ⊤ l := by
  unfold l; exact ContDiff.div (by fun_prop) smooth_H (fun x => (Hpos x).ne')
theorem smooth_conj : ContDiff ℝ ⊤ (starRingEnd ℂ) :=
  Complex.conjCLE.contDiff

theorem smooth_az : ContDiff ℝ ⊤ az := by
  unfold az
  simp_rw [Cexpr]
  exact (coe_smooth.comp (smooth_c.comp smooth_u)).add
    ((coe_smooth.comp ((smooth_s.comp smooth_u).mul smooth_h)).mul contDiff_const)

theorem smooth_aw : ContDiff ℝ ⊤ aw := by
  unfold aw
  simp_rw [Cexpr]
  simp only [Complex.ofReal_zero,zero_mul,add_zero]
  exact coe_smooth.comp ((smooth_s.comp smooth_u).mul smooth_l)

theorem smooth_bz : ContDiff ℝ ⊤ bz := by
  unfold bz
  simp_rw [Cexpr]
  exact (coe_smooth.comp (smooth_c.comp (smooth_u.div_const 2))).add
    ((coe_smooth.comp (smooth_s.comp (smooth_u.div_const 2))).mul contDiff_const)

theorem smooth_Ainv : SmoothPath (fun t => (A t)⁻¹) := by
  apply ContDiff.contDiffOn
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ⊤ (fun t => star (pair (az t) (aw t)) i j)
  rw [show (fun t => star (pair (az t) (aw t)) i j) =
    (fun t => pair (conj (az t)) (-(aw t)) i j) by funext t; rw [pair_star]]
  fin_cases i <;> fin_cases j <;> simp [pair] <;> first
    | exact smooth_conj.comp smooth_az
    | exact smooth_aw.neg
    | exact smooth_conj.comp smooth_aw
    | exact smooth_az

theorem smooth_B : SmoothPath B := by
  apply ContDiff.contDiffOn
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ⊤ (fun t => pair (bz t) 0 i j)
  fin_cases i <;> fin_cases j <;> simp [pair] <;> first
    | exact smooth_bz
    | exact smooth_conj.comp smooth_bz
    | exact contDiff_const

@[simp] theorem Aone : A 1 = 1 := by
  apply Subtype.ext
  change pair (az 1) (aw 1) = 1
  norm_num [az,aw,Cexpr,u,c,s]
@[simp] theorem Bone : B 1 = 1 := by
  apply Subtype.ext
  change pair (bz 1) 0 = 1
  norm_num [bz,Cexpr,u,c,s]

end AnalyticWord

open AnalyticWord OMA.S_mo_64133 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64133.main) := by
  intro lifting
  let γ : Fin 2 → ℝ → U 2 := ![fun t => (A t)⁻¹,B]
  let d : Fin 2 → ℤ := ![2,-1]
  obtain ⟨v,hv,heq⟩ := lifting 2 2 d (by norm_num [d,Fin.sum_univ_two])
    (fun i => γ i 0) γ (fun _ => rfl) (by intro i; fin_cases i <;> simp [γ])
    (by intro i; fin_cases i; exact smooth_Ainv; exact smooth_B)
  let Y : ℝ → U 2 := fun t => v t * B t
  apply no_height (fun t => ((Y t).val 0 0).im)
  · have vc : ContinuousOn (fun t => (v t).val) (Icc 0 1) :=
      continuous_subtype_val.comp_continuousOn hv
    have bc : ContinuousOn (fun t => (B t).val) (Icc 0 1) := smooth_B.continuousOn
    exact Complex.continuous_im.comp_continuousOn ((continuous_apply_apply 0 0).comp_continuousOn (vc.mul bc))
  · intro t ht
    apply eq_height (Y t)
    have e : (A t)⁻¹ * v t^2 * (B t * (v t)⁻¹) = 1 := by
      simpa [d,γ,wordMap,List.ofFn_succ] using heq t ht
    calc A t = A t * ((A t)⁻¹ * v t^2 * (B t * (v t)⁻¹)) := by rw [e,mul_one]
         _ = _ := by dsimp [Y]; rw [pow_two]; group
