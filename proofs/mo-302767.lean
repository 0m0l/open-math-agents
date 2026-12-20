import OMAStatements.S_mo_302767
open OMA.S_mo_302767 Real Set
open scoped ContDiff
noncomputable section
namespace OMA_Helpers
def V (a b c d : ℝ) : E := WithLp.toLp 2 ![a,b,c,d]
@[simp] theorem V0 (a b c d : ℝ) : V a b c d 0 = a := rfl
@[simp] theorem V1 (a b c d : ℝ) : V a b c d 1 = b := rfl
@[simp] theorem V2 (a b c d : ℝ) : V a b c d 2 = c := rfl
@[simp] theorem V3 (a b c d : ℝ) : V a b c d 3 = d := rfl
theorem vnorm (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Real.norm_eq_abs]

def F (s : ℝ) (x : E) := s * (x 1 * x 2 - x 0 * x 3)
def B (x : E) := 2 * (x 0 * x 2 + x 1 * x 3)
def D (x : E) := x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2
def G (s : ℝ) (x : E) := s * (B x * D x)
def J (x : E) := V (-x 1) (x 0) (-x 3) (x 2)

theorem ip (x y : E) : inner ℝ x y =
    x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,Fin.sum_univ_four]
  ring

theorem projd (x y : E) (i : Fin 4) :
    fderiv ℝ (fun z : E => z i) x y = y i :=
  DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x) |>.fderiv) y

set_option maxHeartbeats 1000000 in
theorem gradF (s : ℝ) (x : E) :
    gradient (F s) x = s • V (-x 3) (x 2) (x 1) (-x 0) := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,ip]
  unfold F
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_sub, projd]
  ring

set_option maxHeartbeats 1000000 in
theorem gradG (s : ℝ) (x : E) :
    gradient (G s) x = (2*s) •
      (D x • V (x 2) (x 3) (x 0) (x 1) + B x • V (x 0) (x 1) (-x 2) (-x 3)) := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,ip]
  unfold G B D
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_sub, fderiv_fun_add, fderiv_fun_pow, projd]
  ring

theorem det4 (x y z w : E) :
  Matrix.det (fun i j : Fin 4 => ![x,y,z,w] i j) =
    x 0 * (y 1*(z 2*w 3-z 3*w 2)-y 2*(z 1*w 3-z 3*w 1)+y 3*(z 1*w 2-z 2*w 1))
   -x 1 * (y 0*(z 2*w 3-z 3*w 2)-y 2*(z 0*w 3-z 3*w 0)+y 3*(z 0*w 2-z 2*w 0))
   +x 2 * (y 0*(z 1*w 3-z 3*w 1)-y 1*(z 0*w 3-z 3*w 0)+y 3*(z 0*w 1-z 1*w 0))
   -x 3 * (y 0*(z 1*w 2-z 2*w 1)-y 1*(z 0*w 2-z 2*w 0)+y 2*(z 0*w 1-z 1*w 0)) := by
  erw [Matrix.det_succ_row_zero (n := 3)]
  simp [Fin.sum_univ_four, Matrix.det_fin_three]
  ring!

def c := √(1/2 : ℝ)
theorem csq : c ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
def a : Fin 4 → ℝ := ![1,0,c,c]
def b : Fin 4 → ℝ := ![0,1,c,-c]
def d : Fin 4 → ℝ := ![1,-1,0,0]
def e : Fin 4 → ℝ := ![0,0,1,-1]
def k : Fin 4 → ℝ := ![2*π,2*π,-(2*π),-(2*π)]
theorem coeff (i : Fin 4) :
    a i ^ 2 + b i ^ 2 = 1 ∧ a i ^ 2 - b i ^ 2 = d i ∧ 2*a i*b i = e i := by
  fin_cases i <;> norm_num [a,b,d,e,csq] <;> nlinarith [csq]
theorem kn (i : Fin 4) : k i ≠ 0 := by
  fin_cases i <;> simp [k,pi_ne_zero]
def P (i : Fin 4) (u v : ℝ) := V (a i*u) (a i*v) (b i*u) (b i*v)
def L (i : Fin 4) (t : ℝ) := P i (cos (k i*t)) (sin (k i*t))

theorem vals (i : Fin 4) (t s : ℝ) : ‖L i t‖ = 1 ∧ F s (L i t) = 0 ∧
    D (L i t) = d i ∧ B (L i t) = e i ∧ G s (L i t) = 0 := by
  obtain ⟨h,h',h''⟩ := coeff i
  have tr := sin_sq_add_cos_sq (k i*t)
  have dn : D (L i t) = d i := by
    rw [← h']
    simp [D,L,P]
    linear_combination (a i ^ 2 - b i ^ 2) * tr
  have bn : B (L i t) = e i := by
    rw [← h'']
    simp [B,L,P]
    linear_combination 2*a i*b i * tr
  refine ⟨?_,by simp only [F,L,P,V0,V1,V2,V3]; ring,dn,bn,?_⟩
  · have hn : ‖L i t‖^2 = 1 := by
      rw [vnorm]
      simp [L,P]
      linear_combination (a i ^ 2 + b i ^ 2) * tr + h
    nlinarith [norm_nonneg (L i t)]
  · rw [G,bn,dn]
    fin_cases i <;> simp [e,d]

theorem smoothL (i) : ContDiff ℝ ∞ (L i) := by
  apply (contDiff_piLp 2).mpr
  intro j
  fin_cases j <;> simp [L,P] <;> fun_prop

theorem vel (i t) : deriv (L i) t = k i • J (L i t) := by
  have h := (hasDerivAt_id' t).const_mul (k i)
  ext j
  have p := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    (((smoothL i).differentiable (by simp) t).hasDerivAt)
  change HasDerivAt (fun r => L i r j) (deriv (L i) t j) t at p
  fin_cases j
  · simpa [L,P,J,mul_comm,mul_left_comm,mul_assoc] using p.unique (h.cos.const_mul (a i))
  · simpa [L,P,J,mul_comm,mul_left_comm,mul_assoc] using p.unique (h.sin.const_mul (a i))
  · simpa [L,P,J,mul_comm,mul_left_comm,mul_assoc] using p.unique (h.cos.const_mul (b i))
  · simpa [L,P,J,mul_comm,mul_left_comm,mul_assoc] using p.unique (h.sin.const_mul (b i))

set_option maxHeartbeats 1500000 in
theorem orient (s : ℝ) (hs : s^2=1) (i t) :
    positiveBoundary (F s) (G s) (L i t) (deriv (L i) t) := by
  unfold positiveBoundary
  rw [vel,gradF,gradG]
  erw [det4]
  obtain ⟨hn,_,hd,hb,_⟩ := vals i t s
  suffices ∀ x : E, x = L i t →
      Matrix.det (fun l j : Fin 4 => ![x,gradient (F s) x,gradient (G s) x,k i • J x] l j) =
        2*s^2*k i*‖x‖^2*(D x^2-B x^2) by
    have h := this _ rfl
    rw [gradF,gradG] at h
    erw [det4] at h
    rw [h,hn,hd,hb,hs]
    fin_cases i <;> norm_num [d,e,k] <;> linarith [pi_pos]
  intro x _
  rw [gradF,gradG,vnorm]
  erw [det4]
  simp [J,B,D]
  ring

theorem circle (u v : ℝ) (h : u^2+v^2=1) (i : Fin 4) :
    P i u v ∈ range (L i) := by
  let z : ℂ := ⟨u,v⟩
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(u*u+v*v) = 1
    rw [←sq,←sq,h,sqrt_one]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  refine ⟨z.arg / k i, ?_⟩
  rw [L,mul_div_cancel₀ _ (kn i),Complex.cos_arg hz,Complex.sin_arg,hn,div_one,div_one]

theorem link : IsLink L := by
  refine ⟨smoothL,fun i t => ⟨(vals i t 1).1,?_⟩,?_⟩
  · intro h
    have H := orient 1 (by norm_num) i t
    unfold positiveBoundary at H
    rw [h] at H
    erw [det4] at H
    simp at H
  intro i j r t
  constructor
  · intro h
    have hd := (vals i r 1).2.2.1.symm.trans ((congrArg D h).trans (vals j t 1).2.2.1)
    have hb := (vals i r 1).2.2.2.1.symm.trans ((congrArg B h).trans (vals j t 1).2.2.2.1)
    have ij : i = j := by fin_cases i <;> fin_cases j <;> norm_num [d,e] at *
    subst j
    have aux (u v w z : ℝ) (hh : P i u v = P i w z) : u=w ∧ v=z := by
      have hh' (l : Fin 4) := congrArg (fun x : E => x l) hh
      by_cases ha : a i = 0
      · have hb : b i ≠ 0 := by have := (coeff i).1; grind
        exact ⟨mul_left_cancel₀ hb (hh' 2),mul_left_cancel₀ hb (hh' 3)⟩
      exact ⟨mul_left_cancel₀ ha (hh' 0),mul_left_cancel₀ ha (hh' 1)⟩
    obtain ⟨hc,hs⟩ := aux _ _ _ _ h
    have he : cos (k i*r-k i*t) = 1 := by
      rw [cos_sub,hc,hs]
      nlinarith [sin_sq_add_cos_sq (k i*t)]
    obtain ⟨n,hn⟩ := (cos_eq_one_iff _).mp he
    refine ⟨rfl,?_⟩
    have hk : k i = 2*π ∨ k i = -(2*π) := by fin_cases i <;> simp [k]
    rcases hk with hk|hk
    · exact ⟨n,mul_left_cancel₀ (kn i) (by rw [hk] at hn ⊢; linarith)⟩
    · exact ⟨-n,mul_left_cancel₀ (kn i) (by rw [hk] at hn ⊢; push_cast; linarith)⟩
  · rintro ⟨rfl,n,hn⟩
    have hk : k i = 2*π ∨ k i = -(2*π) := by fin_cases i <;> simp [k]
    obtain ⟨m,hm⟩ : ∃ m : ℤ, k i*r=k i*t+m*(2*π) := by
      rcases hk with hk|hk
      · exact ⟨n,by rw [hk, sub_eq_iff_eq_add.mp hn]; ring⟩
      · exact ⟨-n,by rw [hk, sub_eq_iff_eq_add.mp hn]; push_cast; ring⟩
    simp [L,hm,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

theorem torus {s : ℝ} (hs : s^2=1) {x : E} (hx : ‖x‖ = 1) (hf : F s x = 0) :
    D x^2+B x^2=1 := by
  have hn := vnorm x
  rw [hx] at hn
  have h := (mul_eq_zero.mp hf).resolve_left (show s ≠ 0 by grind)
  unfold D B
  linear_combination -(1+(x 0^2+x 1^2+x 2^2+x 3^2))*hn - 4*(x 1*x 2-x 0*x 3)*h

theorem boundary (s : ℝ) (hs : s^2=1) :
    {x ∈ surface (F s) (G s) | G s x = 0} = ⋃ i, range (L i) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨hx,hf,_⟩,hg⟩
    have H := torus hs hx hf
    have h := (mul_eq_zero.mp hg).resolve_left (show s ≠ 0 by grind)
    obtain ⟨i,hd,hb⟩ : ∃ i, D x = d i ∧ B x = e i := by
      rcases mul_eq_zero.mp h with h|h
      · rw [h] at H
        rcases sq_eq_one_iff.mp (show D x^2 = 1 by linarith) with hh|hh
        · exact ⟨0,hh,h⟩
        · exact ⟨1,hh,h⟩
      · rw [h] at H
        rcases sq_eq_one_iff.mp (show B x^2 = 1 by linarith) with hh|hh
        · exact ⟨2,h,hh⟩
        · exact ⟨3,h,hh⟩
    obtain ⟨ha,hd',hb'⟩ := coeff i
    rw [← hd',D] at hd
    rw [← hb',B] at hb
    have hn := vnorm x
    rw [hx] at hn
    have h0 : x 0^2+x 1^2=a i^2 := by linarith
    have h1 : x 2^2+x 3^2=b i^2 := by linarith
    have h2 : (b i*x 0-a i*x 2)^2+(b i*x 1-a i*x 3)^2=0 := by
      linear_combination b i^2*h0 + a i^2*h1 - a i*b i*hb
    have hu : b i*x 0-a i*x 2=0 := by nlinarith [sq_nonneg (b i*x 1-a i*x 3)]
    have hv : b i*x 1-a i*x 3=0 := by nlinarith [sq_nonneg (b i*x 0-a i*x 2)]
    let u := a i*x 0+b i*x 2
    let v := a i*x 1+b i*x 3
    have he : x = P i u v := by
      ext j
      fin_cases j <;> simp [P,u,v]
      · linear_combination -x 0*ha + b i*hu
      · linear_combination -x 1*ha + b i*hv
      · linear_combination -x 2*ha - a i*hu
      · linear_combination -x 3*ha - a i*hv
    refine ⟨i,he.symm ▸ circle u v ?_ i⟩
    rw [he] at hn
    simp [P] at hn
    linear_combination -hn - (u^2+v^2)*ha
  · rintro ⟨i,t,rfl⟩
    obtain ⟨h,h',_,_,h''⟩ := vals i t s
    exact ⟨⟨h,h',h''.le⟩,h''⟩

theorem reach {S : Set E} {C : ℝ → E} (hc : Continuous C) (h : ∀ t, C t ∈ S)
    (t : ℝ) : C t ∈ connectedComponentIn S (C 0) :=
  (isPreconnected_range hc).subset_connectedComponentIn (mem_range_self 0)
    (range_subset_iff.mpr h) (mem_range_self t)

def R (x : E) (t : ℝ) :=
  V (cos t*x 0-sin t*x 2) (cos t*x 1-sin t*x 3)
    (sin t*x 0+cos t*x 2) (sin t*x 1+cos t*x 3)

theorem rot (x : E) (s : ℝ) : G s (R x (π/4)) = -G s x := by
  have hh : (√2/2 : ℝ)^2=1/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h : B (R x (π/4)) = D x := by
    simp [B,D,R,cos_pi_div_four,sin_pi_div_four]
    linear_combination 2*(x 0^2+x 1^2-x 2^2-x 3^2)*hh
  have h' : D (R x (π/4)) = -B x := by
    simp [B,D,R,cos_pi_div_four,sin_pi_div_four]
    linear_combination -4*(x 0*x 2+x 1*x 3)*hh
  rw [G,G,h,h']
  ring

theorem hits (s : ℝ) (hs : s^2=1) (x : E) (hx : x ∈ surface (F s) (G s)) :
    ∃ i, L i 0 ∈ connectedComponentIn (surface (F s) (G s)) x := by
  obtain ⟨hn,hf,hg⟩ := hx
  have hr : Continuous (R x) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hz : R x 0 = x := by
    ext i
    fin_cases i <;> simp [R]
  let q := fun t => G s (R x t)
  have cq : Continuous q := by unfold q G B D; fun_prop
  have qz : q 0 ≤ 0 := by simpa [q,hz] using hg
  have qe : 0 ≤ q (π/4) := by simpa [q,rot] using hg
  have hpi : 0 ≤ π/4 := by positivity
  obtain ⟨r,hr0,hr1⟩ := intermediate_value_Icc hpi cq.continuousOn ⟨qz,qe⟩
  obtain ⟨t,⟨ht,hqt⟩,hmin⟩ := (isCompact_Icc.inter_right
    (isClosed_eq cq (continuous_const (y := 0)))).exists_isLeast
      (show (Icc 0 (π/4) ∩ {t | q t = 0}).Nonempty from ⟨r,hr0,hr1⟩)
  have sub : R x '' Icc 0 t ⊆ surface (F s) (G s) := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,?_,?_⟩
    · have h : ‖R x u‖^2 = ‖x‖^2 := by
        rw [vnorm,vnorm]
        simp [R]
        linear_combination (x 0^2+x 1^2+x 2^2+x 3^2)*sin_sq_add_cos_sq u
      nlinarith [norm_nonneg (R x u)]
    · simp only [F,R,V0,V1,V2,V3] at hf ⊢
      linear_combination (cos u^2+sin u^2)*hf
    · change q u ≤ 0
      by_contra! h
      obtain ⟨v,hv,hqv⟩ := intermediate_value_Icc hu.1 cq.continuousOn ⟨qz,h.le⟩
      have htv : t ≤ v := hmin ⟨⟨hv.1,hv.2.trans (hu.2.trans ht.2)⟩,hqv⟩
      exact h.ne' ((le_antisymm (hu.2.trans htv) hv.2) ▸ hqv)
  have ht' : R x t ∈ R x '' Icc 0 t := ⟨t,right_mem_Icc.mpr ht.1,rfl⟩
  have hm := (isPreconnected_Icc.image _ hr.continuousOn).subset_connectedComponentIn
    ⟨0,left_mem_Icc.mpr ht.1,hz⟩ sub ht'
  have hb : R x t ∈ {y ∈ surface (F s) (G s) | G s y = 0} := ⟨sub ht',hqt⟩
  rw [boundary s hs,mem_iUnion] at hb
  obtain ⟨i,w,hw⟩ := hb
  have hL : ∀ v, L i v ∈ surface (F s) (G s) := by
    intro v
    obtain ⟨h,h',_,_,h''⟩ := vals i v s
    exact ⟨h,h',h''.le⟩
  rw [← hw] at hm
  refine ⟨i,?_⟩
  rw [connectedComponentIn_eq hm,← connectedComponentIn_eq (reach (smoothL i).continuous hL w)]
  exact mem_connectedComponentIn (hL 0)

theorem model (s : ℝ) (hs : s^2=1) : Seifert L (F s) (G s) := by
  refine ⟨by unfold F; fun_prop,by unfold G B D; fun_prop,?_,boundary s hs,orient s hs,hits s hs⟩
  rintro x ⟨hn,hf,_⟩
  have hn' := vnorm x
  rw [hn] at hn'
  have hg : inner ℝ (gradient (F s) x) (gradient (F s) x) = 1 := by
    rw [gradF,ip]
    simp
    linear_combination (x 0^2+x 1^2+x 2^2+x 3^2)*hs - hn'
  have ho : inner ℝ (gradient (F s) x) x = 0 := by
    rw [gradF,ip]
    simp
    unfold F at hf
    linear_combination 2*hf
  rw [linearIndependent_fin2]
  change gradient (F s) x ≠ 0 ∧ ∀ r : ℝ, r • gradient (F s) x ≠ x
  constructor
  · intro h
    simp [h] at hg
  · intro r h
    have H := congrArg (fun y => inner ℝ y x) h
    simp [real_inner_smul_left,ho,hn] at H

theorem sep (s : ℝ) (hs : s^2=1) (i : Fin 4)
    (h : samePart L (F s) (G s) 0 i) : 0 < d i - s * e i := by
  let q := fun x => D x - s * B x
  have hc : Continuous q := by unfold q D B; fun_prop
  have hv (j : Fin 4) : q (L j 0) = d j - s * e j := by
    obtain ⟨_,_,hd,hb,_⟩ := vals j 0 s
    simp [q,hd,hb]
  by_contra! hle
  rw [← hv] at hle
  have hz : 0 ≤ q (L 0 0) := by simp [hv,d,e]
  unfold samePart at h
  have ha : L 0 0 ∈ surface (F s) (G s) := by
    obtain ⟨hn,hf,_,_,hg⟩ := vals 0 0 s
    exact ⟨hn,hf,hg.le⟩
  obtain ⟨x,hx,hq⟩ := isPreconnected_connectedComponentIn.intermediate_value h
    (mem_connectedComponentIn ha) hc.continuousOn ⟨hle,hz⟩
  obtain ⟨hn,hf,hg⟩ := connectedComponentIn_subset _ _ hx
  have hh := torus hs hn hf
  unfold q at hq
  unfold G at hg
  have hq' := sub_eq_zero.mp hq
  rw [hq',mul_pow,hs] at hh
  rw [hq'] at hg
  have hsq : s^2 * B x^2 = B x^2 := by rw [hs,one_mul]
  nlinarith

theorem dichotomy {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hn : ∀ x, a x ≠ 0) (he : ∀ x, a x ^ 2 = b x ^ 2) :
    (∀ x, a x = b x) ∨ ∀ x, a x = -b x := by
  by_contra! h
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    _ _ (isClosed_eq ha hb) (isClosed_eq ha hb.neg)
    (fun t _ => sq_eq_sq_iff_eq_or_eq_neg.mp (he t))
    ⟨y,mem_univ _,(sq_eq_sq_iff_eq_or_eq_neg.mp (he y)).resolve_right hy⟩
    ⟨x,mem_univ _,(sq_eq_sq_iff_eq_or_eq_neg.mp (he x)).resolve_left hx⟩
  change a z = b z at hz
  change a z = -b z at hz'
  exact hn z (by linear_combination (hz + hz') / 2)

theorem polarObstruction (F : ℝ × ℝ → ℂ) (hc : Continuous F)
    (hn : ∀ p, F p ≠ 0)
    (hp : ∀ r t, F (r,t + π + π) = F (r,t))
    (ho : ∀ t, F (0,t + π) = -F (0,t))
    (hb : ∀ t, (F (1,t)).im = 0 → 0 < (F (1,t)).re) : False := by
  have hs : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    let := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨u,hu,he⟩ := Complex.exists_continuousOn_pow_eq hs isOpen_univ
    hc.continuousOn (by rintro ⟨x,_,hx⟩; exact hn x hx) (show (2 : ℕ) ≠ 0 by decide)
  rw [continuousOn_univ] at hu
  have un (p) : u p ≠ 0 := fun h => hn p (by rw [← he,h]; norm_num)
  have periodic : ∀ p : ℝ × ℝ, u (p.1,p.2 + π + π) = u p := by
    refine (dichotomy (a := fun p : ℝ × ℝ => u (p.1,p.2 + π + π))
      (by fun_prop) hu (fun _ => un _) (fun p => by simp only [he,hp])).resolve_right ?_
    intro h
    let v := fun t : ℝ => (u (1,t)).re
    have vn (t) : v t ≠ 0 := by
      intro hz
      change (u (1,t)).re = 0 at hz
      have hh := hb t
      rw [← he, pow_two, Complex.mul_im, Complex.mul_re,hz] at hh
      nlinarith [hh (by ring), sq_nonneg (u (1,t)).im]
    have hv : Continuous v := by unfold v; fun_prop
    have hv' : v (0 + π + π) = -v 0 := by
      unfold v
      rw [show u (1,0 + π + π) = -u (1,0) from h (1,0), Complex.neg_re]
    have hz : (0 : ℝ) ∈ v '' univ := by
      rcases le_total (v 0) 0 with h0|h0
      · exact isPreconnected_univ.intermediate_value (mem_univ 0)
          (mem_univ (0 + π + π)) hv.continuousOn ⟨h0,by linarith⟩
      · exact isPreconnected_univ.intermediate_value (mem_univ (0 + π + π))
          (mem_univ 0) hv.continuousOn ⟨by linarith,h0⟩
    obtain ⟨t,_,ht⟩ := hz
    exact vn t ht
  have h := dichotomy (a := fun t : ℝ => u (0,t+π)) (b := fun t => Complex.I * u (0,t))
    (by fun_prop) (by fun_prop) (fun _ => un _) (by
      intro t
      rw [mul_pow,Complex.I_sq,he,he,ho,neg_one_mul])
  have e : u (0,0+π+π) = -u (0,0) := by
    rcases h with h|h <;> rw [h,h] <;> linear_combination u (0,0) * Complex.I_sq
  rw [show u (0,0+π+π) = u (0,0) from periodic (0,0)] at e
  exact un _ (by linear_combination e / 2)

def A := V 1 0 0 0
def W (r t : ℝ) := V (-2*r/(1+r^2)) 0 (2*cos t/(1+r^2)) (2*sin t/(1+r^2))
theorem diskNorm (r t : ℝ) : ‖A + r • W r t‖ = 1 := by
  have h := vnorm (A + r • W r t)
  have h' : ‖A + r • W r t‖ ^ 2 = 1 := by
    rw [h]
    simp [A,W]
    field_simp
    linear_combination 4*r^2 * sin_sq_add_cos_sq t
  nlinarith [norm_nonneg (A + r • W r t)]
theorem diskOff (r t : ℝ) (hr : 0 < r) :
    ¬ ((A + r • W r t) 2 = 0 ∧ (A + r • W r t) 3 = 0) := by
  have hd : 1 + r^2 ≠ 0 := by positivity
  simp [A,W,hr.ne',div_eq_zero_iff,hd]
  intro h h'
  nlinarith [sin_sq_add_cos_sq t]
theorem diskEdge (t : ℝ) : A + (1:ℝ) • W 1 t = V 0 0 (cos t) (sin t) := by
  ext i
  fin_cases i <;> norm_num [A,W,V,Fin.reduceFinMk]
theorem contW : Continuous (fun p : ℝ × ℝ => W p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop (disch := intro; positivity)

theorem blowup (H : E → ℂ) (hc : Continuous H) (a : E) (hz : H a = 0)
    (hd : DifferentiableAt ℝ H a) :
    ∃ B : ℝ × E → ℂ, Continuous B ∧
      (∀ v, B (0,v) = fderiv ℝ H a v) ∧
      (∀ r : ℝ, 0 < r → ∀ v, r • B (r,v) = H (a + r • v)) := by
  let D := fderiv ℝ H a
  let R := fun x => ‖x - a‖⁻¹ • (H x - H a - D (x - a))
  have ra : R a = 0 := by simp [R]
  have cr : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h : x = a
    · subst x
      rw [ContinuousAt, ra, tendsto_zero_iff_norm_tendsto_zero]
      simpa only [R,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm] using
        hasFDerivAt_iff_tendsto.mp hd.hasFDerivAt
    · have h' : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
      unfold R
      fun_prop (disch := assumption)
  refine ⟨fun p => D p.2 + ‖p.2‖ • R (a + p.1 • p.2), by fun_prop,
    fun v => by simp [ra,D], ?_⟩
  intro r hr v
  by_cases hv : v = 0
  · simp [hv,hz]
  simp only [R,add_sub_cancel_left,hz,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    map_smul,smul_add,smul_smul]
  rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hr.ne' (norm_ne_zero_iff.mpr hv)),one_smul]
  abel

theorem diskObstruction (H : E → ℂ) (hc : Continuous H) (hz : H A = 0)
    (hd : DifferentiableAt ℝ H A)
    (hn : ∀ x, ‖x‖ = 1 → H x = 0 → x 2 = 0 ∧ x 3 = 0)
    (hp : ∀ t, 0 < (H (V 0 0 (cos t) (sin t))).re)
    (ht : ∀ t, fderiv ℝ H A (W 0 t) ≠ 0) : False := by
  obtain ⟨B,hb,bz,be⟩ := blowup H hc A hz hd
  let F := fun p : ℝ × ℝ => B (|p.1|,W |p.1| p.2)
  apply polarObstruction F
  · exact hb.comp (continuous_fst.abs.prodMk
      (contW.comp (continuous_fst.abs.prodMk continuous_snd)))
  · rintro ⟨r,t⟩
    change B (|r|,W |r| t) ≠ 0
    by_cases h : r = 0
    · rw [h,abs_zero,bz]
      exact ht t
    intro he
    have e := be _ (abs_pos.mpr h) (W |r| t)
    rw [he,smul_zero] at e
    exact diskOff _ _ (abs_pos.mpr h) (hn _ (diskNorm _ _) e.symm)
  · intro r t
    simp [F,W,cos_add_pi,sin_add_pi]
  · intro t
    have h : W 0 (t + π) = - W 0 t := by
      ext i
      fin_cases i <;> simp [W,V,Fin.reduceFinMk,cos_add_pi,sin_add_pi]
    simp [F,h,bz]
  · intro t _
    have e := be 1 one_pos (W 1 t)
    rw [one_smul,diskEdge] at e
    simpa [F,e] using hp t

theorem origin : L 0 0 = A := by simp [L,P,a,b,A]

theorem cutoff {f g : E → ℝ} (h : Seifert L f g)
    (hi : ∀ i, samePart L f g 0 i → i = 0) :
    ∃ u : E → ℝ, Continuous u ∧ u A = 0 ∧ f A = 0 ∧ g A = 0 ∧
      (∀ t, u (V 0 0 (cos t) (sin t)) = 1) ∧
      ∀ x ∈ surface f g, u x ≠ 1 → u x = 0 ∧ (g x = 0 → x 2 = 0 ∧ x 3 = 0) := by
  obtain ⟨cf,cg,_,hb,_,hm⟩ := h
  let S := surface f g
  let C := fun i => connectedComponentIn S (L i 0)
  have bd (i t) : L i t ∈ S ∧ g (L i t) = 0 := by
    change L i t ∈ {x ∈ surface f g | g x = 0}
    rw [hb]
    exact mem_iUnion.mpr ⟨i,mem_range_self t⟩
  have hc (i t) : L i t ∈ C i := reach (smoothL i).continuous (fun r => (bd i r).1) t
  have cl : IsClosed S :=
    (isClosed_eq continuous_norm continuous_const).inter
      ((isClosed_eq cf.continuous continuous_const).inter (isClosed_le cg.continuous continuous_const))
  have cc (i) : IsClosed (C i) := by
    unfold C
    rw [connectedComponentIn_eq_image (bd i 0).1]
    exact cl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  let T := ⋃ i : {j : Fin 4 // j ≠ 0}, C i
  have ct : IsClosed T := isClosed_iUnion_of_finite fun i => cc _
  have unique (x) (hx : x ∈ C 0) (i) (hy : x ∈ C i) : i = 0 := by
    apply hi
    change L i 0 ∈ C 0
    have eq : C 0 = C i := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm
    rw [eq]
    exact hc i 0
  have dis : Disjoint (C 0) T := by
    apply disjoint_left.mpr
    intro x hx ht
    obtain ⟨i,hy⟩ := mem_iUnion.mp ht
    exact i.property (unique x hx i hy)
  obtain ⟨u,hu,hv,_⟩ := exists_continuous_zero_one_of_isClosed (cc 0) ct dis
  have ha := bd 0 0
  rw [origin] at ha
  refine ⟨u,u.continuous,by rw [← origin]; exact hu (hc 0 0),ha.1.2.1,ha.2,?_,?_⟩
  · intro t
    obtain ⟨r,hr⟩ := circle (cos t) (sin t) (cos_sq_add_sin_sq t) 1
    apply hv
    refine mem_iUnion.mpr ⟨⟨1,by decide⟩,?_⟩
    simpa [hr,P,a,b] using hc 1 r
  · intro x hx hu1
    obtain ⟨i,hi'⟩ := hm x hx
    have hxi : x ∈ C i := by
      unfold C S
      rw [← connectedComponentIn_eq hi']
      exact mem_connectedComponentIn hx
    have iz : i = 0 := by
      by_contra hn
      exact hu1 (hv (mem_iUnion.mpr ⟨⟨i,hn⟩,hxi⟩))
    subst i
    refine ⟨hu hxi,fun hg => ?_⟩
    have hx' : x ∈ {x ∈ surface f g | g x = 0} := ⟨hx,hg⟩
    rw [hb,mem_iUnion] at hx'
    obtain ⟨j,t,rfl⟩ := hx'
    have jz := unique _ hxi j (hc j t)
    simp [jz,L,P,b]

theorem transv {f g : E → ℝ} (h : Seifert L f g) (t : ℝ)
    (hf : fderiv ℝ f A (W 0 t) = 0) (hg : fderiv ℝ g A (W 0 t) = 0) : False := by
  have hp := h.2.2.2.2.1 0 0
  rw [vel,origin] at hp
  unfold positiveBoundary at hp
  erw [det4] at hp
  simp [J,A,k] at hp
  rw [← inner_gradient_left,ip] at hf hg
  simp [W,A] at hf hg
  let y := gradient f A
  let z := gradient g A
  have hdet : y 2*z 3 - y 3*z 2 ≠ 0 := by
    intro he
    unfold y z A at he
    linarith [congrArg (fun r => r * (2*π)) he]
  have hc : (y 2*z 3-y 3*z 2) * cos t = 0 := by
    unfold y z A
    linear_combination (gradient g (V 1 0 0 0) 3 * hf - gradient f (V 1 0 0 0) 3 * hg) / 2
  have hs : (y 2*z 3-y 3*z 2) * sin t = 0 := by
    unfold y z A
    linear_combination (gradient f (V 1 0 0 0) 2 * hg - gradient g (V 1 0 0 0) 2 * hf) / 2
  have H := sin_sq_add_cos_sq t
  rw [(mul_eq_zero.mp hc).resolve_left hdet,(mul_eq_zero.mp hs).resolve_left hdet] at H
  norm_num at H

theorem impossible {f g : E → ℝ} (h : Seifert L f g)
    (hi : ∀ i, samePart L f g 0 i → i = 0) : False := by
  obtain ⟨u,cu,ua,fa,ga,ue,ht⟩ := cutoff h hi
  have cf := h.1.continuous
  have cg := h.2.1.continuous
  let H := fun x => (max (g x) (2*u x-1) : ℝ) + (f x : ℂ)*Complex.I
  let K := fun x => (g x : ℂ) + (f x : ℂ)*Complex.I
  have eq : H =ᶠ[nhds A] K := by
    have Hlt : 2*u A-1 < g A := by rw [ua,ga]; norm_num
    filter_upwards [((isOpen_lt (show Continuous (fun x => 2*u x-1) by fun_prop) cg).mem_nhds Hlt)]
      with x hx
    exact congrArg (fun r : ℝ => (r : ℂ) + (f x : ℂ)*Complex.I) (max_eq_left (le_of_lt hx))
  have df := h.1.differentiable (by simp) A
  have dg := h.2.1.differentiable (by simp) A
  have dk : DifferentiableAt ℝ K A := by unfold K; fun_prop
  refine diskObstruction H (by unfold H; fun_prop) (by simp [H,ua,fa,ga])
    (dk.congr_of_eventuallyEq eq) ?_ ?_ ?_
  · intro x hn hz
    have hr := congrArg Complex.re hz
    have hf := congrArg Complex.im hz
    simp [H] at hr hf
    have hg : g x ≤ 0 := (le_max_left _ _).trans hr.le
    have hu : u x ≠ 1 := by intro he; have hh := (le_max_right _ _).trans hr.le; rw [he] at hh; norm_num at hh
    obtain ⟨hu',hx⟩ := ht x ⟨hn,hf,hg⟩ hu
    apply hx
    rw [hu'] at hr
    rcases le_total (g x) (2*0-1) with h'|h'
    · rw [max_eq_right h'] at hr
      norm_num at hr
    rwa [max_eq_left h'] at hr
  · intro t
    simp [H,ue]
  · intro t hz
    rw [eq.fderiv_eq] at hz
    apply transv h t
    · have he : f = Complex.imCLM ∘ K := by ext x; simp [K]
      rw [he,fderiv_comp A (Complex.imCLM.differentiableAt) dk,
        ContinuousLinearMap.comp_apply,hz,map_zero]
    · have he : g = Complex.reCLM ∘ K := by ext x; simp [K]
      rw [he,fderiv_comp A (Complex.reCLM.differentiableAt) dk,
        ContinuousLinearMap.comp_apply,hz,map_zero]

end OMA_Helpers
open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302767.main) := by
  intro H
  obtain ⟨f,g,h,hm⟩ := H 4 L link
  apply impossible h
  intro i hi
  have h1 := sep 1 (by norm_num) i (hm _ _ (model 1 (by norm_num)) 0 i hi)
  have h2 := sep (-1) (by norm_num) i (hm _ _ (model (-1) (by norm_num)) 0 i hi)
  fin_cases i <;> norm_num [d,e] at *
