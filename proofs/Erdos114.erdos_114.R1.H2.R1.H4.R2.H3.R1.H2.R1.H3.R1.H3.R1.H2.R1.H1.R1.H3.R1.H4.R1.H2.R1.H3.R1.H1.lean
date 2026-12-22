import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib


/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticMidpoint
open IntSpan QuinticSineGrid
open scoped ENNReal
noncomputable section

def S : ℤ := 65536
def divSpan (d : ℤ) (I : IntSpan) : IntSpan := ⟨I.lo / d, -((-I.hi) / d)⟩

theorem div_mem {d : ℤ} (hd : 0 < d) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (divSpan d I).Contains (x / d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl : ((I.lo/d:ℤ):ℝ)*(d:ℝ) ≤ (I.lo:ℝ) := by
    exact_mod_cast Int.ediv_mul_le I.lo hd.ne'
  have hu₀ : (((-I.hi)/d:ℤ):ℝ)*(d:ℝ) ≤ -(I.hi:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (-I.hi) hd.ne'
  have hu : (I.hi:ℝ) ≤ ((-((-I.hi)/d):ℤ):ℝ)*d := by push_cast; linarith only [hu₀]
  exact ⟨(le_div_iff₀ hd').mpr (hl.trans hx.1), (div_le_iff₀ hd').mpr (hx.2.trans hu)⟩

def times (I J : IntSpan) := divSpan S (I.mul J)
def sq (I : IntSpan) := divSpan S I.square
def cube (I : IntSpan) := times (sq I) I
def ratScale (num den : ℕ) (I : IntSpan) := divSpan den (I.scale num)

theorem times_mem {I J : IntSpan} {x y : ℝ}
    (hx : I.Contains ((S:ℝ)*x)) (hy : J.Contains ((S:ℝ)*y)) :
    (times I J).Contains ((S:ℝ)*(x*y)) := by
  have h := div_mem (show 0<S by decide) (IntSpan.mul_mem hx hy)
  unfold times
  convert h using 1 <;> norm_num [S] <;> ring

theorem sq_mem {I : IntSpan} {x : ℝ} (hx : I.Contains ((S:ℝ)*x)) :
    (sq I).Contains ((S:ℝ)*x^2) := by
  have h := div_mem (show 0<S by decide) (IntSpan.square_mem hx)
  unfold sq
  convert h using 1 <;> norm_num [S] <;> ring

theorem cube_mem {I : IntSpan} {x : ℝ} (hx : I.Contains ((S:ℝ)*x)) :
    (cube I).Contains ((S:ℝ)*x^3) := by
  have h := times_mem (sq_mem hx) hx
  simpa only [cube,pow_succ] using h

theorem ratScale_mem {I : IntSpan} {x : ℝ} (n d : ℕ) (hd : 0<d)
    (hx : I.Contains ((S:ℝ)*x)) : (ratScale n d I).Contains ((S:ℝ)*((n:ℝ)/d*x)) := by
  have h := div_mem (show (0:ℤ)<d by exact_mod_cast hd) (scale_mem n hx)
  unfold ratScale
  convert h using 1 <;> push_cast <;> ring

-- The integer error matches midpoint_screen.py: Lipschitz expansion plus
-- two ticks from the checked sine table.
def err (r : ℕ) : ℤ := 2 + (65536*(r:ℤ)*22+3584-1)/3584
def phaseSpan (k r : ℕ) : IntSpan :=
  let q := sample QuinticPaired.quarter k
  ⟨max (-S) (q-err r), min S (q+err r)⟩

theorem phaseSpan_mem (k r : ℕ) (t : ℝ) (ht : |t-angle k| ≤ angle r) :
    (phaseSpan k r).Contains ((S:ℝ)*Real.sin t) := by
  have htr := (Real.abs_sin_sub_sin_le t (angle k)).trans ht
  have hs := sample_correct QuinticPaired.quarter QuinticPaired.quarter_valid k
  have hpi : Real.pi ≤ 22/7 := by linarith only [Real.pi_lt_d6]
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have hround : (65536*(r:ℤ)*22) ≤ ((65536*(r:ℤ)*22+3584-1)/3584)*3584 := by omega
  have hround' : (65536*(r:ℝ)*22) ≤ (((65536*(r:ℤ)*22+3584-1)/3584:ℤ):ℝ)*3584 := by exact_mod_cast hround
  have hscale : 65536*angle r ≤ (err r:ℝ)-2 := by
    unfold angle err
    push_cast
    linarith only [hround',mul_nonneg hr (sub_nonneg.mpr hpi)]
  have h1 := (abs_le.mp htr).1
  have h2 := (abs_le.mp htr).2
  have h3 := (abs_le.mp hs).1
  have h4 := (abs_le.mp hs).2
  have hn := Real.neg_one_le_sin t
  have hp := Real.sin_le_one t
  simp only [phaseSpan,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_neg,Int.cast_sub,Int.cast_add,max_le_iff,le_min_iff,S]
  norm_num only [Int.cast_ofNat]
  exact ⟨⟨by norm_num at hn ⊢; linarith only [hn],by linarith only [h1,h3,hscale]⟩,
    ⟨by linarith only [hp],by linarith only [h2,h4,hscale]⟩⟩

def midpointTest (y x z v a b f h : IntSpan) : IntSpan :=
  let h2 := sq h
  let h3 := times h2 h
  let h4 := sq h2
  let h6 := times h2 h4
  let term1 := sq ((times v y).add (times (times h f) a))
  let term2 := ratScale 4 27 (times (times (cube f) y) (cube z))
  let term3 := ratScale 4 3 (times (times h2 (sq f)) (sq z))
  let term4 := (times (times h3 x) v).scale 4
  let term5 := (times (times h4 f) b).scale 4
  let term6 := h6.scale 4
  ((((term1.add term2).sub term3).add term4).add term5).sub term6

theorem midpointTest_mem {Y X Z V A B F H : IntSpan} {y x z v a b f h : ℝ}
    (hy : Y.Contains ((S:ℝ)*y)) (hx : X.Contains ((S:ℝ)*x))
    (hz : Z.Contains ((S:ℝ)*z)) (hv : V.Contains ((S:ℝ)*v))
    (ha : A.Contains ((S:ℝ)*a)) (hb : B.Contains ((S:ℝ)*b))
    (hf : F.Contains ((S:ℝ)*f)) (hh : H.Contains ((S:ℝ)*h)) :
    (midpointTest Y X Z V A B F H).Contains
      ((S:ℝ)*((v*y+h*f*a)^2+4/27*f^3*y*z^3-4/3*h^2*f^2*z^2+
        4*h^3*x*v+4*h^4*f*b-4*h^6)) := by
  have h2 := sq_mem hh
  have h3 := times_mem h2 hh
  have h4 := sq_mem h2
  have h6 := times_mem h2 h4
  have hsum : ((times V Y).add (times (times H F) A)).Contains ((S:ℝ)*(v*y+h*f*a)) := by
    convert add_mem (times_mem hv hy) (times_mem (times_mem hh hf) ha) using 1 <;> ring
  have t1 := sq_mem hsum
  have t2 := ratScale_mem 4 27 (by decide) (times_mem (times_mem (cube_mem hf) hy) (cube_mem hz))
  have t3 := ratScale_mem 4 3 (by decide) (times_mem (times_mem h2 (sq_mem hf)) (sq_mem hz))
  have t4 := scale_mem 4 (times_mem (times_mem h3 hx) hv)
  have t5 := scale_mem 4 (times_mem (times_mem h4 hf) hb)
  have t6 := scale_mem 4 h6
  have hAll := sub_mem (add_mem (add_mem (sub_mem (add_mem t1 t2) t3) t4) t5) t6
  convert hAll using 1 <;> norm_num [midpointTest] <;> ring

-- A finite box check can use this lower bound with (i,j) in the mesh:
-- y=sin(5θ+α), x=cos(5θ+α), z=sin(3θ+α), v=sin(2θ+α+β),
-- a=sin(2θ), b=cos(2θ), f in [f0/S,f1/S], h=(2j+1-448)/256.
-- Expand the square to recover exactly the OMA midpoint polynomial.
-- No assertion about the total number of marks is made in this draft.
/-- One parameter cell: its angular centers and half widths are integer
multiples of π/512; the coefficient interval uses ticks of 1/65536. -/
def cellLower (a b da db : ℕ) (f0 f1 : ℤ) (i j : ℕ) : IntSpan :=
  let k := 2*i+1
  midpointTest (phaseSpan (5*k+a) da) (phaseSpan (5*k+a+256) da)
    (phaseSpan (3*k+a) da) (phaseSpan (2*k+a+b) (da+db))
    (phaseSpan (2*k) 0) (phaseSpan (2*k+256) 0)
    ⟨f0,f1⟩ (point ((2*(j:ℤ)+1-448)*256))

theorem cellLower_pos (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a| ≤ angle da) (hβ : |β-angle b| ≤ angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f)) (i j : ℕ)
    (ok : 0 < (cellLower a b da db f0 f1 i j).lo) :
    let θ := (2*(i:ℝ)+1)*(Real.pi/512)
    let h := (2*(j:ℝ)+1-448)*(1/256)
    0 < Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ)-4*h^6 := by
  let k := 2*i+1
  let θ := angle k
  let h := (2*(j:ℝ)+1-448)*(1/256)
  have hy : |5*θ+α-angle (5*k+a)| ≤ angle da := by
    have e : 5*θ+α-angle (5*k+a) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hx : |5*θ+α+Real.pi/2-angle (5*k+a+256)| ≤ angle da := by
    have e : 5*θ+α+Real.pi/2-angle (5*k+a+256) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hz : |3*θ+α-angle (3*k+a)| ≤ angle da := by
    have e : 3*θ+α-angle (3*k+a) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hv : |2*θ+α+β-angle (2*k+a+b)| ≤ angle (da+db) := by
    have H := (abs_add_le (α-angle a) (β-angle b)).trans (add_le_add hα hβ)
    have e : 2*θ+α+β-angle (2*k+a+b) = (α-angle a)+(β-angle b) := by dsimp [θ,angle]; push_cast; ring
    have e' : angle (da+db) = angle da+angle db := by unfold angle; push_cast; ring
    rwa [e,e']
  have ha : |2*θ-angle (2*k)| ≤ angle 0 := by
    have e : 2*θ=angle (2*k) := by unfold θ angle; push_cast; ring
    simp [e,angle]
  have hb : |2*θ+Real.pi/2-angle (2*k+256)| ≤ angle 0 := by
    have e : 2*θ+Real.pi/2=angle (2*k+256) := by unfold θ angle; push_cast; ring
    simp [e,angle]
  have hh : (point ((2*(j:ℤ)+1-448)*256)).Contains ((S:ℝ)*h) := by
    convert point_mem ((2*(j:ℤ)+1-448)*256) using 1
    unfold S h
    push_cast
    ring
  have Y := phaseSpan_mem _ _ _ hy
  have X := phaseSpan_mem _ _ _ hx
  have Z := phaseSpan_mem _ _ _ hz
  have V := phaseSpan_mem _ _ _ hv
  have A := phaseSpan_mem _ _ _ ha
  have B := phaseSpan_mem _ _ _ hb
  rw [Real.sin_add_pi_div_two] at X B
  have H := midpointTest_mem Y X Z V A B hf hh
  have lo : 0 < ((cellLower a b da db f0 f1 i j).lo:ℝ) := by exact_mod_cast ok
  have pos := lo.trans_le H.1
  have pp : 0 < (Real.sin (2*θ+α+β)*Real.sin (5*θ+α)+h*f*Real.sin (2*θ))^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 -
      4/3*h^2*f^2*Real.sin (3*θ+α)^2 +
      4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β)+
      4*h^4*f*Real.cos (2*θ)-4*h^6 := by
    exact (mul_pos_iff_of_pos_left (by norm_num [S] : 0 < (S:ℝ))).mp pos
  dsimp only
  have et : θ=(2*(i:ℝ)+1)*(Real.pi/512) := by unfold θ angle k; push_cast; ring
  rw [←et]
  change 0 < _
  dsimp [h] at pp
  nlinarith only [pp]

def marks (a b da db : ℕ) (f0 f1 : ℤ) (j : ℕ) : Finset ℕ :=
  (Finset.range 256).filter fun i => 0 < (cellLower a b da db f0 f1 i j).lo

def markCount (a b da db : ℕ) (f0 f1 : ℤ) : ℕ :=
  ∑ j ∈ Finset.range 448, (marks a b da db f0 f1 j).card

theorem witness_of_checked_count (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a| ≤ angle da) (hβ : |β-angle b| ≤ angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f))
    (count : 25992 ≤ markCount a b da db f0 f1) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  refine ⟨marks a b da db f0 f1,fun _ _ => Finset.filter_subset ..,?_,count⟩
  intro j hj i hi
  exact cellLower_pos a b da db f0 f1 α β f hα hβ hf i j (Finset.mem_filter.mp hi).2

end
end EHP.Certificates.QuinticMidpoint

namespace EHP.Certificates.QuinticMidpoint
open IntSpan QuinticSineGrid
open scoped ENNReal

def bandLower (a b da db : ℕ) (f0 f1 : ℤ) (i l u : ℕ) : IntSpan :=
  let k := 2*i+1
  midpointTest (phaseSpan (5*k+a) da) (phaseSpan (5*k+a+256) da)
    (phaseSpan (3*k+a) da) (phaseSpan (2*k+a+b) (da+db))
    (phaseSpan (2*k) 0) (phaseSpan (2*k+256) 0)
    ⟨f0,f1⟩ ⟨(2*(l:ℤ)+1-448)*256,(2*((u-1:ℕ):ℤ)+1-448)*256⟩

structure Band where
  angle : ℕ
  lo : ℕ
  hi : ℕ
  deriving Inhabited

def bandGood (a b da db : ℕ) (f0 f1 : ℤ) (w : Band) : Bool :=
  decide (w.angle < 256 ∧ w.lo < w.hi ∧ w.hi ≤ 448 ∧
    0 < (bandLower a b da db f0 f1 w.angle w.lo w.hi).lo)

def bandsSorted : List Band → Bool
  | [] => true
  | [_] => true
  | w :: w' :: tail => decide (w.angle < w'.angle ∨ (w.angle = w'.angle ∧ w.hi ≤ w'.lo)) &&
      bandsSorted (w'::tail)

def countBands : List Band → ℕ
  | [] => 0
  | w::ws => (w.hi-w.lo)+countBands ws

theorem bandLower_pos (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a| ≤ angle da) (hβ : |β-angle b| ≤ angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f)) (i l u j : ℕ) (hlj : l ≤ j) (hju : j < u)
    (ok : 0 < (bandLower a b da db f0 f1 i l u).lo) :
    let θ := (2*(i:ℝ)+1)*(Real.pi/512)
    let h := (2*(j:ℝ)+1-448)*(1/256)
    0 < Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ)-4*h^6 := by
  let k := 2*i+1
  let θ := angle k
  let h := (2*(j:ℝ)+1-448)*(1/256)
  have hy : |5*θ+α-angle (5*k+a)| ≤ angle da := by
    have e : 5*θ+α-angle (5*k+a) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hx : |5*θ+α+Real.pi/2-angle (5*k+a+256)| ≤ angle da := by
    have e : 5*θ+α+Real.pi/2-angle (5*k+a+256) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hz : |3*θ+α-angle (3*k+a)| ≤ angle da := by
    have e : 3*θ+α-angle (3*k+a) = α-angle a := by dsimp [θ,angle]; push_cast; ring
    rwa [e]
  have hv : |2*θ+α+β-angle (2*k+a+b)| ≤ angle (da+db) := by
    have H := (abs_add_le (α-angle a) (β-angle b)).trans (add_le_add hα hβ)
    have e : 2*θ+α+β-angle (2*k+a+b) = (α-angle a)+(β-angle b) := by dsimp [θ,angle]; push_cast; ring
    have e' : angle (da+db) = angle da+angle db := by unfold angle; push_cast; ring
    rwa [e,e']
  have ha : |2*θ-angle (2*k)| ≤ angle 0 := by
    have e : 2*θ=angle (2*k) := by unfold θ angle; push_cast; ring
    simp [e,angle]
  have hb : |2*θ+Real.pi/2-angle (2*k+256)| ≤ angle 0 := by
    have e : 2*θ+Real.pi/2=angle (2*k+256) := by unfold θ angle; push_cast; ring
    simp [e,angle]
  have hh : (⟨(2*(l:ℤ)+1-448)*256,(2*((u-1:ℕ):ℤ)+1-448)*256⟩:IntSpan).Contains ((S:ℝ)*h) := by
    have hlow : (l:ℝ) ≤ j := by exact_mod_cast hlj
    have hup : (j:ℝ) ≤ (u-1:ℕ) := by exact_mod_cast (show j ≤ u-1 by omega)
    simp only [IntSpan.Contains,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,S,h]
    constructor <;> norm_num <;> linarith
  have Y := phaseSpan_mem _ _ _ hy
  have X := phaseSpan_mem _ _ _ hx
  have Z := phaseSpan_mem _ _ _ hz
  have V := phaseSpan_mem _ _ _ hv
  have A := phaseSpan_mem _ _ _ ha
  have B := phaseSpan_mem _ _ _ hb
  rw [Real.sin_add_pi_div_two] at X B
  have H := midpointTest_mem Y X Z V A B hf hh
  have lo : 0 < ((bandLower a b da db f0 f1 i l u).lo:ℝ) := by exact_mod_cast ok
  have pos := lo.trans_le H.1
  have pp : 0 < (Real.sin (2*θ+α+β)*Real.sin (5*θ+α)+h*f*Real.sin (2*θ))^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 -
      4/3*h^2*f^2*Real.sin (3*θ+α)^2 +
      4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β)+
      4*h^4*f*Real.cos (2*θ)-4*h^6 := by
    exact (mul_pos_iff_of_pos_left (by norm_num [S] : 0 < (S:ℝ))).mp pos
  dsimp only
  have et : θ=(2*(i:ℝ)+1)*(Real.pi/512) := by unfold θ angle k; push_cast; ring
  rw [←et]
  change 0 < _
  dsimp [h] at pp
  nlinarith only [pp]

def bandMarks (bs : List Band) (j : ℕ) : Finset ℕ :=
  match bs with
  | [] => ∅
  | w::ws => if w.lo ≤ j ∧ j < w.hi then insert w.angle (bandMarks ws j) else bandMarks ws j

theorem mem_bandMarks (bs : List Band) (j i : ℕ) :
    i ∈ bandMarks bs j ↔ ∃ w ∈ bs, w.angle=i ∧ w.lo≤j ∧ j<w.hi := by
  induction bs with
  | nil => simp [bandMarks]
  | cons w ws ih =>
    by_cases h : w.lo ≤ j ∧ j<w.hi
    · rw [bandMarks,if_pos h,Finset.mem_insert,ih]
      constructor
      · rintro (e|⟨v,hv,e,hl,hu⟩)
        · exact ⟨w,by simp,e.symm,h.1,h.2⟩
        · exact ⟨v,by simp [hv],e,hl,hu⟩
      · rintro ⟨v,hv,e,hl,hu⟩
        rcases List.mem_cons.mp hv with rfl|hv
        · exact Or.inl e.symm
        · exact Or.inr ⟨v,hv,e,hl,hu⟩
    · rw [bandMarks,if_neg h,ih]
      constructor
      · rintro ⟨v,hv,e,hl,hu⟩
        exact ⟨v,by simp [hv],e,hl,hu⟩
      · rintro ⟨v,hv,e,hl,hu⟩
        rcases List.mem_cons.mp hv with rfl|hv
        · exact (h ⟨hl,hu⟩).elim
        · exact ⟨v,hv,e,hl,hu⟩

def precedes (w v : Band) : Prop :=
  w.angle<v.angle ∨ (w.angle=v.angle ∧ w.hi≤v.lo)

theorem precedes_trans {w v q : Band} (h1 : precedes w v) (h2 : precedes v q)
    (hv : v.lo<v.hi) : precedes w q := by
  unfold precedes at *
  rcases h1 with h1|⟨h1,h1'⟩ <;> rcases h2 with h2|⟨h2,h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_eq h2)
  · exact Or.inl (h1.trans_lt h2)
  · exact Or.inr ⟨h1.trans h2,by omega⟩

theorem sorted_later (w : Band) (ws : List Band)
    (hvalid : ∀ v ∈ ws, v.lo<v.hi) (h : bandsSorted (w::ws)=true) :
    ∀ v ∈ ws, precedes w v := by
  induction ws generalizing w with
  | nil => simp
  | cons q qs ih =>
    have hh : precedes w q ∧ bandsSorted (q::qs)=true := by
      simpa [bandsSorted,precedes] using h
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hh.1
    · exact precedes_trans hh.1 (ih q (fun x hx=>hvalid x (by simp [hx])) hh.2 v hv)
        (hvalid q (by simp))

open Finset in
theorem bandMarks_count (bs : List Band)
    (valid : ∀ w ∈ bs, w.angle<256 ∧ w.lo<w.hi ∧ w.hi≤448)
    (sorted : bandsSorted bs=true) :
    ∑ j ∈ range 448,(bandMarks bs j).card = countBands bs := by
  induction bs with
  | nil => simp [bandMarks,countBands]
  | cons w ws ih =>
    have hw := valid w (by simp)
    have hws : ∀ v ∈ ws, v.angle<256 ∧ v.lo<v.hi ∧ v.hi≤448 := fun v hv=>valid v (by simp [hv])
    have hs : bandsSorted ws=true := by
      cases ws with
      | nil => rfl
      | cons q qs =>
          change (decide (w.angle < q.angle ∨ (w.angle=q.angle ∧ w.hi≤q.lo)) && bandsSorted (q::qs)) = true at sorted
          simp only [Bool.and_eq_true] at sorted
          exact sorted.2
    have nonmem (j : ℕ) (hj : w.lo≤j ∧ j<w.hi) : w.angle ∉ bandMarks ws j := by
      intro h
      obtain ⟨v,hv,he,hl,hu⟩ := (mem_bandMarks ws j w.angle).mp h
      have hprec := sorted_later w ws (fun v hv=>(hws v hv).2.1) sorted v hv
      unfold precedes at hprec
      rcases hprec with hlt|⟨heq,hsep⟩ <;> omega
    have hcard (j : ℕ) : (bandMarks (w::ws) j).card =
        (bandMarks ws j).card + (if w.lo≤j ∧ j<w.hi then 1 else 0) := by
      by_cases hj : w.lo≤j ∧ j<w.hi
      · simp [bandMarks,hj,Finset.card_insert_of_notMem (nonmem j hj)]
      · simp [bandMarks,hj]
    rw [Finset.sum_congr rfl (fun j _=>hcard j),Finset.sum_add_distrib,ih hws hs]
    have he : (∑ j ∈ range 448, if w.lo≤j ∧ j<w.hi then (1:ℕ) else 0) = w.hi-w.lo := by
      rw [←Finset.card_filter]
      have ee : (range 448).filter (fun j=>w.lo≤j ∧ j<w.hi) = Finset.Ico w.lo w.hi := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
        omega
      rw [ee,Nat.card_Ico]
    rw [he]
    simp [countBands,Nat.add_comm]

theorem witness_of_bands (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a|≤angle da) (hβ : |β-angle b|≤angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f))
    (bs : List Band) (valid : bs.all (bandGood a b da db f0 f1)=true)
    (sorted : bandsSorted bs=true) (count : 25992≤countBands bs) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  have hv (w : Band) (hw : w∈bs) : w.angle<256 ∧ w.lo<w.hi ∧ w.hi≤448 ∧
      0 < (bandLower a b da db f0 f1 w.angle w.lo w.hi).lo := by
    simpa [bandGood] using List.all_eq_true.mp valid w hw
  refine ⟨bandMarks bs,?_,?_,?_⟩
  · intro j hj i hi
    obtain ⟨w,hw,rfl,hlo,hhi⟩ := (mem_bandMarks bs j i).mp hi
    exact Finset.mem_range.mpr (hv w hw).1
  · intro j hj i hi
    obtain ⟨w,hw,rfl,hlo,hhi⟩ := (mem_bandMarks bs j i).mp hi
    exact bandLower_pos a b da db f0 f1 α β f hα hβ hf w.angle w.lo w.hi j hlo hhi (hv w hw).2.2.2
  · rw [bandMarks_count bs (fun w hw=>⟨(hv w hw).1,(hv w hw).2.1,(hv w hw).2.2.1⟩) sorted]
    exact count


end EHP.Certificates.QuinticMidpoint

namespace EHP.Certificates.QuinticMidpoint
open IntSpan QuinticSineGrid
def bandGoodHoist (f f2 f3 : IntSpan) (a b da db : ℕ) (g : ℕ × List (ℕ × ℕ)) : Bool :=
  let i := g.1
  decide (i < 256) &&
  let k := 2*i+1
  let y := phaseSpan (5*k+a) da
  let x := phaseSpan (5*k+a+256) da
  let z := phaseSpan (3*k+a) da
  let v := phaseSpan (2*k+a+b) (da+db)
  let aa := phaseSpan (2*k) 0
  let bb := phaseSpan (2*k+256) 0
  let vy := times v y
  let t2 := ratScale 4 27 (times (times f3 y) (cube z))
  let z2 := sq z
  g.2.all fun (l, u) =>
    l < u && u ≤ 448 &&
    let h : IntSpan := ⟨(2*(l:ℤ)+1-448)*256, (2*((u-1:ℕ):ℤ)+1-448)*256⟩
    let h2 := sq h
    let h3 := times h2 h
    let h4 := sq h2
    let h6 := times h2 h4
    let term1 := sq ((vy).add (times (times h f) aa))
    let term3 := ratScale 4 3 (times (times h2 f2) z2)
    let term4 := (times (times h3 x) v).scale 4
    let term5 := (times (times h4 f) bb).scale 4
    let term6 := h6.scale 4
    let res := ((((term1.add t2).sub term3).add term4).add term5).sub term6
    decide (0 < res.lo)


def flattenGroups (gs : List (ℕ × List (ℕ × ℕ))) : List Band :=
  gs.flatMap fun g => g.2.map fun w => ⟨g.1,w.1,w.2⟩

theorem group_check_sound (a b da db : ℕ) (f0 f1 : ℤ)
    (gs : List (ℕ × List (ℕ × ℕ)))
    (valid : gs.all (bandGoodHoist ⟨f0,f1⟩ (sq ⟨f0,f1⟩) (cube ⟨f0,f1⟩) a b da db) = true) :
    (flattenGroups gs).all (bandGood a b da db f0 f1) = true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨g,hg,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have ok := List.all_eq_true.mp valid g hg
  simp only [bandGoodHoist, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hh := List.all_eq_true.mp ok.2 v hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact decide_eq_true ⟨ok.1,hh.1.1,hh.1.2,hh.2⟩

theorem witness_of_grouped_bands (a b da db : ℕ) (f0 f1 : ℤ) (α β f : ℝ)
    (hα : |α-angle a|≤angle da) (hβ : |β-angle b|≤angle db)
    (hf : (⟨f0,f1⟩:IntSpan).Contains ((S:ℝ)*f))
    (gs : List (ℕ × List (ℕ × ℕ)))
    (valid : gs.all (bandGoodHoist ⟨f0,f1⟩ (sq ⟨f0,f1⟩) (cube ⟨f0,f1⟩) a b da db) = true)
    (sorted : bandsSorted (flattenGroups gs)=true)
    (count : 25992≤countBands (flattenGroups gs)) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  exact witness_of_bands a b da db f0 f1 α β f hα hβ hf (flattenGroups gs)
    (group_check_sound a b da db f0 f1 gs valid) sorted count

end EHP.Certificates.QuinticMidpoint

namespace EHP.Certificates.QuinticMidpoint
open IntSpan QuinticSineGrid

set_option maxRecDepth 60000 in
def cellGroups0 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨2, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨3, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨4, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨5, [(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨6, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨7, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨8, [(192,224),(224,256),(256,264)]⟩,
  ⟨9, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨10, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨11, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨12, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨13, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨14, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨15, [(204,208),(208,224),(224,240)]⟩,
  ⟨16, [(204,208),(208,224),(224,240)]⟩,
  ⟨17, [(208,224),(224,240)]⟩,
  ⟨18, [(208,224),(224,240)]⟩,
  ⟨19, [(208,224),(224,240)]⟩,
  ⟨20, [(208,224),(224,232),(232,236)]⟩,
  ⟨21, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨22, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨23, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨24, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨25, [(216,224),(224,232),(232,236)]⟩,
  ⟨26, [(216,224),(224,232)]⟩,
  ⟨27, [(216,224),(224,232)]⟩,
  ⟨28, [(216,224),(224,232)]⟩,
  ⟨29, [(220,224),(224,228)]⟩,
  ⟨30, [(220,224),(224,228)]⟩,
  ⟨33, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨34, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨35, [(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨36, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨37, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨38, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨39, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨40, [(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨41, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨42, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨43, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨44, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨45, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨46, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨47, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨48, [(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨49, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨50, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨51, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨52, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨53, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨54, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨55, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,324),(324,328)]⟩,
  ⟨56, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,324),(324,328)]⟩,
  ⟨57, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,324)]⟩,
  ⟨58, [(160,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨59, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨60, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨61, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨62, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨63, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨64, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨65, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨66, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨67, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨68, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨69, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨70, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨71, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨72, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨73, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨74, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨75, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨76, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨77, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,256),(256,264)]⟩,
  ⟨78, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨79, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨80, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨81, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(216,224),(224,232),(232,240)]⟩,
  ⟨82, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(220,224),(224,228),(228,232)]⟩,
  ⟨83, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨84, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨85, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨86, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨87, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨88, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨89, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨90, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨91, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨92, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨93, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨94, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨95, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨96, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨97, [(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨98, [(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨99, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨100, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨101, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨102, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨103, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨104, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨105, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨107, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨108, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨109, [(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨110, [(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨112, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨115, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨118, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨121, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨122, [(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨123, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨124, [(192,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨126, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(204,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨131, [(216,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨138, [(216,220),(220,224),(224,228)]⟩,
  ⟨139, [(216,220),(220,224),(224,228)]⟩,
  ⟨140, [(216,220),(220,224),(224,228)]⟩,
  ⟨141, [(216,220),(220,224)]⟩,
  ⟨161, [(228,232),(232,240),(240,248),(248,252),(252,256)]⟩,
  ⟨162, [(224,232),(232,240),(240,248),(248,256),(256,260)]⟩,
  ⟨163, [(220,224),(224,240),(240,248),(248,256),(256,264)]⟩,
  ⟨164, [(216,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨165, [(216,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨166, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨167, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,276),(276,280)]⟩,
  ⟨168, [(212,216),(216,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨169, [(212,216),(216,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨170, [(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨171, [(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨172, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨173, [(212,216),(216,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨174, [(212,216),(216,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨175, [(212,216),(216,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨176, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨177, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨178, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨179, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨180, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨181, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨182, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308)]⟩,
  ⟨183, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨184, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨185, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨186, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨187, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨188, [(212,216),(216,224),(224,228),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨189, [(204,208),(208,216),(216,224),(224,232),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨190, [(200,208),(208,224),(224,232),(232,236),(236,240),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨191, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨192, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨193, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨194, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨195, [(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨196, [(172,176),(176,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨197, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨198, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨199, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨200, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨201, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨202, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨203, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨204, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨205, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨206, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨207, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨208, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨209, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨210, [(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨211, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨212, [(112,114),(114,116),(116,120),(120,128),(128,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨213, [(110,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨214, [(108,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,296)]⟩,
  ⟨215, [(106,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨216, [(104,106),(106,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨217, [(102,104),(104,108),(108,112),(112,128),(128,192),(192,256),(256,288)]⟩,
  ⟨218, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨219, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨221, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨224, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨225, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨227, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨230, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨236, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨237, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨238, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨239, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(216,224),(224,232)]⟩,
  ⟨240, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨241, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨246, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨247, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨248, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨249, [(112,114),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨250, [(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨251, [(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨252, [(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨253, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨254, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨255, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 184 240 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨2, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨3, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨4, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨5, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨6, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨7, [(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨8, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨9, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨10, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨11, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨12, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨13, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨14, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨15, [(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨16, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨17, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨18, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨19, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨20, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨21, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨22, [(208,224),(224,240)]⟩,
  ⟨23, [(208,212),(212,216),(216,224),(224,240)]⟩,
  ⟨24, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨25, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨26, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨27, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨28, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨29, [(216,224),(224,232)]⟩,
  ⟨30, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨31, [(222,224),(224,226)]⟩,
  ⟨32, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨33, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨34, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨35, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨36, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨37, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨38, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨39, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨40, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨41, [(214,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨42, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨43, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨44, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨46, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨47, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨48, [(192,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨49, [(190,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨50, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨51, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨52, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨53, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨54, [(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨55, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨56, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨57, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨58, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨59, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨60, [(158,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨61, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨62, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨63, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨64, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨65, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨66, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨67, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨68, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨69, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨70, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨71, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨72, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨73, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨74, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨75, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨76, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨77, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨78, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨79, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨80, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(206,208),(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨81, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(214,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨82, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨83, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨84, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨85, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨86, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨87, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨88, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨89, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨90, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨91, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨92, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨93, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨94, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨96, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨97, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨98, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨99, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨100, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨101, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨102, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨103, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨104, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨105, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨107, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨108, [(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨109, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨110, [(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨111, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨114, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨117, [(174,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨120, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨121, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨122, [(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨123, [(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨125, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨127, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨128, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨129, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨131, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨133, [(242,244)]⟩,
  ⟨137, [(218,220),(220,222)]⟩,
  ⟨138, [(216,220),(220,224),(224,228)]⟩,
  ⟨139, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨140, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨141, [(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨142, [(216,218),(218,220),(220,222)]⟩,
  ⟨162, [(236,238),(238,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨163, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨164, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨165, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,270)]⟩,
  ⟨166, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨167, [(220,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨168, [(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨169, [(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨170, [(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨171, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨172, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨173, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨174, [(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294)]⟩,
  ⟨175, [(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨176, [(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨177, [(218,220),(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨178, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨179, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨180, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨181, [(228,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨182, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨183, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨184, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨185, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨186, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨187, [(220,222),(222,224),(224,226),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨188, [(210,212),(212,216),(216,224),(224,228),(228,230),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨189, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨190, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨191, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨192, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨193, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨194, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨195, [(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨196, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨197, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨198, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨199, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨200, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨201, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨202, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨203, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨204, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨205, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨206, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨207, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨208, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨209, [(116,118),(118,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨210, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨211, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨212, [(108,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨213, [(106,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,296)]⟩,
  ⟨214, [(104,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,294),(294,296)]⟩,
  ⟨215, [(102,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,294)]⟩,
  ⟨216, [(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,290),(290,292)]⟩,
  ⟨217, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨219, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨221, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨222, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨224, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨225, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨227, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨228, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨231, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨235, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨237, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨238, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨239, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨240, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨241, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨242, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨245, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨246, [(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨247, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨248, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨249, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨250, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨251, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨252, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨253, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨254, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨255, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 184 240 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,321),(321,322),(322,323),(323,324)]⟩,
  ⟨1, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,315),(315,316),(316,317),(317,318),(318,319),(319,320)]⟩,
  ⟨2, [(181,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,309),(309,310),(310,311),(311,312),(312,313),(313,314)]⟩,
  ⟨3, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,299),(299,300),(300,301),(301,302),(302,303),(303,304),(304,305),(305,306)]⟩,
  ⟨4, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298)]⟩,
  ⟨5, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289)]⟩,
  ⟨6, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281)]⟩,
  ⟨7, [(187,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨8, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨9, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨10, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,261),(261,262)]⟩,
  ⟨11, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨12, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨13, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨14, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨15, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨16, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨17, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨18, [(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨19, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨20, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨21, [(203,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨22, [(205,206),(206,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨23, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨24, [(207,208),(208,224),(224,240),(240,241)]⟩,
  ⟨25, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,240)]⟩,
  ⟨26, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨27, [(210,211),(211,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨28, [(211,212),(212,214),(214,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨29, [(213,214),(214,216),(216,224),(224,232),(232,233)]⟩,
  ⟨30, [(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨31, [(219,220),(220,224),(224,228)]⟩,
  ⟨32, [(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,309),(309,310),(310,311),(311,312)]⟩,
  ⟨33, [(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,317),(317,318),(318,319)]⟩,
  ⟨34, [(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,321),(321,322),(322,323)]⟩,
  ⟨35, [(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,325),(325,326)]⟩,
  ⟨36, [(243,244),(244,245),(245,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,327),(327,328),(328,329)]⟩,
  ⟨37, [(236,237),(237,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,329),(329,330),(330,331)]⟩,
  ⟨38, [(229,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,333)]⟩,
  ⟨39, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,335)]⟩,
  ⟨40, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,335),(335,336),(336,337)]⟩,
  ⟨41, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336),(336,337),(337,338)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨43, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨44, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨45, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨46, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨47, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨48, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨49, [(191,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨50, [(189,190),(190,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨51, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨52, [(183,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨53, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨54, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨55, [(174,175),(175,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨56, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336),(336,337)]⟩,
  ⟨57, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨58, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨59, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330),(330,331),(331,332)]⟩,
  ⟨60, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,324),(324,328),(328,329)]⟩,
  ⟨61, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,327)]⟩,
  ⟨62, [(156,157),(157,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,322),(322,324)]⟩,
  ⟨63, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,321)]⟩,
  ⟨64, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨65, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,315)]⟩,
  ⟨66, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨67, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,309)]⟩,
  ⟨68, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨69, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,303)]⟩,
  ⟨70, [(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,298),(298,299)]⟩,
  ⟨71, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,295),(295,296)]⟩,
  ⟨72, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨73, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨74, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨75, [(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨76, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,275)]⟩,
  ⟨77, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨78, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,265)]⟩,
  ⟨79, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,191),(191,192),(192,193),(193,194),(194,195),(201,202),(202,203),(203,204),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨80, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189),(189,190),(190,191),(208,209),(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨81, [(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187),(214,216),(216,224),(224,232),(232,240),(240,244),(244,245),(245,246)]⟩,
  ⟨82, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(219,220),(220,224),(224,228),(228,232),(232,234),(234,235),(235,236)]⟩,
  ⟨83, [(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189)]⟩,
  ⟨84, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,191),(191,192),(192,193)]⟩,
  ⟨85, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,197),(197,198),(198,199)]⟩,
  ⟨86, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,207),(207,208),(208,209)]⟩,
  ⟨87, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨88, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨89, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨90, [(135,136),(136,137),(137,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨91, [(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨92, [(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,241)]⟩,
  ⟨93, [(135,136),(136,137),(137,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨94, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨95, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨96, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨97, [(138,139),(139,140),(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨98, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨99, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,257)]⟩,
  ⟨100, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨101, [(143,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨102, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨104, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨105, [(149,150),(150,152),(152,160),(160,192),(192,256),(256,264),(264,265)]⟩,
  ⟨106, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨107, [(153,154),(154,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨108, [(155,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨109, [(157,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨110, [(159,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨111, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨114, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨115, [(171,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨116, [(174,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨117, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨118, [(179,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨119, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨120, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨121, [(187,188),(188,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨122, [(190,192),(192,224),(224,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨123, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨124, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨125, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨126, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨128, [(207,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258),(258,259)]⟩,
  ⟨129, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255),(255,256)]⟩,
  ⟨130, [(213,214),(214,216),(216,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨131, [(217,218),(218,220),(220,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,247),(247,248),(248,249),(249,250)]⟩,
  ⟨132, [(223,224),(224,228),(228,230),(230,232),(232,234),(234,235),(235,236),(236,237),(237,238),(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246)]⟩,
  ⟨137, [(217,218),(218,220),(220,222),(222,223),(224,225)]⟩,
  ⟨138, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨139, [(212,213),(213,214),(214,216),(216,224),(224,228),(228,229)]⟩,
  ⟨140, [(211,212),(212,214),(214,216),(216,224),(224,228)]⟩,
  ⟨141, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨142, [(214,215),(215,216),(216,218),(218,220),(220,221)]⟩,
  ⟨164, [(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,250),(250,252),(252,253),(253,254),(254,255),(255,256),(256,257)]⟩,
  ⟨165, [(237,238),(238,239),(239,240),(240,242),(242,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264)]⟩,
  ⟨166, [(234,235),(235,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,267),(267,268)]⟩,
  ⟨167, [(231,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272)]⟩,
  ⟨168, [(229,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276)]⟩,
  ⟨169, [(228,230),(230,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨170, [(227,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨171, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284)]⟩,
  ⟨172, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨173, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨174, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,291)]⟩,
  ⟨175, [(225,226),(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,293),(293,294)]⟩,
  ⟨176, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297)]⟩,
  ⟨177, [(227,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,297),(297,298),(298,299)]⟩,
  ⟨178, [(228,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,299),(299,300),(300,301)]⟩,
  ⟨179, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,301),(301,302),(302,303)]⟩,
  ⟨180, [(232,233),(233,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,303),(303,304),(304,305)]⟩,
  ⟨181, [(236,237),(237,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,305),(305,306)]⟩,
  ⟨182, [(241,242),(242,243),(243,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,305),(305,306),(306,307),(307,308)]⟩,
  ⟨183, [(248,249),(249,250),(250,251),(251,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,307),(307,308),(308,309)]⟩,
  ⟨184, [(254,255),(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,307),(307,308),(308,309),(309,310)]⟩,
  ⟨185, [(260,261),(261,262),(262,263),(263,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,309),(309,310),(310,311)]⟩,
  ⟨186, [(267,268),(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,307),(307,308),(308,309),(309,310)]⟩,
  ⟨187, [(217,218),(218,219),(219,220),(220,224),(224,228),(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,305),(305,306),(306,307),(307,308),(308,309)]⟩,
  ⟨188, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(279,280),(280,281),(281,282),(282,283),(283,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,303),(303,304),(304,305),(305,306),(306,307),(307,308)]⟩,
  ⟨189, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,235),(235,236),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,294),(294,296),(296,297),(297,298),(298,299),(299,300),(300,301),(301,302),(302,303),(303,304),(304,305),(305,306)]⟩,
  ⟨190, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,239),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,301),(301,302),(302,303),(303,304),(304,305)]⟩,
  ⟨191, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,301),(301,302),(302,303),(303,304),(304,305)]⟩,
  ⟨192, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,301),(301,302),(302,303),(303,304),(304,305),(305,306),(306,307)]⟩,
  ⟨193, [(178,179),(179,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252),(252,253),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,305),(305,306),(306,307),(307,308),(308,309)]⟩,
  ⟨194, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262),(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,309),(309,310),(310,311)]⟩,
  ⟨195, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,309),(309,310),(310,311),(311,312),(312,313)]⟩,
  ⟨196, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,311),(311,312),(312,313),(313,314)]⟩,
  ⟨197, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,311),(311,312),(312,313),(313,314)]⟩,
  ⟨198, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,313),(313,314)]⟩,
  ⟨199, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,311),(311,312),(312,313),(313,314)]⟩,
  ⟨200, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,311),(311,312),(312,313),(313,314)]⟩,
  ⟨201, [(141,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,311),(311,312)]⟩,
  ⟨202, [(137,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,309),(309,310),(310,311)]⟩,
  ⟨203, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,309),(309,310)]⟩,
  ⟨204, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,307),(307,308),(308,309)]⟩,
  ⟨205, [(125,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,306),(306,307),(307,308)]⟩,
  ⟨206, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,305),(305,306),(306,307)]⟩,
  ⟨207, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,305),(305,306)]⟩,
  ⟨208, [(114,115),(115,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,303),(303,304)]⟩,
  ⟨209, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,303)]⟩,
  ⟨210, [(108,109),(109,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,298),(298,300),(300,301),(301,302)]⟩,
  ⟨211, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,298),(298,300)]⟩,
  ⟨212, [(102,103),(103,104),(104,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296),(296,297),(297,298)]⟩,
  ⟨213, [(100,101),(101,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,294),(294,295),(295,296)]⟩,
  ⟨214, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,293),(293,294)]⟩,
  ⟨215, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,291),(291,292)]⟩,
  ⟨216, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,289),(289,290)]⟩,
  ⟨217, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287)]⟩,
  ⟨218, [(90,91),(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,285)]⟩,
  ⟨219, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,283)]⟩,
  ⟨220, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨221, [(86,87),(87,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,277),(277,278)]⟩,
  ⟨222, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274),(274,275)]⟩,
  ⟨223, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,273)]⟩,
  ⟨224, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨225, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨226, [(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨227, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨228, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,257)]⟩,
  ⟨229, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨232, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨233, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨234, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨235, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨236, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,215)]⟩,
  ⟨237, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,209),(209,210)]⟩,
  ⟨238, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210),(210,211)]⟩,
  ⟨239, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210),(210,211),(215,216),(216,218),(218,220),(220,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨240, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,241),(241,242)]⟩,
  ⟨241, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨242, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨243, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨244, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨245, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨246, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,261)]⟩,
  ⟨247, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,263)]⟩,
  ⟨248, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨249, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨250, [(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨251, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨252, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨253, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨254, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨255, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 184 240 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨1, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨2, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨3, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨4, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨5, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨6, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨7, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨8, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨9, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨10, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨11, [(186,187),(187,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨12, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨13, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨14, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨15, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨16, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨17, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨18, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨19, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨20, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨21, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨22, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨23, [(203,204),(204,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨24, [(205,206),(206,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨25, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨26, [(207,208),(208,216),(216,224),(224,240)]⟩,
  ⟨27, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨28, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨29, [(211,212),(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨30, [(214,215),(215,216),(216,224),(224,232)]⟩,
  ⟨31, [(218,219),(219,220),(220,224),(224,228)]⟩,
  ⟨32, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨33, [(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨34, [(261,262),(262,263),(263,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨35, [(254,255),(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨36, [(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨37, [(240,241),(241,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨38, [(233,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨39, [(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨40, [(223,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨41, [(219,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨42, [(215,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨43, [(211,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨44, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨45, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨46, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨47, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨48, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨49, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨50, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨51, [(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨52, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨53, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨55, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨56, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨57, [(170,171),(171,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨58, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨59, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨60, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨61, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330),(330,332)]⟩,
  ⟨62, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨63, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨64, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨65, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨66, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨68, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨69, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨70, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨71, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨72, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨73, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨74, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨75, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨76, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨77, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,273)]⟩,
  ⟨78, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨79, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(204,205),(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,261),(261,262)]⟩,
  ⟨80, [(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨81, [(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247)]⟩,
  ⟨82, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,237)]⟩,
  ⟨83, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181),(181,182)]⟩,
  ⟨84, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187)]⟩,
  ⟨85, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,189),(189,190),(190,191),(191,192),(192,193)]⟩,
  ⟨86, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(201,202)]⟩,
  ⟨87, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,211),(211,212),(212,213)]⟩,
  ⟨88, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220),(220,221)]⟩,
  ⟨89, [(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨90, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨91, [(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨92, [(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨93, [(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,241)]⟩,
  ⟨94, [(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨95, [(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨96, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨97, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨98, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨99, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨100, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,257)]⟩,
  ⟨101, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨102, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨104, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨105, [(149,150),(150,152),(152,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨106, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨107, [(152,153),(153,154),(154,156),(156,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨108, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨109, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨111, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨112, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨113, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨114, [(167,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨115, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨117, [(174,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨118, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨119, [(179,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨120, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨121, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨122, [(187,188),(188,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨123, [(190,192),(192,224),(224,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨124, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨126, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨127, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨128, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨130, [(211,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259)]⟩,
  ⟨131, [(215,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,253),(253,254),(254,255),(255,256),(256,257)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,249),(249,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨133, [(236,237),(237,238),(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249),(249,250),(250,251),(251,252)]⟩,
  ⟨134, [(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249)]⟩,
  ⟨135, [(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248)]⟩,
  ⟨136, [(234,235),(235,236),(236,237),(237,238),(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249)]⟩,
  ⟨137, [(213,214),(214,216),(216,220),(220,224),(224,228),(228,229),(229,230),(231,232),(233,234),(234,235),(235,236),(236,237),(237,238),(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249)]⟩,
  ⟨138, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,237),(237,238),(238,239),(239,240),(240,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248)]⟩,
  ⟨139, [(206,207),(207,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246)]⟩,
  ⟨140, [(204,205),(205,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240),(240,241),(241,242)]⟩,
  ⟨141, [(203,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨142, [(202,203),(203,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨143, [(202,203),(203,204),(204,208),(208,216),(216,224),(224,228),(228,230),(230,231)]⟩,
  ⟨144, [(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,226),(226,227)]⟩,
  ⟨145, [(206,207),(207,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,220),(220,221)]⟩,
  ⟨168, [(245,246),(246,247),(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264),(264,265)]⟩,
  ⟨169, [(242,243),(243,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,267),(267,268),(268,269),(269,270)]⟩,
  ⟨170, [(240,241),(241,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274)]⟩,
  ⟨171, [(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,275),(275,276)]⟩,
  ⟨172, [(238,239),(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨173, [(238,239),(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨174, [(237,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨175, [(236,237),(237,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨176, [(236,237),(237,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨177, [(237,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨178, [(238,239),(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨179, [(239,240),(240,241),(241,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨180, [(242,243),(243,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨181, [(246,247),(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨182, [(251,252),(252,253),(253,254),(254,255),(255,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨183, [(257,258),(258,259),(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨184, [(263,264),(264,265),(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨185, [(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨186, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨187, [(217,218),(218,220),(220,224),(224,228)]⟩,
  ⟨188, [(206,207),(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,233)]⟩,
  ⟨189, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨190, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨191, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨192, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250)]⟩,
  ⟨194, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨195, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨196, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264),(264,265),(265,266),(266,267)]⟩,
  ⟨197, [(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨198, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨199, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨200, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨201, [(136,137),(137,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨202, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨203, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨204, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨205, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨206, [(116,117),(117,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨207, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨208, [(109,110),(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨209, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨210, [(103,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296),(296,298)]⟩,
  ⟨211, [(100,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296),(296,298)]⟩,
  ⟨212, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,294),(294,296)]⟩,
  ⟨213, [(94,95),(95,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨214, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨216, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(82,83),(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨220, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨221, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨222, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨223, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,273),(273,274)]⟩,
  ⟨224, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨225, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨226, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨227, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨228, [(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨230, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨231, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨232, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨233, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨234, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨235, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨236, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,213),(213,214)]⟩,
  ⟨237, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209)]⟩,
  ⟨238, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209)]⟩,
  ⟨239, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,207),(207,208),(208,209),(215,216),(216,218),(218,220),(220,224),(224,232),(232,234),(234,236),(236,237)]⟩,
  ⟨240, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,243)]⟩,
  ⟨241, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨242, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨243, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨244, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨245, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨246, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨247, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,266),(266,267)]⟩,
  ⟨248, [(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨249, [(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨250, [(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨251, [(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,273),(273,274)]⟩,
  ⟨252, [(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨253, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨254, [(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨255, [(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 184 232 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨1, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨2, [(181,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨3, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨4, [(183,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨5, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨6, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨7, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨8, [(187,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨9, [(188,190),(190,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨10, [(189,190),(190,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨11, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨12, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨13, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨14, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨15, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨16, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨17, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨18, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨19, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨20, [(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨21, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨22, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨23, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨24, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨25, [(204,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨26, [(206,208),(208,216),(216,224),(224,240)]⟩,
  ⟨27, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨28, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨29, [(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨30, [(214,216),(216,224),(224,232),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨31, [(220,224),(224,228),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨32, [(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨33, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨34, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨35, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨36, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨37, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨38, [(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨39, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨40, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨41, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨43, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨44, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨46, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨47, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨48, [(192,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨49, [(189,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨50, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(183,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨52, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨53, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨54, [(175,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨55, [(172,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨57, [(167,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,342)]⟩,
  ⟨58, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨59, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨60, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨61, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨62, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨63, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨64, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨65, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨66, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨67, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨68, [(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨69, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨70, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨71, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨72, [(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨73, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨74, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨75, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨76, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨77, [(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189),(189,190),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨78, [(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨79, [(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨80, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨81, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨82, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨83, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181),(181,182)]⟩,
  ⟨84, [(139,140),(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187)]⟩,
  ⟨85, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,189),(189,190)]⟩,
  ⟨86, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨87, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨88, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨89, [(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨90, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨91, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨92, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨93, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨94, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨95, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨96, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨97, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨98, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨99, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨101, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨102, [(147,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨103, [(148,149),(149,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨104, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨105, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(155,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨108, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨109, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(171,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(173,174),(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨118, [(181,182),(182,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨119, [(183,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨121, [(188,189),(189,190),(190,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨122, [(192,208),(208,224),(224,256),(256,260)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨124, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨125, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨126, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨127, [(206,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨128, [(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨129, [(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨130, [(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨131, [(220,224),(224,232),(232,234),(234,236),(236,238)]⟩,
  ⟨137, [(216,218),(218,220),(220,222)]⟩,
  ⟨138, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨139, [(212,216),(216,224),(224,228)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,228)]⟩,
  ⟨141, [(210,212),(212,216),(216,220),(220,224),(224,226)]⟩,
  ⟨142, [(212,214),(214,216),(216,218),(218,220)]⟩,
  ⟨160, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨161, [(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨162, [(232,234),(234,236),(236,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266)]⟩,
  ⟨163, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨164, [(228,230),(230,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨165, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨166, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨167, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨168, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨169, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨170, [(224,226),(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨171, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨172, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨173, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨174, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨175, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨176, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨177, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨178, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨179, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨180, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨181, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨182, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨183, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨184, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨185, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨186, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨187, [(218,220),(220,224),(224,228),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨188, [(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨189, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨191, [(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨192, [(179,180),(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨194, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨195, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨196, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,264),(264,266),(266,268),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨197, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨198, [(148,149),(149,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨199, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨200, [(139,140),(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨201, [(135,136),(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨202, [(131,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨203, [(127,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨204, [(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨205, [(119,120),(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨206, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨207, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨208, [(109,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨209, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨210, [(102,103),(103,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨211, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296),(296,298)]⟩,
  ⟨212, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,294),(294,296)]⟩,
  ⟨213, [(94,95),(95,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨214, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(90,91),(91,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨216, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(86,87),(87,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨220, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨221, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨222, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨223, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨229, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨237, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨238, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨239, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(218,220),(220,224),(224,232),(232,234),(234,236)]⟩,
  ⟨240, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨241, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨242, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨243, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨244, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨246, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨247, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨248, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨249, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨250, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨251, [(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨252, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨253, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨254, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨255, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 184 248 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨1, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨2, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨3, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨4, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨5, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨6, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨7, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨8, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨9, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨10, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨11, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨12, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨13, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨14, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨15, [(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨16, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨17, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨18, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨19, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨20, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨21, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨22, [(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨23, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨24, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨25, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨26, [(204,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨27, [(206,208),(208,224),(224,240)]⟩,
  ⟨28, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨29, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨30, [(214,216),(216,224),(224,232)]⟩,
  ⟨31, [(218,220),(220,224),(224,228),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨32, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨33, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨34, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨35, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨36, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨37, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨38, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨39, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨40, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨41, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨42, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨43, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨44, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350)]⟩,
  ⟨45, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨47, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨48, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨49, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨50, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨51, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨52, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨53, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨55, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨56, [(174,175),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨57, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨58, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨59, [(167,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨60, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨61, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨62, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨64, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨65, [(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨66, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨67, [(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨68, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨69, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨70, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨71, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨72, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨73, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨74, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨75, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨76, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨77, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨78, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨79, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨80, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨81, [(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨82, [(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238)]⟩,
  ⟨83, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,175)]⟩,
  ⟨84, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨85, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨86, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨87, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨88, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨89, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨90, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨91, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨92, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨93, [(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨94, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨95, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨96, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨97, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨98, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨99, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨101, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨102, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(147,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨104, [(148,149),(149,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨105, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨108, [(155,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨109, [(157,158),(158,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨112, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨114, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨115, [(170,171),(171,172),(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨116, [(173,174),(174,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨117, [(176,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨119, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨120, [(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨123, [(192,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨125, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨127, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨128, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨129, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨131, [(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248)]⟩,
  ⟨132, [(222,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨137, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨138, [(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨139, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,238)]⟩,
  ⟨140, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨141, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨142, [(202,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨143, [(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨144, [(204,208),(208,212),(212,216),(216,224),(224,226)]⟩,
  ⟨145, [(206,208),(208,210),(210,212),(212,214),(214,216),(216,218)]⟩,
  ⟨169, [(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨170, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨171, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨172, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨173, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨174, [(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨175, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨176, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨177, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨178, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨179, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨180, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨181, [(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨182, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨183, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨184, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨185, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨186, [(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨187, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨188, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨189, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨190, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨192, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨194, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨195, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨196, [(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨197, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨198, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨199, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨200, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨201, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨202, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨203, [(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨204, [(119,120),(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨205, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨206, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨207, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨208, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨209, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨210, [(98,99),(99,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨211, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨212, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨214, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨215, [(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨216, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨217, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨220, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨221, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨222, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274)]⟩,
  ⟨223, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨225, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨238, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨239, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(216,218),(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨240, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨241, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨242, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨245, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨246, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨247, [(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨248, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨249, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨250, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨251, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨252, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨253, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨254, [(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨255, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨65536,69632⟩ (sq ⟨65536,69632⟩) (cube ⟨65536,69632⟩) 184 232 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨1, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨2, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨3, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨5, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨6, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨7, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨8, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨9, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨10, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨11, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨12, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨13, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨14, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨15, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨16, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨17, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨18, [(188,192),(192,256),(256,260)]⟩,
  ⟨19, [(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨20, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨21, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨22, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨24, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨26, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨28, [(204,208),(208,224),(224,240)]⟩,
  ⟨29, [(208,216),(216,224),(224,240)]⟩,
  ⟨30, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(216,224),(224,232)]⟩,
  ⟨32, [(220,224),(224,228),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨33, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨34, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨35, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨36, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨37, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨38, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨39, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨40, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨42, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨43, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨45, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨75, [(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨76, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨78, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨80, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨81, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨82, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨83, [(156,160),(160,164),(164,168),(220,224),(224,228),(228,232)]⟩,
  ⟨84, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨85, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨86, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨87, [(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨88, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨89, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨90, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨91, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨92, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨93, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨94, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨95, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨98, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(188,192),(192,256),(256,264)]⟩,
  ⟨123, [(188,192),(192,256),(256,264)]⟩,
  ⟨124, [(192,224),(224,256),(256,264)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨132, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨133, [(220,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨137, [(216,224),(224,228)]⟩,
  ⟨138, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨139, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨140, [(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨141, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨142, [(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨143, [(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨144, [(200,208),(208,224),(224,232)]⟩,
  ⟨145, [(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨146, [(200,204),(204,208),(208,216),(216,224)]⟩,
  ⟨147, [(208,212),(212,216)]⟩,
  ⟨169, [(252,256),(256,260),(260,264)]⟩,
  ⟨170, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨171, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨172, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨173, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨174, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨175, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨176, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨177, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨178, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨179, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨180, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨181, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨182, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨183, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨184, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨185, [(280,284),(284,288),(288,292)]⟩,
  ⟨187, [(220,224),(224,228)]⟩,
  ⟨188, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨189, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨190, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨193, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨194, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨196, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨197, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨198, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨199, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨200, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨201, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨202, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨203, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨204, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨205, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨206, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨207, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨208, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨209, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨210, [(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨211, [(96,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,296)]⟩,
  ⟨212, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨213, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨214, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨215, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨225, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨227, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨228, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨230, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨236, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨237, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨238, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨239, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨240, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨241, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨242, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨244, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨245, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨246, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨247, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨249, [(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨250, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨251, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨252, [(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨253, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨254, [(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨255, [(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 180 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨1, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨2, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨4, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨5, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨6, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨7, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨8, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨9, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨10, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨11, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨12, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨13, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨14, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨15, [(188,192),(192,256),(256,264)]⟩,
  ⟨16, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨17, [(188,192),(192,256),(256,260)]⟩,
  ⟨18, [(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨19, [(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨20, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨21, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨22, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨23, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨24, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨25, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨26, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨27, [(204,208),(208,224),(224,240)]⟩,
  ⟨28, [(208,216),(216,224),(224,240)]⟩,
  ⟨29, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨30, [(212,216),(216,224),(224,232),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨31, [(220,224),(224,228),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨32, [(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨33, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨34, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨35, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨36, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨37, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨38, [(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨39, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨40, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨41, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨44, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨58, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨60, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨65, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨68, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨70, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨72, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨74, [(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨77, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨80, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨82, [(156,160),(160,164),(220,224),(224,232),(232,236)]⟩,
  ⟨83, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨84, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨85, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨86, [(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨87, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨88, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨89, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨90, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨91, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨92, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨93, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨94, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨95, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨96, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨98, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨120, [(184,192),(192,256),(256,264)]⟩,
  ⟨121, [(184,188),(188,192),(192,256),(256,264)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨123, [(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨124, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨131, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨136, [(216,220),(220,224)]⟩,
  ⟨137, [(212,216),(216,224),(224,232)]⟩,
  ⟨138, [(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨139, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨140, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨141, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨142, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨143, [(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨144, [(204,208),(208,216),(216,224)]⟩,
  ⟨145, [(208,212),(212,216)]⟩,
  ⟨167, [(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨168, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨169, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨170, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨171, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨172, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨173, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨174, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨175, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨176, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨177, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨178, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨179, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨180, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨181, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨182, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨183, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨184, [(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨187, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨188, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨192, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨193, [(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨194, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨195, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨196, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨197, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨198, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨199, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨200, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨201, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨202, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨203, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨204, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨205, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨206, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨207, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨208, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨209, [(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨210, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,296)]⟩,
  ⟨211, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨212, [(92,96),(96,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨213, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨214, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨215, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨216, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨220, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨221, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨224, [(68,70),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(68,70),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨226, [(66,68),(68,70),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨229, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(66,68),(68,70),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨236, [(66,68),(68,70),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(68,70),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨238, [(68,70),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(220,224),(224,232)]⟩,
  ⟨239, [(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨240, [(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨241, [(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨242, [(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨243, [(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨244, [(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨245, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨246, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨247, [(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨248, [(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨249, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨250, [(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨251, [(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨252, [(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨253, [(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨254, [(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨255, [(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 188 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨1, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨2, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨3, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨4, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨5, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨6, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨7, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨8, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨9, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨10, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨11, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨12, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨13, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨14, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨15, [(188,192),(192,256),(256,260)]⟩,
  ⟨16, [(190,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨17, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨18, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨19, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨20, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨21, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨22, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨23, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨24, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨25, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨26, [(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨27, [(204,206),(206,208),(208,224),(224,240)]⟩,
  ⟨28, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨29, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨30, [(212,214),(214,216),(216,224),(224,232),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨31, [(218,220),(220,224),(224,228),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨32, [(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨33, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨34, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨35, [(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨36, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨37, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨38, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨39, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨40, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350)]⟩,
  ⟨41, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨42, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨43, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨44, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨53, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨54, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨55, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨57, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨58, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨59, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨60, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨61, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨63, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330),(330,332)]⟩,
  ⟨64, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨65, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨67, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨68, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨69, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨70, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨71, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨72, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨73, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨74, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨75, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨76, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨77, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨78, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨79, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨81, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨82, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(218,220),(220,224),(224,228),(228,232),(232,234),(234,236),(236,238)]⟩,
  ⟨83, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨84, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨85, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨86, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨87, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨88, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨89, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨90, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨91, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨92, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨93, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨94, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨95, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨96, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨98, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨103, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨104, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨107, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨108, [(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(168,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨114, [(172,174),(174,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨115, [(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨116, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨117, [(180,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨118, [(182,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨119, [(186,188),(188,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨120, [(188,192),(192,224),(224,256),(256,258)]⟩,
  ⟨121, [(190,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨122, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨123, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨124, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨125, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨126, [(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨127, [(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨128, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,246)]⟩,
  ⟨129, [(214,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨130, [(218,220),(220,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨131, [(222,224),(224,228),(228,230),(230,232),(232,234)]⟩,
  ⟨137, [(216,218),(218,220),(220,222)]⟩,
  ⟨138, [(212,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,226)]⟩,
  ⟨140, [(208,210),(210,212),(212,216),(216,224),(224,226)]⟩,
  ⟨141, [(210,212),(212,216),(216,220),(220,224)]⟩,
  ⟨142, [(212,214),(214,216),(216,218),(218,220)]⟩,
  ⟨160, [(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨161, [(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨162, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨163, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨164, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨165, [(234,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨166, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨167, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨168, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨169, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨170, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨171, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨172, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨173, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨174, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨175, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨176, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨177, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨178, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨179, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨180, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨181, [(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨182, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨183, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨184, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨185, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨186, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨187, [(216,218),(218,220),(220,224),(224,228),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨188, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨189, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨190, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨191, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨193, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨194, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨195, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨196, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨197, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨198, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨199, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨200, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨201, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨202, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨203, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨204, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨205, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨206, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨207, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨208, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨209, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨210, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨211, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨212, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨214, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨215, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨216, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨217, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨218, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨219, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨220, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨221, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨223, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨224, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨228, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨229, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨238, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨239, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(218,220),(220,224),(224,232),(232,234),(234,236)]⟩,
  ⟨240, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨241, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨242, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨243, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨244, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨245, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨246, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨247, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨248, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨249, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨250, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨251, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨252, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨253, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨254, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨255, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨65536,69632⟩ (sq ⟨65536,69632⟩) (cube ⟨65536,69632⟩) 184 248 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨1, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨2, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨3, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨4, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨5, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293)]⟩,
  ⟨6, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289)]⟩,
  ⟨7, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282),(282,283)]⟩,
  ⟨8, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨9, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276)]⟩,
  ⟨10, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨11, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨12, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨13, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨14, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨15, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨16, [(187,188),(188,190),(190,192),(192,256),(256,260),(260,261)]⟩,
  ⟨17, [(189,190),(190,192),(192,224),(224,240),(240,256),(256,258),(258,259)]⟩,
  ⟨18, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨19, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨20, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨21, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨22, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨23, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨24, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨25, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨26, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨27, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨28, [(204,205),(205,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨29, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,237),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨30, [(210,211),(211,212),(212,214),(214,216),(216,224),(224,232),(232,233),(233,234),(285,286),(286,287),(287,288),(288,289),(289,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨31, [(216,217),(217,218),(218,220),(220,224),(224,228),(228,229),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨32, [(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨33, [(261,262),(262,263),(263,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨34, [(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨35, [(248,249),(249,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨36, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨37, [(236,237),(237,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨38, [(230,231),(231,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨39, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨40, [(221,222),(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨41, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨42, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨43, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨44, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨45, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨46, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨47, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨48, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨49, [(191,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨50, [(188,190),(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨51, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨52, [(183,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨53, [(180,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨54, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨55, [(175,176),(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨56, [(172,173),(173,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨57, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(167,168),(168,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨59, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨60, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨61, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨62, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨65, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨66, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨67, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨68, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨70, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨71, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨72, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨73, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨74, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,293)]⟩,
  ⟨75, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨76, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,283)]⟩,
  ⟨77, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,277),(277,278)]⟩,
  ⟨78, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨79, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨80, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨81, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(212,213),(213,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249),(249,250)]⟩,
  ⟨82, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(217,218),(218,220),(220,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨83, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175)]⟩,
  ⟨84, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181)]⟩,
  ⟨85, [(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188)]⟩,
  ⟨86, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,191),(191,192),(192,193),(193,194),(194,195)]⟩,
  ⟨87, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204)]⟩,
  ⟨88, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,211),(211,212)]⟩,
  ⟨89, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨90, [(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨91, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨92, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨93, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨94, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨95, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨96, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,241)]⟩,
  ⟨97, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨98, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨99, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨100, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨102, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨103, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨106, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨107, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨108, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,257)]⟩,
  ⟨110, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,257)]⟩,
  ⟨111, [(167,168),(168,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨112, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨113, [(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨114, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨115, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,257),(257,258)]⟩,
  ⟨116, [(179,180),(180,184),(184,192),(192,224),(224,256),(256,257)]⟩,
  ⟨117, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,257)]⟩,
  ⟨118, [(184,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨119, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨120, [(189,190),(190,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨121, [(191,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨122, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨123, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨124, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨125, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨126, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨127, [(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨128, [(211,212),(212,216),(216,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨129, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241),(241,242)]⟩,
  ⟨130, [(219,220),(220,224),(224,232),(232,234),(234,236),(236,237),(237,238)]⟩,
  ⟨137, [(215,216),(216,218),(218,220),(220,222),(222,223)]⟩,
  ⟨138, [(211,212),(212,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨139, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,226),(226,227)]⟩,
  ⟨140, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,226),(226,227)]⟩,
  ⟨141, [(207,208),(208,210),(210,212),(212,216),(216,220),(220,224),(224,225)]⟩,
  ⟨142, [(209,210),(210,211),(211,212),(212,214),(214,216),(216,218),(218,220)]⟩,
  ⟨161, [(249,250),(250,251),(251,252),(252,253),(253,254),(254,255),(255,256),(256,257),(257,258)]⟩,
  ⟨162, [(244,245),(245,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264)]⟩,
  ⟨163, [(241,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,267),(267,268)]⟩,
  ⟨164, [(239,240),(240,241),(241,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272)]⟩,
  ⟨165, [(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨166, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,277)]⟩,
  ⟨167, [(237,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280)]⟩,
  ⟨168, [(236,237),(237,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨169, [(235,236),(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨170, [(235,236),(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨171, [(235,236),(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨172, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨173, [(236,237),(237,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨174, [(236,237),(237,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,293)]⟩,
  ⟨175, [(236,237),(237,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨176, [(237,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨177, [(237,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨178, [(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨179, [(241,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨180, [(243,244),(244,245),(245,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨181, [(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨182, [(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨183, [(256,257),(257,258),(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨184, [(261,262),(262,263),(263,264),(264,265),(265,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨185, [(267,268),(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨186, [(275,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨187, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,228),(228,229),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293)]⟩,
  ⟨188, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨189, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨190, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨191, [(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨192, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨193, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨194, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨195, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨196, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨197, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨198, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275)]⟩,
  ⟨199, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293)]⟩,
  ⟨200, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293)]⟩,
  ⟨201, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292),(292,293)]⟩,
  ⟨202, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨203, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨204, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨205, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨206, [(109,110),(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨207, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨208, [(102,103),(103,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨209, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨210, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨211, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨212, [(90,91),(91,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨213, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨214, [(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291),(291,292)]⟩,
  ⟨215, [(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨216, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨217, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,285),(285,286)]⟩,
  ⟨218, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,283),(283,284)]⟩,
  ⟨219, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,281)]⟩,
  ⟨220, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨221, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276),(276,277)]⟩,
  ⟨222, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨224, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨225, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,265),(265,266)]⟩,
  ⟨226, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨227, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨228, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨229, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨230, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨231, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨232, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨233, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,237)]⟩,
  ⟨234, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨236, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,213)]⟩,
  ⟨237, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨238, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨239, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204),(204,205),(216,217),(217,218),(218,220),(220,224),(224,232),(232,234),(234,236),(236,237)]⟩,
  ⟨240, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,243),(243,244)]⟩,
  ⟨241, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨242, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨243, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨244, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨245, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,261),(261,262)]⟩,
  ⟨246, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨247, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨248, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨249, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨250, [(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨251, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨252, [(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨253, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨254, [(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨255, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 184 248 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : f ≤ ((65536:ℝ)/65536)
  · have hL0 : f ∈ Icc ((32768:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hf.1,hcut0⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 240| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 184 240 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 240| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 184 240 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : f ≤ ((57344:ℝ)/65536)
      · have hL2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 240| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 184 240 8 16 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : β ≤ ((240:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut3⟩
          have A : |α-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 184 232 8 8 57344 65536 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
        · have hR3 : β ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hb.2⟩
          have A : |α-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 248| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 184 248 8 8 57344 65536 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut0).le,hf.2⟩
    by_cases hcut1 : β ≤ ((240:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : f ≤ ((69632:ℝ)/65536)
      · have hL2 : f ∈ Icc ((65536:ℝ)/65536) ((69632:ℝ)/65536) := ⟨hR0.1,hcut2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨65536,69632⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 184 232 8 8 65536 69632 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : α ≤ ((184:ℝ)*(Real.pi/512))
        · have hL3 : α ∈ Icc ((176:ℝ)*(Real.pi/512)) ((184:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut3⟩
          have A : |α-angle 180| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 180 232 4 8 69632 73728 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
        · have hR3 : α ∈ Icc ((184:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,ha.2⟩
          have A : |α-angle 188| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 188 232 4 8 69632 73728 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
    · have hR1 : β ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : f ≤ ((69632:ℝ)/65536)
      · have hL2 : f ∈ Icc ((65536:ℝ)/65536) ((69632:ℝ)/65536) := ⟨hR0.1,hcut2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨65536,69632⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 184 248 8 8 65536 69632 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
      · have hR2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 184 248 8 8 69632 73728 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
