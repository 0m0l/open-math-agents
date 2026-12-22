import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
  ⟨0, [(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨1, [(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨2, [(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨3, [(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨4, [(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨5, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨6, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨7, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨8, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨9, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨10, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨11, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨12, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨13, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨14, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨15, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨16, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨17, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨18, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨19, [(208,224),(224,240)]⟩,
  ⟨20, [(208,224),(224,240)]⟩,
  ⟨21, [(208,224),(224,240)]⟩,
  ⟨22, [(208,224),(224,232),(232,236)]⟩,
  ⟨23, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨24, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨25, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨26, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨27, [(216,224),(224,232)]⟩,
  ⟨28, [(216,224),(224,232)]⟩,
  ⟨29, [(216,224),(224,232)]⟩,
  ⟨30, [(220,224),(224,232)]⟩,
  ⟨31, [(220,224),(224,228)]⟩,
  ⟨32, [(220,224),(224,228)]⟩,
  ⟨36, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨37, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨38, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨39, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨40, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨41, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨42, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨43, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨45, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨47, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨49, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨50, [(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨51, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨52, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨53, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨54, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨55, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨56, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨57, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨58, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨59, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨60, [(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨61, [(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨62, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨63, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨64, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨65, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨66, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨67, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨68, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨69, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨70, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨71, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨72, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨73, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨74, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨75, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨76, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨77, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨78, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨79, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨80, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨81, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨82, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨83, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(216,224),(224,232),(232,236)]⟩,
  ⟨84, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨85, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨86, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨87, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨88, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨89, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨90, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨91, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨92, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨93, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨94, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨96, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨97, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨98, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨99, [(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨100, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨101, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨102, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨103, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨104, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨105, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨106, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨107, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨108, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨109, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨110, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨111, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨112, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨113, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨114, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨120, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨123, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨124, [(188,192),(192,256),(256,272),(272,280)]⟩,
  ⟨125, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨126, [(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨129, [(204,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨130, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨134, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨135, [(244,248),(248,252)]⟩,
  ⟨139, [(216,220),(220,224),(224,228)]⟩,
  ⟨140, [(216,224),(224,232)]⟩,
  ⟨141, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨142, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨143, [(212,216),(216,224),(224,232)]⟩,
  ⟨144, [(212,216),(216,224),(224,232)]⟩,
  ⟨145, [(212,216),(216,224),(224,228)]⟩,
  ⟨165, [(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨166, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,260)]⟩,
  ⟨167, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨168, [(220,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨169, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨170, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨171, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨172, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨173, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨174, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨175, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨176, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨177, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨178, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨179, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨180, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨181, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨182, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨183, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨184, [(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨185, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨186, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨187, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨188, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨189, [(220,224),(224,228),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨190, [(208,212),(212,216),(216,224),(224,232),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨191, [(204,208),(208,216),(216,224),(224,232),(232,236),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨192, [(196,200),(200,208),(208,224),(224,240),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨193, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨194, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨195, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨196, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨197, [(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨198, [(172,176),(176,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨199, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨200, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨201, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨202, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨203, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨204, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨205, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨206, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨207, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨208, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨209, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨210, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨211, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨212, [(116,118),(118,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨213, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨214, [(112,116),(116,120),(120,128),(128,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨215, [(110,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨216, [(108,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,296)]⟩,
  ⟨217, [(106,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨218, [(104,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨219, [(102,104),(104,108),(108,112),(112,128),(128,192),(192,256),(256,272),(272,288)]⟩,
  ⟨220, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨224, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨226, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨232, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨237, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨238, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨239, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨240, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(220,224),(224,228)]⟩,
  ⟨241, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨242, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨243, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨244, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨245, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨247, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨248, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨249, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨250, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨251, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨252, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨253, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨254, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨255, [(120,122),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 168 240 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨2, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨3, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨4, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨5, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨6, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨7, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨8, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨9, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨10, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨11, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨12, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨13, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨14, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨15, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨16, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨17, [(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨18, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨19, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨20, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨21, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨22, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨23, [(206,208),(208,224),(224,240)]⟩,
  ⟨24, [(208,224),(224,240)]⟩,
  ⟨25, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨26, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨27, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨28, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨29, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨30, [(216,224),(224,232)]⟩,
  ⟨31, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨32, [(218,220),(220,224),(224,228)]⟩,
  ⟨35, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨36, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨37, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306)]⟩,
  ⟨38, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨39, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨40, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨41, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨42, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨43, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨45, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨46, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨50, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨51, [(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨52, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨53, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨54, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨55, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨56, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨57, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨58, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨59, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,324),(324,328)]⟩,
  ⟨60, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨61, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨62, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨63, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨64, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨65, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨66, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨67, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨68, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨69, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨70, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,298),(298,300)]⟩,
  ⟨71, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨72, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨73, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨74, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨75, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨76, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨77, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨78, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨79, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨80, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨81, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨82, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨83, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(216,218),(218,220),(220,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨84, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(222,224),(224,226),(226,228)]⟩,
  ⟨85, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨86, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨87, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨88, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨89, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨90, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨91, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨92, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨93, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨94, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨95, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨96, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨97, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨98, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨99, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨100, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨101, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨102, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨103, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨104, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨105, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨106, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨107, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨108, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨109, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨110, [(152,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨111, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨112, [(156,158),(158,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨113, [(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨114, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨116, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨119, [(174,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨122, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨123, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨125, [(192,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨130, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨132, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨133, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨134, [(222,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258)]⟩,
  ⟨135, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨137, [(242,244),(244,246)]⟩,
  ⟨138, [(240,242),(242,244),(244,246)]⟩,
  ⟨139, [(214,216),(216,220),(220,224),(224,228),(228,230),(240,242),(242,244)]⟩,
  ⟨140, [(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨141, [(210,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨142, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨143, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨144, [(208,210),(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨145, [(210,212),(212,216),(216,224),(224,228)]⟩,
  ⟨146, [(214,216),(216,218),(218,220),(220,222)]⟩,
  ⟨166, [(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨167, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨168, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨169, [(228,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨170, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨171, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨172, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨173, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨174, [(222,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨175, [(222,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨176, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨177, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294)]⟩,
  ⟨178, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨179, [(222,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨180, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨181, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨182, [(228,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨183, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306)]⟩,
  ⟨184, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306)]⟩,
  ⟨185, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306)]⟩,
  ⟨186, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306)]⟩,
  ⟨187, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨188, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306)]⟩,
  ⟨189, [(214,216),(216,220),(220,224),(224,228),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306)]⟩,
  ⟨190, [(206,208),(208,212),(212,216),(216,224),(224,232),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨191, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨192, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨193, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨194, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨195, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨196, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨197, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨198, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨199, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨200, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨201, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨202, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨203, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨204, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨205, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨206, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨207, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨208, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨209, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨210, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨211, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨212, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨213, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨214, [(106,108),(108,112),(112,120),(120,128),(128,192),(192,256),(256,288),(288,296),(296,298),(298,300)]⟩,
  ⟨215, [(104,106),(106,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,296),(296,298)]⟩,
  ⟨216, [(102,104),(104,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,294),(294,296)]⟩,
  ⟨217, [(100,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,294)]⟩,
  ⟨218, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,290)]⟩,
  ⟨219, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨221, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨223, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨224, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨226, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨227, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨230, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨231, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨232, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨233, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨234, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨235, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨237, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨238, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨239, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨240, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(220,224),(224,228),(228,230)]⟩,
  ⟨241, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨243, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨244, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨245, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨247, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨248, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨249, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨250, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨251, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨252, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨253, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨254, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨255, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 168 240 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨1, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨2, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨3, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨4, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨5, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨6, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨7, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨10, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨11, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨12, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨13, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨14, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨15, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨16, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨17, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨18, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨19, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨20, [(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨21, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨22, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨23, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨24, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨25, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨26, [(208,224),(224,240)]⟩,
  ⟨27, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨28, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨29, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨30, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨31, [(216,224),(224,232)]⟩,
  ⟨32, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨36, [(266,268),(268,270),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨37, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨38, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨39, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨40, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨41, [(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨42, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨43, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨44, [(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨46, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨47, [(204,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨48, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨51, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨53, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨54, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨56, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨57, [(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨58, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨59, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨60, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨61, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨62, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨63, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨64, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨65, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨66, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨68, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨69, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨70, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨71, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨72, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨73, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨74, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨75, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨76, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280)]⟩,
  ⟨77, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276)]⟩,
  ⟨78, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨79, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨80, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨81, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨82, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨83, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨84, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(222,224),(224,228),(228,230)]⟩,
  ⟨85, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨86, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨87, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨88, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨89, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨90, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨91, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨92, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨93, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨94, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨95, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨96, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨97, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨98, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨99, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨100, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨101, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨102, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨103, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨104, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨105, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨106, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨107, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨108, [(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨109, [(150,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨110, [(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨111, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨112, [(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨113, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨114, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨115, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨116, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨118, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨125, [(190,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨126, [(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨128, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨129, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨133, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨134, [(222,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨135, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨136, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258)]⟩,
  ⟨137, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨138, [(218,220),(220,224),(224,226),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨139, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨140, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨141, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨142, [(202,204),(204,208),(208,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨143, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244),(244,246)]⟩,
  ⟨144, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨145, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨146, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨147, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨148, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨149, [(204,206),(206,208),(208,212),(212,216),(216,220)]⟩,
  ⟨169, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨170, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨171, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨172, [(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨173, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨174, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨175, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨176, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨177, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨178, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨179, [(232,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨180, [(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨181, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨182, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨183, [(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨184, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨185, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨186, [(262,264),(264,266),(266,268),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨187, [(266,268),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨188, [(288,292),(292,296)]⟩,
  ⟨189, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨190, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨191, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨192, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨193, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨194, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨195, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨196, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨197, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨198, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,272),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨199, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨200, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨201, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨202, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨203, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨204, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨205, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨206, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨207, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨208, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨209, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨210, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨211, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨212, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨213, [(104,106),(106,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨214, [(102,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,296)]⟩,
  ⟨215, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨216, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨217, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨218, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨219, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨226, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨229, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨230, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨231, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨232, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨237, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨238, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨239, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨240, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(220,224),(224,228),(228,230)]⟩,
  ⟨241, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨243, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨246, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨247, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨248, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨249, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨250, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨251, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨252, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨253, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨254, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨255, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 168 232 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨2, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨3, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨4, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨5, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨6, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨7, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨8, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨9, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨10, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨11, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨12, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨13, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨14, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨15, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨16, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨17, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨18, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨19, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨20, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨21, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨22, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨23, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨24, [(206,208),(208,224),(224,240)]⟩,
  ⟨25, [(206,208),(208,224),(224,240)]⟩,
  ⟨26, [(208,224),(224,240)]⟩,
  ⟨27, [(208,212),(212,216),(216,224),(224,240)]⟩,
  ⟨28, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨29, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨30, [(212,216),(216,224),(224,232)]⟩,
  ⟨31, [(214,216),(216,224),(224,232)]⟩,
  ⟨32, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨34, [(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨35, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨36, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨37, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨38, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨39, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨40, [(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨41, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨42, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨43, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨44, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨45, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨46, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨47, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨48, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨49, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨50, [(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨51, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨52, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨53, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨54, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨55, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨56, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨57, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨58, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨59, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨60, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨61, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨62, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨63, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨64, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨65, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨66, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨68, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨69, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨70, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨71, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨72, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨73, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨74, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨75, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨76, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280)]⟩,
  ⟨77, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,256),(256,272),(272,276)]⟩,
  ⟨78, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨79, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨80, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨81, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨82, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨83, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨84, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(224,228)]⟩,
  ⟨85, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨86, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨87, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨88, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨89, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨90, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨91, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨92, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨93, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨94, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨95, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨96, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨97, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨98, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨99, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨100, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨101, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨102, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨103, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨104, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨105, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨107, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨108, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨109, [(152,156),(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨110, [(154,156),(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨112, [(158,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨113, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨115, [(166,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨121, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨123, [(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(190,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨128, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨132, [(214,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨133, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨138, [(220,222)]⟩,
  ⟨139, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨141, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨142, [(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨143, [(206,208),(208,216),(216,224),(224,232)]⟩,
  ⟨144, [(206,208),(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨145, [(206,208),(208,212),(212,216),(216,224)]⟩,
  ⟨146, [(210,212),(212,214),(214,216),(216,218),(218,220)]⟩,
  ⟨163, [(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨164, [(232,236),(236,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨165, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨166, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨167, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨168, [(224,232),(232,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨169, [(224,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨170, [(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨171, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨172, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨173, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨174, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨175, [(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨176, [(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨177, [(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨178, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨179, [(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨180, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨181, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨182, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨183, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨184, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨185, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨186, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨187, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨188, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨189, [(214,216),(216,220),(220,224),(224,228),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨190, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨191, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(292,296),(296,300)]⟩,
  ⟨192, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨193, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(288,292),(292,296),(296,300)]⟩,
  ⟨195, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨196, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨197, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨198, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨199, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨200, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨201, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨202, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨203, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨204, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨205, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨206, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨207, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨208, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨209, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨210, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨211, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨212, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨213, [(104,108),(108,112),(112,128),(128,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨214, [(100,102),(102,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,296)]⟩,
  ⟨215, [(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨216, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292)]⟩,
  ⟨217, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨218, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨219, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨226, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨238, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨239, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨240, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(224,228)]⟩,
  ⟨241, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨242, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨243, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨244, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨247, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨248, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨249, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨250, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨251, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨252, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨253, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨254, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨255, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 168 248 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨1, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨2, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨3, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨4, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨5, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨6, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨7, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨8, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨9, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,297)]⟩,
  ⟨10, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293),(293,294)]⟩,
  ⟨11, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287),(287,288)]⟩,
  ⟨12, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨13, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨14, [(187,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨15, [(188,189),(189,190),(190,192),(192,208),(208,224),(224,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨16, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨17, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨18, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨19, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨20, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨21, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨22, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨23, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨24, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨25, [(204,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨26, [(205,206),(206,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨27, [(207,208),(208,224),(224,240),(240,241),(241,242)]⟩,
  ⟨28, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨29, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨30, [(211,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(213,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨32, [(216,218),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨33, [(223,224),(224,225)]⟩,
  ⟨34, [(291,292),(292,293),(293,294),(294,295),(295,296),(296,297)]⟩,
  ⟨35, [(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨36, [(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨37, [(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨38, [(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨39, [(245,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨40, [(238,239),(239,240),(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨41, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨42, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨43, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨44, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨45, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨46, [(211,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨47, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨48, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨49, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨50, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨51, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨52, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨53, [(189,190),(190,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨55, [(183,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨56, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨57, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨58, [(175,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨59, [(172,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨60, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨61, [(167,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨62, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨63, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,324),(324,328)]⟩,
  ⟨64, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨65, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨66, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨67, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨68, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨69, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨70, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨71, [(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨72, [(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,297)]⟩,
  ⟨74, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,293)]⟩,
  ⟨75, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,289)]⟩,
  ⟨76, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,285)]⟩,
  ⟨77, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨78, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨79, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨80, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨81, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(206,207),(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨82, [(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨83, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(216,224),(224,232),(232,236),(236,240),(240,242),(242,243),(243,244)]⟩,
  ⟨84, [(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(221,222),(222,224),(224,228),(228,230),(230,231)]⟩,
  ⟨85, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183),(183,184)]⟩,
  ⟨86, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189),(189,190)]⟩,
  ⟨87, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,193),(193,194),(194,195),(195,196),(196,197)]⟩,
  ⟨88, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,205),(205,206),(206,207)]⟩,
  ⟨89, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,217)]⟩,
  ⟨90, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨91, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨92, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨93, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨94, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨95, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨96, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨97, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨98, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨99, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨100, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨101, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,257)]⟩,
  ⟨102, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨103, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨104, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨105, [(147,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨106, [(148,149),(149,150),(150,152),(152,160),(160,192),(192,256),(256,264),(264,265)]⟩,
  ⟨107, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨108, [(152,154),(154,156),(156,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨109, [(153,154),(154,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(155,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨111, [(157,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨112, [(159,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨113, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨114, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨115, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,273)]⟩,
  ⟨116, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,273)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,273)]⟩,
  ⟨118, [(173,174),(174,176),(176,192),(192,256),(256,264),(264,272),(272,273),(273,274)]⟩,
  ⟨119, [(175,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,273),(273,274)]⟩,
  ⟨120, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,273),(273,274)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,273)]⟩,
  ⟨122, [(183,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨123, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨125, [(191,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨128, [(199,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨129, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,267)]⟩,
  ⟨130, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨131, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,263),(263,264)]⟩,
  ⟨132, [(213,214),(214,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263)]⟩,
  ⟨133, [(217,218),(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260),(260,261)]⟩,
  ⟨134, [(224,226),(226,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,253),(253,254),(254,255),(255,256),(256,257),(257,258),(258,259)]⟩,
  ⟨135, [(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249),(249,250),(250,251),(251,252),(252,253),(253,254),(254,255),(255,256),(256,257)]⟩,
  ⟨136, [(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249),(249,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨137, [(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249),(249,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨138, [(216,217),(217,218),(218,220),(220,224),(224,226),(236,237),(237,238),(238,239),(239,240),(240,242),(242,244),(244,246),(246,247),(247,248),(248,249),(249,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,232),(232,234),(234,235),(235,236),(236,237),(237,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,249),(249,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨140, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,249),(249,250),(250,251),(251,252)]⟩,
  ⟨141, [(203,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,247),(247,248),(248,249),(249,250),(250,251)]⟩,
  ⟨142, [(201,202),(202,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,247),(247,248),(248,249)]⟩,
  ⟨143, [(199,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,243),(243,244),(244,245)]⟩,
  ⟨144, [(197,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240),(240,241),(241,242)]⟩,
  ⟨145, [(197,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨146, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,234)]⟩,
  ⟨147, [(197,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨148, [(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,226)]⟩,
  ⟨149, [(203,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,218)]⟩,
  ⟨173, [(251,252),(252,253),(253,254),(254,255),(255,256),(256,257),(257,258),(258,259),(259,260),(260,261),(261,262),(262,263),(263,264),(264,265),(265,266),(266,267),(267,268)]⟩,
  ⟨174, [(248,249),(249,250),(250,251),(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273)]⟩,
  ⟨175, [(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276)]⟩,
  ⟨176, [(246,247),(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,275),(275,276),(276,277),(277,278),(278,279)]⟩,
  ⟨177, [(245,246),(246,247),(247,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282),(282,283)]⟩,
  ⟨178, [(244,245),(245,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285),(285,286),(286,287)]⟩,
  ⟨179, [(244,245),(245,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289),(289,290)]⟩,
  ⟨180, [(244,245),(245,246),(246,247),(247,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨181, [(246,247),(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,293),(293,294),(294,295),(295,296)]⟩,
  ⟨182, [(249,250),(250,251),(251,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297)]⟩,
  ⟨183, [(253,254),(254,255),(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,297)]⟩,
  ⟨184, [(257,258),(258,259),(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,297)]⟩,
  ⟨185, [(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨186, [(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨187, [(273,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,297)]⟩,
  ⟨188, [(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297)]⟩,
  ⟨189, [(211,212),(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨190, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨191, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨192, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241)]⟩,
  ⟨193, [(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨194, [(179,180),(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨195, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251)]⟩,
  ⟨196, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨197, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨198, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264),(264,265),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297)]⟩,
  ⟨199, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297)]⟩,
  ⟨200, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297)]⟩,
  ⟨201, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,297)]⟩,
  ⟨202, [(140,141),(141,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨203, [(135,136),(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨204, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨205, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨206, [(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨207, [(119,120),(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨208, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨209, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨210, [(108,109),(109,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨211, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨212, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296),(296,298)]⟩,
  ⟨213, [(99,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨214, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨215, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,295)]⟩,
  ⟨216, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292),(292,293)]⟩,
  ⟨217, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,291),(291,292)]⟩,
  ⟨218, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,289),(289,290)]⟩,
  ⟨219, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨220, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,285),(285,286)]⟩,
  ⟨221, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,283),(283,284)]⟩,
  ⟨222, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,281)]⟩,
  ⟨223, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨224, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨225, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,273),(273,274)]⟩,
  ⟨226, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨227, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨228, [(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨229, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨230, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨231, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨232, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨233, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨234, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨235, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨237, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨238, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨239, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211)]⟩,
  ⟨240, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,211),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨241, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨242, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨243, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨246, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,261)]⟩,
  ⟨247, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨248, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨249, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨250, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨251, [(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨252, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨253, [(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨254, [(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277)]⟩,
  ⟨255, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 168 232 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨1, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨2, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨3, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨4, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨5, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨6, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨7, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨8, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨9, [(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨10, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨11, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨12, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨13, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨14, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨15, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨16, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨17, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨18, [(187,188),(188,190),(190,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨19, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨20, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨21, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨22, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨23, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨24, [(198,199),(199,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨25, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨26, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨27, [(203,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨28, [(205,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨29, [(206,207),(207,208),(208,224),(224,240)]⟩,
  ⟨30, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨31, [(210,211),(211,212),(212,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨32, [(214,216),(216,224),(224,232)]⟩,
  ⟨33, [(222,224),(224,226)]⟩,
  ⟨34, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨35, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨36, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨37, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨38, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨39, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨40, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨41, [(233,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨42, [(228,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨43, [(223,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨44, [(219,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨45, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨46, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨47, [(208,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨48, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨49, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨50, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨51, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨52, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨53, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨54, [(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨55, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨56, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨57, [(179,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨58, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨59, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨60, [(171,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨61, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨62, [(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨63, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨65, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨66, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨68, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨69, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨70, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨71, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨72, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨73, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨74, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨75, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨76, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨77, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨78, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨79, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(195,196),(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨81, [(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(206,207),(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨82, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(210,211),(211,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨83, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(214,215),(215,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨84, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(220,224),(224,228),(228,230),(230,231),(231,232),(232,233)]⟩,
  ⟨85, [(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181),(181,182),(182,183)]⟩,
  ⟨86, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,185),(185,186),(186,187),(187,188),(188,189)]⟩,
  ⟨87, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,193),(193,194),(194,195),(195,196)]⟩,
  ⟨88, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,203),(203,204),(204,205)]⟩,
  ⟨89, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨90, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨91, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,225)]⟩,
  ⟨92, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨93, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨94, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨97, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨100, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨102, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨105, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(149,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨108, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨109, [(155,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨111, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨112, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(167,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(171,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨119, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨120, [(179,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨121, [(181,182),(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(186,187),(187,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨124, [(189,190),(190,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨125, [(192,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨126, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨128, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨130, [(207,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨132, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨133, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨134, [(229,230),(230,231),(231,232),(232,233),(233,234),(234,235),(236,238),(238,240),(240,242),(242,244),(244,246)]⟩,
  ⟨138, [(216,218),(218,220),(220,222),(222,224),(224,225)]⟩,
  ⟨139, [(209,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(232,233),(233,234),(234,235)]⟩,
  ⟨140, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨141, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨142, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨143, [(197,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨144, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨145, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨146, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,232),(232,233)]⟩,
  ⟨147, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨148, [(197,198),(198,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨149, [(200,201),(201,202),(202,204),(204,206),(206,208),(208,212),(212,214),(214,216),(216,217),(217,218)]⟩,
  ⟨175, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨176, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨177, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨178, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨179, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨180, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨181, [(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨182, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨183, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨184, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨185, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨186, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨187, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨189, [(209,210),(210,211),(211,212),(212,214),(214,216),(216,224),(224,228),(228,230),(230,232)]⟩,
  ⟨190, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨192, [(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨193, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨195, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨196, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨197, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨198, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨199, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨200, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨201, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨202, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨203, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨204, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨205, [(122,123),(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨206, [(118,119),(119,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨207, [(114,115),(115,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨208, [(110,111),(111,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨209, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨210, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨211, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨212, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨213, [(94,95),(95,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨214, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨215, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨216, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨217, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨218, [(82,83),(83,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨219, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨220, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨221, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨222, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨224, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274)]⟩,
  ⟨225, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨226, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨227, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨228, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨229, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨231, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨232, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨233, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨234, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨235, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨237, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨238, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨239, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210)]⟩,
  ⟨240, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210),(220,224),(224,228),(228,230),(230,231),(231,232)]⟩,
  ⟨241, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨242, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨246, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨247, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨248, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨249, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨250, [(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨251, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨252, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨253, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨254, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨255, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨65536,69632⟩ (sq ⟨65536,69632⟩) (cube ⟨65536,69632⟩) 168 232 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨1, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨2, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨3, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨4, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨5, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨6, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨7, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨8, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨9, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨10, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨11, [(186,187),(187,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨12, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨13, [(189,190),(190,192),(192,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨14, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨15, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨16, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨17, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨18, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨19, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨20, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨21, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨22, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨23, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨24, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨25, [(203,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨26, [(204,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨27, [(205,206),(206,208),(208,224),(224,240)]⟩,
  ⟨28, [(206,207),(207,208),(208,216),(216,224),(224,240)]⟩,
  ⟨29, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨30, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(211,212),(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨32, [(215,216),(216,218),(218,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨33, [(223,224),(224,225),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨34, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨35, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨36, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨37, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨38, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨39, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨40, [(230,231),(231,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨41, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨42, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨43, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨44, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨45, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨46, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨47, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨49, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨50, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨51, [(191,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨52, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨53, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨54, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨55, [(179,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨56, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨57, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨58, [(171,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨59, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨60, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨61, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨62, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨64, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨65, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨67, [(152,153),(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨68, [(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨69, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨70, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨72, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨73, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨74, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨75, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨76, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨77, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨78, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨79, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨80, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(199,200),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨81, [(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(206,207),(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨82, [(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(211,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨83, [(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(215,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨84, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,177),(177,178),(178,179),(179,180),(180,181),(221,222),(222,224),(224,228),(228,230),(230,231),(231,232)]⟩,
  ⟨85, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183),(183,184),(184,185)]⟩,
  ⟨86, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189),(189,190)]⟩,
  ⟨87, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,193),(193,194),(194,195),(195,196),(196,197)]⟩,
  ⟨88, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,205),(205,206),(206,207)]⟩,
  ⟨89, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,217)]⟩,
  ⟨90, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨91, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨92, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨93, [(139,140),(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨94, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨95, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨96, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨98, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨99, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨101, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨102, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨104, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨105, [(149,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨107, [(152,153),(153,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨108, [(154,155),(155,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨109, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨111, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(166,167),(167,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(171,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨120, [(181,182),(182,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨121, [(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨122, [(186,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨123, [(189,190),(190,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨124, [(192,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨125, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨126, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨128, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨129, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨130, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252),(252,254)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨132, [(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨133, [(221,222),(222,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,240),(240,242)]⟩,
  ⟨138, [(217,218),(218,219),(219,220),(220,222)]⟩,
  ⟨139, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨140, [(209,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(232,233)]⟩,
  ⟨141, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,233)]⟩,
  ⟨142, [(204,205),(205,206),(206,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨143, [(203,204),(204,206),(206,208),(208,216),(216,224),(224,232)]⟩,
  ⟨144, [(203,204),(204,206),(206,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨145, [(204,205),(205,206),(206,208),(208,212),(212,216),(216,224),(224,226)]⟩,
  ⟨146, [(206,207),(207,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,220)]⟩,
  ⟨164, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258)]⟩,
  ⟨165, [(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨166, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨167, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨168, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨169, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨170, [(231,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨171, [(230,231),(231,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282)]⟩,
  ⟨172, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨173, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨174, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨175, [(231,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨176, [(231,232),(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨177, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨178, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨179, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨180, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨181, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨182, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨183, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨184, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨185, [(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨186, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨187, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨188, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨189, [(211,212),(212,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨190, [(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨191, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨192, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨193, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨194, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨195, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨196, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨197, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨198, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨199, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨200, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨201, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨202, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨203, [(134,135),(135,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨204, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨205, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨206, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨207, [(118,119),(119,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨208, [(114,115),(115,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨209, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨210, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨211, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨212, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨213, [(98,99),(99,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296),(296,298)]⟩,
  ⟨214, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,294),(294,296)]⟩,
  ⟨215, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨216, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨217, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨218, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨220, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨222, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨224, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨225, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨226, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨227, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨228, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨229, [(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨232, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨233, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨234, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨235, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨238, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨239, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210)]⟩,
  ⟨240, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210),(210,211),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨241, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,211),(211,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,240),(240,244)]⟩,
  ⟨243, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨244, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨246, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨247, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨248, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨249, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨250, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨251, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨252, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨253, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨254, [(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨255, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 168 248 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨2, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨3, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨4, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨5, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨6, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨8, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨9, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨10, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨11, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨12, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨13, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨14, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨15, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨16, [(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨17, [(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨18, [(190,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨19, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨20, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨21, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨22, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨23, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨24, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨25, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨26, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨27, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨29, [(206,208),(208,216),(216,224),(224,240)]⟩,
  ⟨30, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨31, [(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨32, [(214,216),(216,224),(224,232),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨33, [(222,224),(224,226),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨34, [(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨35, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨36, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨37, [(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨38, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨39, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨40, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨41, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨42, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨43, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨44, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨46, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨48, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨49, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨51, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨53, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨54, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346),(346,348)]⟩,
  ⟨57, [(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨58, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨59, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨60, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨61, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨62, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨64, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330),(330,332)]⟩,
  ⟨65, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨66, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨67, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨68, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨69, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨70, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨73, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨75, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨77, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨78, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨79, [(164,166),(166,168),(168,170),(170,172),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨81, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨83, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨84, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(220,224),(224,228),(228,230)]⟩,
  ⟨85, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨86, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨87, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨88, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨89, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨90, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨91, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(140,141),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(140,141),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(140,141),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(140,141),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨96, [(140,141),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨99, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨101, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨103, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨106, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨107, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨110, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(168,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨120, [(184,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨123, [(190,192),(192,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨127, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨131, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨133, [(224,226),(226,228),(228,230),(230,232),(232,234)]⟩,
  ⟨139, [(212,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨140, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨141, [(206,208),(208,212),(212,216),(216,224),(224,228),(228,230),(230,232)]⟩,
  ⟨142, [(204,206),(206,208),(208,216),(216,224),(224,232)]⟩,
  ⟨143, [(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨144, [(202,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨145, [(204,206),(206,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨146, [(206,208),(208,210),(210,212),(212,214),(214,216),(216,218)]⟩,
  ⟨165, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨166, [(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨167, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨168, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨169, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨170, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨171, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨172, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨173, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨174, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨175, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨176, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨177, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨178, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨179, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨180, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨181, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨182, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨183, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨184, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨185, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨186, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨187, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨188, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨189, [(210,212),(212,214),(214,216),(216,224),(224,228),(228,230),(230,232),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨190, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨192, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨193, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨194, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨195, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨196, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨197, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨198, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨199, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨200, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨201, [(138,139),(139,140),(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨202, [(134,135),(135,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨203, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨204, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨205, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨206, [(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨207, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨208, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨209, [(106,107),(107,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨210, [(103,104),(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨211, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨212, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨213, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨214, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨215, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨216, [(86,87),(87,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨217, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨218, [(82,83),(83,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨219, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨220, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨221, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨222, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨225, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨226, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨228, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨229, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨230, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨231, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨234, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨235, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨238, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨239, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨240, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(220,224),(224,228),(228,230)]⟩,
  ⟨241, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,240),(240,244)]⟩,
  ⟨243, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨244, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨246, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨247, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨248, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨249, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨250, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨251, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨252, [(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨253, [(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨254, [(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨255, [(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨65536,69632⟩ (sq ⟨65536,69632⟩) (cube ⟨65536,69632⟩) 168 248 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : f ≤ ((57344:ℝ)/65536)
  · have hL0 : f ∈ Icc ((32768:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hf.1,hcut0⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 240| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 240 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 240| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 168 240 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : β ≤ ((240:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 168 232 8 8 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : β ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hb.2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 168 248 8 8 49152 57344 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
  · have hR0 : f ∈ Icc ((57344:ℝ)/65536) ((69632:ℝ)/65536) := ⟨(lt_of_not_ge hcut0).le,hf.2⟩
    by_cases hcut1 : β ≤ ((240:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : f ≤ ((65536:ℝ)/65536)
      · have hL2 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hR0.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 232 8 8 57344 65536 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
      · have hR2 : f ∈ Icc ((65536:ℝ)/65536) ((69632:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨65536,69632⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 168 232 8 8 65536 69632 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : β ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : f ≤ ((65536:ℝ)/65536)
      · have hL2 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hR0.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 248 8 8 57344 65536 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((65536:ℝ)/65536) ((69632:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨65536,69632⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 168 248 8 8 65536 69632 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
