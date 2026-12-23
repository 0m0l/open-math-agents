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
  ⟨0, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨3, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨5, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨6, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨7, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨8, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨9, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨10, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨11, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨12, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨13, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨14, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨15, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨16, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨17, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨20, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨21, [(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨22, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(208,224),(224,240)]⟩,
  ⟨31, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨33, [(216,224),(224,232)]⟩,
  ⟨35, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨36, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨37, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨38, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨39, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨40, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨41, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨42, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨43, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨44, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨45, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨46, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨47, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨48, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨49, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨58, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨61, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨67, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨72, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨73, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨74, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨76, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨79, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨81, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨82, [(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨83, [(148,150),(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨84, [(146,148),(148,150),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨85, [(144,146),(146,148),(156,160),(160,164),(164,168)]⟩,
  ⟨86, [(142,144),(144,146),(146,148),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨87, [(142,144),(144,146),(146,148),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨88, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨89, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨90, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨96, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨119, [(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨120, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨129, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨134, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨135, [(224,228),(228,232),(232,236),(236,240)]⟩,
  ⟨138, [(220,224)]⟩,
  ⟨139, [(212,216),(216,224),(224,232)]⟩,
  ⟨140, [(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨141, [(204,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨142, [(200,208),(208,224),(224,232),(232,240),(240,244)]⟩,
  ⟨143, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨144, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨145, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨146, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨147, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨148, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨150, [(196,200),(200,208),(208,216),(216,220)]⟩,
  ⟨151, [(204,208),(208,212)]⟩,
  ⟨175, [(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨176, [(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨177, [(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨178, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨179, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨180, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨181, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨182, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨183, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨184, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨185, [(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨186, [(280,284),(284,288),(288,292)]⟩,
  ⟨189, [(212,216),(216,224),(224,232)]⟩,
  ⟨190, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨200, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨203, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨204, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨205, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨206, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨207, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨208, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨209, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨210, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨211, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨212, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨213, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨214, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨215, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨216, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨217, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨218, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨219, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨224, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨226, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨227, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨230, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨231, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨232, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨240, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(220,224),(224,228)]⟩,
  ⟨241, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨248, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨251, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨253, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨254, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 164 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨1, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨3, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨4, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨5, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨6, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨7, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨8, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨11, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨12, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨13, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨17, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨18, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨21, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨22, [(190,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨23, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨24, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨25, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨26, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨28, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨29, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(204,208),(208,224),(224,240)]⟩,
  ⟨31, [(206,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨32, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨33, [(214,216),(216,224),(224,232)]⟩,
  ⟨35, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨36, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨37, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨38, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨39, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨40, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨41, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨42, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨43, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨44, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨45, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨46, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨47, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨48, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨49, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(180,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨60, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨61, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨67, [(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨68, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨70, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨72, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨73, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨74, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨76, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨79, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨81, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨82, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨83, [(158,160),(160,162),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨84, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(214,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨85, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨86, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨87, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨88, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨89, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨90, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨91, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨93, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨108, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(172,174),(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(188,192),(192,256),(256,264)]⟩,
  ⟨125, [(190,192),(192,224),(224,256),(256,264)]⟩,
  ⟨126, [(192,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨128, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨129, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨132, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨133, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨134, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨138, [(214,216),(220,224)]⟩,
  ⟨139, [(208,210),(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨140, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨141, [(200,202),(202,204),(204,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨142, [(198,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨143, [(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨144, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨145, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨146, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨147, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨148, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨149, [(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨150, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,220)]⟩,
  ⟨151, [(198,200),(200,202),(202,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨189, [(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨190, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨200, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨203, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨204, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨205, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨206, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨208, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨209, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨210, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨211, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨212, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨214, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨215, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨217, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨218, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨224, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨230, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨231, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨238, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(220,224),(224,228)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨247, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨248, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨251, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨252, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨253, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨254, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨255, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 164 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨1, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨3, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨4, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨5, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨6, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨7, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨8, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨10, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨12, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨13, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨14, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨17, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨18, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨20, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨21, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨22, [(188,190),(190,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨23, [(190,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨24, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨25, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨26, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨27, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨29, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨30, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨31, [(204,206),(206,208),(208,216),(216,224),(224,240),(240,242)]⟩,
  ⟨32, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨33, [(214,216),(216,224),(224,232)]⟩,
  ⟨35, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨36, [(266,268),(268,270),(270,272),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨37, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨38, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨39, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨40, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨41, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨42, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨43, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨44, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨45, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨46, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨47, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨61, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨62, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨66, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨67, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨68, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨70, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨71, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨73, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨74, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨75, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨76, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨77, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨78, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨79, [(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨80, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨81, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨82, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨83, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨84, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨85, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(222,224),(224,226)]⟩,
  ⟨86, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨87, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨88, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨89, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨90, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨91, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨92, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨93, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨94, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨95, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨98, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨102, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨104, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨107, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨108, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨110, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨114, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨115, [(168,172),(172,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨116, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨121, [(182,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨123, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨124, [(188,190),(190,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨125, [(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨128, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨129, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨130, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨133, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨134, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨135, [(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨138, [(214,216),(216,218),(218,220),(220,224),(224,226)]⟩,
  ⟨139, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232)]⟩,
  ⟨140, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨141, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246)]⟩,
  ⟨142, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246)]⟩,
  ⟨143, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨144, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨145, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨146, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨147, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨148, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨149, [(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨150, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,220)]⟩,
  ⟨151, [(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨181, [(266,268),(268,270),(270,272)]⟩,
  ⟨182, [(266,268),(268,270)]⟩,
  ⟨183, [(268,270)]⟩,
  ⟨189, [(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨190, [(198,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨191, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨192, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨195, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨196, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨197, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨198, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨199, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨200, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨201, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨202, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨204, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨206, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨207, [(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨210, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨214, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨226, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨228, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨229, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨231, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨232, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨241, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨242, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨245, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨246, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨247, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨248, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨249, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨251, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨252, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨253, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨254, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨255, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 164 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨1, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨2, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨3, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨5, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨6, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨7, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨8, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨9, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨10, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨11, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨12, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨13, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨14, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨15, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨16, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨17, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨18, [(188,192),(192,256),(256,264)]⟩,
  ⟨19, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨20, [(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨21, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨22, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨27, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(204,208),(208,224),(224,240)]⟩,
  ⟨30, [(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨31, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(216,224),(224,232)]⟩,
  ⟨33, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨34, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨35, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨36, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨37, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨38, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨39, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨40, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨41, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨42, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨43, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨44, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨46, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨48, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨49, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(176,184),(184,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨58, [(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨59, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨61, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨66, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨71, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨72, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨73, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨75, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨76, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨77, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨79, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨84, [(156,160),(160,164),(164,168),(220,224),(224,228)]⟩,
  ⟨85, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨86, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨87, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨88, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨89, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨90, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨91, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨92, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨93, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(192,224),(224,256),(256,264)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨128, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨133, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨134, [(224,228),(228,232),(232,236),(236,240),(240,244)]⟩,
  ⟨138, [(212,216),(216,224),(224,228)]⟩,
  ⟨139, [(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨140, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨141, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨142, [(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨143, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨144, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨145, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨146, [(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨147, [(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨148, [(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨149, [(204,208),(208,212)]⟩,
  ⟨172, [(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨173, [(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨174, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨175, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨176, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨177, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨178, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨179, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨180, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨181, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨182, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨183, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨184, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨185, [(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨186, [(284,288)]⟩,
  ⟨188, [(216,220),(220,224),(224,228)]⟩,
  ⟨189, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨191, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨197, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨198, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨199, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨201, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨202, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨203, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨204, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨205, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨206, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨207, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨208, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨209, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨210, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨211, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨212, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨214, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨215, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨216, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨217, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨218, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨226, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨238, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨240, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨241, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,216),(216,224),(224,240),(240,244)]⟩,
  ⟨242, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨247, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨251, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨252, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨253, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨254, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨255, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 172 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨1, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨4, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨5, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨6, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨7, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨8, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨9, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨10, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨11, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨16, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨17, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨18, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨19, [(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨20, [(188,192),(192,256),(256,260)]⟩,
  ⟨21, [(190,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨22, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨23, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨24, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨27, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(202,204),(204,208),(208,224),(224,240)]⟩,
  ⟨30, [(204,206),(206,208),(208,216),(216,224),(224,240)]⟩,
  ⟨31, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(216,224),(224,232)]⟩,
  ⟨33, [(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨34, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨35, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨36, [(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨37, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨38, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨39, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨40, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨42, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨43, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨44, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨53, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨60, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨61, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨67, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨76, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨77, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨79, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(156,158),(158,160),(160,162),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨84, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(220,224),(224,228)]⟩,
  ⟨85, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨86, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨87, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨88, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨89, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨90, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(158,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨121, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨122, [(184,192),(192,256),(256,264)]⟩,
  ⟨123, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨124, [(190,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨125, [(192,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨128, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨130, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨132, [(216,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨133, [(220,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨134, [(224,228),(228,232),(232,236)]⟩,
  ⟨138, [(212,216),(216,224),(224,228)]⟩,
  ⟨139, [(206,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨140, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨141, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨142, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨143, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨144, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨146, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨147, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨148, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,220)]⟩,
  ⟨149, [(200,202),(202,204),(204,208),(208,212)]⟩,
  ⟨179, [(264,268),(268,272),(272,276)]⟩,
  ⟨180, [(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨181, [(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨182, [(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨183, [(276,280),(280,284)]⟩,
  ⟨188, [(216,220),(220,224),(224,228)]⟩,
  ⟨189, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨194, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨197, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨198, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨199, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨200, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨201, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨202, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨203, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨204, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨205, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨206, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨207, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨208, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨209, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨210, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨211, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨212, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨214, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨215, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨225, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(224,228)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(216,224),(224,232),(232,236)]⟩,
  ⟨241, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨252, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨253, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨254, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨255, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 172 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨4, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨5, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨6, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨7, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨8, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨9, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨10, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨11, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨13, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨17, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨18, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨19, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨21, [(188,190),(190,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨22, [(190,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨24, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨26, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨28, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨29, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(204,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨31, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨32, [(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨33, [(222,224),(224,226),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨34, [(272,274),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨35, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨36, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨37, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨38, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨39, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨40, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨42, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨43, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨44, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨50, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨52, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨53, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨55, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(180,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨61, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨67, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨68, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨70, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨72, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨76, [(184,186),(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨79, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨82, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨83, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨84, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨85, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨86, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨87, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨88, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨89, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨90, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨91, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨92, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨93, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨96, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨97, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨99, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨101, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨103, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨104, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨107, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨108, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨110, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨113, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨114, [(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨117, [(174,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨118, [(176,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨120, [(180,182),(182,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨121, [(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨122, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨123, [(188,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨124, [(190,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨125, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨128, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨132, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨133, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨134, [(224,228),(228,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨137, [(218,220),(220,222)]⟩,
  ⟨138, [(210,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨139, [(206,208),(208,216),(216,224),(224,232),(232,234),(234,236),(236,238),(240,242)]⟩,
  ⟨140, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨141, [(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨142, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨143, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨144, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨146, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨147, [(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨148, [(194,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,222)]⟩,
  ⟨149, [(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨177, [(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨178, [(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨179, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨180, [(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨181, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨182, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨183, [(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨184, [(270,272),(272,274)]⟩,
  ⟨188, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨189, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨193, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨194, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨196, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨197, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨198, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨199, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨200, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨201, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨202, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨203, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨204, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨205, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨206, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨209, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨210, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨214, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨216, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨221, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨222, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨225, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨226, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨227, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨228, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨229, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(222,224),(224,228),(228,230)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,240),(240,244),(244,246)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨247, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨248, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨249, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨251, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨253, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨254, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 172 232 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨1, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342)]⟩,
  ⟨2, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨3, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨4, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨5, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨6, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨7, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨8, [(178,179),(179,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,297),(297,298),(298,299),(299,300),(300,301),(301,302)]⟩,
  ⟨9, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297)]⟩,
  ⟨10, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,285),(285,286),(286,287),(287,288)]⟩,
  ⟨11, [(180,181),(181,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨12, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨13, [(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276)]⟩,
  ⟨14, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨15, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨16, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨17, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨18, [(187,188),(188,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨19, [(189,190),(190,192),(192,224),(224,240),(240,256),(256,258),(258,260),(260,261)]⟩,
  ⟨20, [(191,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨21, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨22, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨23, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨24, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨25, [(198,199),(199,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨26, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨27, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨28, [(202,204),(204,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨29, [(203,204),(204,206),(206,208),(208,224),(224,240),(240,241)]⟩,
  ⟨30, [(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨31, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨32, [(212,213),(213,214),(214,216),(216,224),(224,232),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,301),(301,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨33, [(221,222),(222,224),(224,226),(281,282),(282,283),(283,284),(284,285),(285,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨34, [(272,273),(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨35, [(264,265),(265,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨36, [(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨37, [(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨38, [(245,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨39, [(239,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨40, [(233,234),(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨41, [(228,229),(229,230),(230,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨42, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨43, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨44, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350)]⟩,
  ⟨45, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨46, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨47, [(205,206),(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨48, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨49, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨52, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨53, [(187,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨54, [(185,186),(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨55, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨56, [(179,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨57, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,346)]⟩,
  ⟨59, [(171,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨60, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨61, [(167,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨63, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨65, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨66, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨67, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨71, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨72, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨73, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,299)]⟩,
  ⟨75, [(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295)]⟩,
  ⟨76, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291)]⟩,
  ⟨77, [(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,285),(285,286)]⟩,
  ⟨78, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(190,191),(191,192),(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨79, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨80, [(201,202),(202,203),(203,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨81, [(206,207),(207,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263)]⟩,
  ⟨82, [(210,211),(211,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨83, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,245),(245,246)]⟩,
  ⟨84, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(220,224),(224,228),(228,230),(230,232),(232,233)]⟩,
  ⟨85, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178)]⟩,
  ⟨86, [(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185)]⟩,
  ⟨87, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189),(189,190),(190,191)]⟩,
  ⟨88, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,197),(197,198),(198,199),(199,200)]⟩,
  ⟨89, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,207),(207,208),(208,209)]⟩,
  ⟨90, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,215),(215,216)]⟩,
  ⟨91, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,221)]⟩,
  ⟨92, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨93, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨94, [(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨95, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨97, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,241)]⟩,
  ⟨98, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨100, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(146,147),(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨102, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨103, [(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨105, [(152,153),(153,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨106, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨107, [(156,157),(157,158),(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨108, [(158,159),(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,257)]⟩,
  ⟨109, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,258),(258,259)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(168,172),(172,176),(176,192),(192,256),(256,260),(260,261)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,261)]⟩,
  ⟨115, [(172,173),(173,174),(174,176),(176,192),(192,256),(256,260),(260,261)]⟩,
  ⟨116, [(175,176),(176,184),(184,192),(192,256),(256,260),(260,261)]⟩,
  ⟨117, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,260),(260,261)]⟩,
  ⟨118, [(179,180),(180,184),(184,192),(192,256),(256,260),(260,261)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,256),(256,260),(260,261)]⟩,
  ⟨120, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨121, [(187,188),(188,192),(192,224),(224,256),(256,258),(258,259),(259,260)]⟩,
  ⟨122, [(189,190),(190,192),(192,208),(208,224),(224,240),(240,256),(256,258),(258,259)]⟩,
  ⟨123, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨124, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨125, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨127, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨128, [(206,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨129, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,251)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,246),(246,247),(247,248),(248,249)]⟩,
  ⟨131, [(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,245),(245,246)]⟩,
  ⟨132, [(220,224),(224,232),(232,236),(236,238),(238,239),(239,240),(240,241),(241,242)]⟩,
  ⟨138, [(217,218),(218,219),(219,220),(220,221),(221,222)]⟩,
  ⟨139, [(211,212),(212,214),(214,216),(216,220),(220,224),(224,226),(226,227)]⟩,
  ⟨140, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨141, [(204,205),(205,206),(206,208),(208,212),(212,216),(216,224),(224,228),(228,230),(230,232)]⟩,
  ⟨142, [(202,203),(203,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨143, [(201,202),(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨144, [(201,202),(202,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨145, [(201,202),(202,204),(204,208),(208,212),(212,216),(216,220),(220,224),(224,225)]⟩,
  ⟨146, [(204,205),(205,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,219)]⟩,
  ⟨166, [(251,252),(252,253),(253,254),(254,255),(255,256),(256,257),(257,258),(258,259),(259,260),(260,261),(261,262),(262,263),(263,264)]⟩,
  ⟨167, [(248,249),(249,250),(250,251),(251,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,265),(265,266),(266,267),(267,268),(268,269)]⟩,
  ⟨168, [(246,247),(247,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨169, [(244,245),(245,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨170, [(243,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280)]⟩,
  ⟨171, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨172, [(241,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨173, [(241,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨174, [(241,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨175, [(241,242),(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨176, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨177, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,293),(293,294),(294,295)]⟩,
  ⟨178, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,297),(297,298)]⟩,
  ⟨179, [(242,243),(243,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,299),(299,300),(300,301)]⟩,
  ⟨180, [(243,244),(244,245),(245,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,301)]⟩,
  ⟨181, [(245,246),(246,247),(247,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨182, [(248,249),(249,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨183, [(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨184, [(255,256),(256,257),(257,258),(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨185, [(260,261),(261,262),(262,263),(263,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨186, [(265,266),(266,267),(267,268),(268,269),(269,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨187, [(271,272),(272,273),(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨188, [(279,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,301)]⟩,
  ⟨189, [(209,210),(210,212),(212,214),(214,216),(216,224),(224,232),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299),(299,300),(300,301)]⟩,
  ⟨190, [(199,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,237)]⟩,
  ⟨191, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241)]⟩,
  ⟨192, [(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨193, [(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨194, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨195, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨196, [(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨197, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨198, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨199, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨200, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275)]⟩,
  ⟨201, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨202, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨203, [(128,129),(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296)]⟩,
  ⟨204, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,291),(291,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298)]⟩,
  ⟨205, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,293),(293,294),(294,295),(295,296),(296,297),(297,298),(298,299)]⟩,
  ⟨206, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295),(295,296),(296,297),(297,298),(298,299)]⟩,
  ⟨207, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296),(296,297),(297,298),(298,299),(299,300)]⟩,
  ⟨208, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,297),(297,298),(298,299),(299,300)]⟩,
  ⟨209, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297),(297,298),(298,299)]⟩,
  ⟨210, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297),(297,298),(298,299)]⟩,
  ⟨211, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297),(297,298)]⟩,
  ⟨212, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297),(297,298)]⟩,
  ⟨213, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295),(295,296)]⟩,
  ⟨214, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295)]⟩,
  ⟨215, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292),(292,293)]⟩,
  ⟨216, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291),(291,292)]⟩,
  ⟨217, [(82,83),(83,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨218, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨219, [(78,79),(79,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,285),(285,286)]⟩,
  ⟨220, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,283),(283,284)]⟩,
  ⟨221, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,281),(281,282)]⟩,
  ⟨222, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨223, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276),(276,277)]⟩,
  ⟨224, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨225, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨226, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨227, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨228, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨229, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,259),(259,260)]⟩,
  ⟨230, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨231, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨232, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨233, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨234, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨235, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,237)]⟩,
  ⟨236, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨237, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨238, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211)]⟩,
  ⟨239, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,207),(207,208)]⟩,
  ⟨240, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,207),(207,208),(220,224),(224,228),(228,230),(230,231),(231,232)]⟩,
  ⟨241, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,207),(207,208),(208,209),(209,210),(210,211),(211,212),(212,213),(213,214),(214,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨242, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,245),(245,246)]⟩,
  ⟨243, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨244, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨246, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨247, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,263)]⟩,
  ⟨248, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨249, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨250, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨251, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨252, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨253, [(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨254, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨255, [(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 168 248 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨4, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨5, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨6, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨7, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨8, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨9, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨10, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨11, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨12, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨13, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨14, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨15, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨16, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨17, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨19, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨20, [(188,192),(192,256),(256,260)]⟩,
  ⟨21, [(192,256),(256,260)]⟩,
  ⟨22, [(192,224),(224,240),(240,256)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨28, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(204,208),(208,224),(224,240)]⟩,
  ⟨31, [(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨32, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨33, [(216,224),(224,232),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨34, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨35, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨36, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨37, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨38, [(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨39, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨40, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨42, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨43, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨44, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨45, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨48, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨49, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨50, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨51, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨52, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨53, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨54, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨55, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨61, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨62, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,340)]⟩,
  ⟨63, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(160,162),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨67, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨68, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨70, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(152,154),(154,156),(156,158),(158,160),(160,162),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨73, [(152,154),(154,156),(156,158),(158,160),(160,162),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨74, [(154,156),(156,158),(158,160),(160,162),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨75, [(154,156),(156,158),(158,160),(160,162),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨76, [(156,158),(158,160),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨77, [(158,160),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨78, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨79, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨80, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨81, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨82, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨83, [(152,154),(154,156),(156,158),(158,160),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨84, [(150,152),(152,154),(154,156),(156,158),(158,160),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨85, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160)]⟩,
  ⟨86, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172)]⟩,
  ⟨87, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨88, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨89, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨90, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨91, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨93, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨108, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨110, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(176,192),(192,256),(256,260)]⟩,
  ⟨118, [(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨120, [(184,192),(192,256),(256,260)]⟩,
  ⟨121, [(184,192),(192,256),(256,260)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨123, [(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨124, [(192,208),(208,224),(224,256),(256,260)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨132, [(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨133, [(220,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨134, [(224,228),(228,232),(232,236)]⟩,
  ⟨139, [(212,216),(216,224),(224,228)]⟩,
  ⟨140, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨141, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨142, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨143, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨144, [(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨145, [(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨146, [(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨147, [(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨148, [(204,208),(208,212),(212,216)]⟩,
  ⟨166, [(252,256),(256,260)]⟩,
  ⟨167, [(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨168, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨169, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨170, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨171, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨172, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨173, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨174, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨175, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨176, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨177, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨178, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨179, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨180, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨181, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨182, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨183, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨184, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨185, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨186, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨187, [(284,288),(288,292),(292,296)]⟩,
  ⟨189, [(212,216),(216,224),(224,232)]⟩,
  ⟨190, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨197, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨200, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨203, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨204, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨205, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨206, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨207, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨208, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨209, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨210, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨211, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨212, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨214, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨215, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨216, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨217, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨218, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨226, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨232, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(220,224),(224,228)]⟩,
  ⟨241, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨246, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨248, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨249, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨250, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨252, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨253, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨254, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨255, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 164 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨1, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨2, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨3, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨4, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨5, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨6, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨7, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨8, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨9, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨10, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨11, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨12, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨13, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨14, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨15, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨16, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨17, [(184,188),(188,192),(192,256),(256,264)]⟩,
  ⟨18, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨19, [(188,192),(192,256),(256,260)]⟩,
  ⟨20, [(192,256),(256,260)]⟩,
  ⟨21, [(192,224),(224,240),(240,256)]⟩,
  ⟨22, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨27, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨28, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(204,208),(208,224),(224,240)]⟩,
  ⟨30, [(204,208),(208,216),(216,224),(224,240)]⟩,
  ⟨31, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(216,224),(224,232),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨33, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨34, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨35, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨36, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨37, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨38, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨39, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨40, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨41, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨42, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨44, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352)]⟩,
  ⟨54, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨55, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨56, [(176,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨57, [(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨58, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨59, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨61, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336)]⟩,
  ⟨64, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨67, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨68, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨69, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(152,154),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(152,154),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(152,154),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(152,154),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨76, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨79, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨80, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(152,154),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(148,150),(150,152),(152,154),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨84, [(146,148),(148,150),(150,152),(152,154),(220,224),(224,228)]⟩,
  ⟨85, [(144,146),(146,148),(148,150),(150,152),(152,154),(160,164),(164,168)]⟩,
  ⟨86, [(144,146),(146,148),(148,150),(150,152),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨87, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨88, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨89, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨90, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨108, [(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨118, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨119, [(184,192),(192,256),(256,260)]⟩,
  ⟨120, [(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨121, [(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨123, [(192,208),(208,224),(224,256)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨129, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨131, [(216,224),(224,240),(240,244)]⟩,
  ⟨132, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨133, [(220,224),(224,232),(232,236)]⟩,
  ⟨138, [(216,220),(220,224),(224,228)]⟩,
  ⟨139, [(212,216),(216,224),(224,228)]⟩,
  ⟨140, [(208,216),(216,224),(224,232)]⟩,
  ⟨141, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨142, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨143, [(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨144, [(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨145, [(204,208),(208,216),(216,224)]⟩,
  ⟨146, [(208,212),(212,216)]⟩,
  ⟨164, [(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨165, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨166, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨167, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨168, [(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨169, [(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨170, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨171, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨172, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨173, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨174, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨175, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨176, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨177, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨178, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨179, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨180, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨181, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨182, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨183, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨184, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨185, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨186, [(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨188, [(216,220),(220,224),(224,228)]⟩,
  ⟨189, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨194, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨196, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨197, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨198, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨199, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨201, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨202, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨203, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨204, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨205, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨206, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨207, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨208, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨209, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨210, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨211, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨212, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨214, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨215, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨225, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨230, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨231, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨240, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨241, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨242, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨247, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨248, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨250, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨251, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨252, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨253, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨254, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨255, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 172 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨4, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨5, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨6, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨7, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨8, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨10, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨11, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨12, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨14, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨17, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨18, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨21, [(188,192),(192,256),(256,260)]⟩,
  ⟨22, [(188,190),(190,192),(192,256),(256,260)]⟩,
  ⟨23, [(190,192),(192,208),(208,224),(224,240),(240,256)]⟩,
  ⟨24, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨26, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨27, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨28, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨29, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨30, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨31, [(204,206),(206,208),(208,216),(216,224),(224,240)]⟩,
  ⟨32, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨33, [(212,214),(214,216),(216,224),(224,232),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨34, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨35, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨36, [(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨37, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨38, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨39, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨40, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨41, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨42, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨43, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨44, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨45, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨46, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨47, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨56, [(180,182),(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨57, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨59, [(172,174),(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨62, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨65, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨66, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨67, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨68, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨69, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨70, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨71, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨73, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨74, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨75, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨76, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨77, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨78, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨79, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨80, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨81, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨82, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨83, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨84, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨85, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(222,224),(224,226)]⟩,
  ⟨86, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨87, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨88, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨89, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨90, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨91, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨92, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨93, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨94, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨95, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨97, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨98, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨100, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨102, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨103, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨104, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨105, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨106, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨107, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨108, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨109, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(168,172),(172,176),(176,192),(192,256)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨115, [(172,176),(176,192),(192,256)]⟩,
  ⟨116, [(174,176),(176,192),(192,256)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨119, [(180,182),(182,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨120, [(184,192),(192,224),(224,256)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256)]⟩,
  ⟨122, [(188,192),(192,224),(224,256)]⟩,
  ⟨123, [(190,192),(192,208),(208,224),(224,240),(240,256)]⟩,
  ⟨124, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨126, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨129, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨130, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨132, [(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨133, [(220,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨134, [(224,228),(228,232),(232,234),(234,236),(236,238),(238,240)]⟩,
  ⟨138, [(216,218),(218,220),(220,222),(222,224)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,228)]⟩,
  ⟨140, [(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨141, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨142, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨143, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨144, [(196,198),(198,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨145, [(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨146, [(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨147, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨148, [(200,202),(202,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨167, [(252,254)]⟩,
  ⟨168, [(250,252),(252,254)]⟩,
  ⟨169, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨170, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨171, [(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨172, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨173, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨174, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨175, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨176, [(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨177, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨178, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨179, [(248,250),(250,252),(252,254),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨180, [(250,252),(252,254),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨181, [(250,252),(252,254),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨182, [(252,254),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨183, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨184, [(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨185, [(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨189, [(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨190, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨191, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨192, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨195, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨196, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨197, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨200, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨204, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨205, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨206, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨209, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨210, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨214, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(212,214),(214,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨247, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨248, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨250, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨251, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨253, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨254, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 164 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups10 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨1, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨2, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨3, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨4, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨5, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨6, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨10, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨11, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨12, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨13, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨16, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨17, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264)]⟩,
  ⟨19, [(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨20, [(186,188),(188,192),(192,256),(256,260)]⟩,
  ⟨21, [(188,190),(190,192),(192,256),(256,260)]⟩,
  ⟨22, [(190,192),(192,208),(208,224),(224,240),(240,256)]⟩,
  ⟨23, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨24, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨25, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨27, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨28, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨30, [(202,204),(204,208),(208,224),(224,240)]⟩,
  ⟨31, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨32, [(212,214),(214,216),(216,224),(224,232),(232,234),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨33, [(222,224),(224,226),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨34, [(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨35, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨36, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨37, [(246,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨38, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨39, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨40, [(228,230),(230,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨41, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨42, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨43, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨44, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨45, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨46, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨47, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨48, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨49, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨50, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨51, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨52, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨53, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨54, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨55, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨56, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨57, [(174,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨58, [(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨59, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨62, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨66, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨67, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨68, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨70, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨72, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨73, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨74, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨76, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨79, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨84, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨85, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨86, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨87, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨88, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨89, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨90, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨91, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨92, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨93, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨96, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨98, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨100, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨102, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨104, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨105, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨106, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨107, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨108, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨114, [(172,176),(176,192),(192,256)]⟩,
  ⟨115, [(174,176),(176,192),(192,256)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,224),(224,256)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,256)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,256)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,256)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,256)]⟩,
  ⟨121, [(188,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨122, [(190,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨123, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨125, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨127, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨128, [(206,208),(208,224),(224,240),(240,248)]⟩,
  ⟨129, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨131, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨132, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨133, [(222,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,240)]⟩,
  ⟨138, [(212,214),(214,216),(216,220),(220,224),(224,226)]⟩,
  ⟨139, [(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨140, [(204,206),(206,208),(208,216),(216,224),(224,232)]⟩,
  ⟨141, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨142, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨143, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨144, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨145, [(200,202),(202,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨146, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,218)]⟩,
  ⟨166, [(246,248),(252,256),(256,260),(260,264)]⟩,
  ⟨167, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨168, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨169, [(242,244),(244,246),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨170, [(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨171, [(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨172, [(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨173, [(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨174, [(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨175, [(242,244),(244,246),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨176, [(244,246),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨177, [(244,246),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨178, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨179, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨180, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨181, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨182, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨183, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨184, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨185, [(284,288)]⟩,
  ⟨188, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨189, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨194, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨197, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨198, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨199, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨200, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨201, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨203, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨204, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨205, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨206, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨208, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨209, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨210, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨214, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨221, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨222, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨225, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(222,224),(224,226),(226,228)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨248, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨250, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨252, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨253, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨254, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨255, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds10 : cellGroups10.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 172 248 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted10 : bandsSorted (flattenGroups cellGroups10) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount10 : 25992 ≤ countBands (flattenGroups cellGroups10) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((240:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : α ≤ ((168:ℝ)*(Real.pi/512))
    · have hL1 : α ∈ Icc ((160:ℝ)*(Real.pi/512)) ((168:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut1⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 164| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 164 232 4 8 69632 73728 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((77824:ℝ)/65536)
        · have hL3 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 164| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 164 232 4 8 73728 77824 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
        · have hR3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 164| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 164 232 4 8 77824 81920 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
    · have hR1 : α ∈ Icc ((168:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,ha.2⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 172| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have B : |β-angle 232| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 172 232 4 8 69632 73728 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((77824:ℝ)/65536)
        · have hL3 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 172| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 172 232 4 8 73728 77824 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 172| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 232| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 172 232 4 8 77824 81920 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
  · have hR0 : β ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((77824:ℝ)/65536)
    · have hL1 : f ∈ Icc ((69632:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 248 8 8 69632 73728 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : α ≤ ((168:ℝ)*(Real.pi/512))
        · have hL3 : α ∈ Icc ((160:ℝ)*(Real.pi/512)) ((168:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut3⟩
          have A : |α-angle 164| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have B : |β-angle 248| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 164 248 4 8 73728 77824 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : α ∈ Icc ((168:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,ha.2⟩
          have A : |α-angle 172| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have B : |β-angle 248| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 172 248 4 8 73728 77824 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
    · have hR1 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : α ≤ ((168:ℝ)*(Real.pi/512))
      · have hL2 : α ∈ Icc ((160:ℝ)*(Real.pi/512)) ((168:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut2⟩
        have A : |α-angle 164| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 164 248 4 8 77824 81920 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
      · have hR2 : α ∈ Icc ((168:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,ha.2⟩
        have A : |α-angle 172| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have B : |β-angle 248| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 172 248 4 8 77824 81920 α β f A B F cellGroups10 cellBounds10 cellSorted10 cellCount10
