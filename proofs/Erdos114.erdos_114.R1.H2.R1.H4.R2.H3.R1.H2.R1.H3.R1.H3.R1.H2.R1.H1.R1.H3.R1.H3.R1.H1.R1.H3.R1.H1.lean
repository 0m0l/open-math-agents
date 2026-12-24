import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
  ⟨0, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨1, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨2, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨3, [(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨4, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨5, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨6, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨7, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨8, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨9, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨10, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨11, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨12, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨13, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨14, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨15, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨16, [(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨17, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨18, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨19, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨20, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨21, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨22, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨23, [(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨24, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨25, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨26, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨27, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨28, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨29, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨30, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(208,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨31, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨32, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨33, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(222,224),(224,226)]⟩,
  ⟨34, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨35, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194)]⟩,
  ⟨36, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨37, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨38, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,218),(218,220)]⟩,
  ⟨39, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨40, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨41, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨42, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨43, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨44, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨45, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨46, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨47, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨48, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨49, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨50, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨51, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨52, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨53, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨54, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨55, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨56, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨57, [(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨58, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨59, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨60, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨61, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨62, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨63, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨64, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨65, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨66, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨67, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨68, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨69, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨70, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨71, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨72, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨73, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨74, [(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨75, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨76, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨77, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨78, [(202,204),(204,208),(208,224),(224,240)]⟩,
  ⟨79, [(204,206),(206,208),(208,224),(224,240)]⟩,
  ⟨80, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨83, [(216,224),(224,232),(232,234)]⟩,
  ⟨84, [(220,224),(224,228)]⟩,
  ⟨111, [(204,206),(206,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨112, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,226)]⟩,
  ⟨113, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨114, [(190,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨115, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨116, [(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨117, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨118, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨120, [(186,188),(188,192),(192,224),(224,256),(256,258)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,256),(256,260)]⟩,
  ⟨122, [(186,188),(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨123, [(188,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨124, [(190,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨125, [(190,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨127, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨129, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨130, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨131, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨134, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨135, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨136, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨137, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨138, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨140, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨141, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨142, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨143, [(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨144, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨145, [(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨146, [(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨147, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨148, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨149, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨150, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨151, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨152, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨153, [(152,154),(154,156),(156,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨154, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨155, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨156, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨157, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨158, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨159, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨160, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨161, [(140,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨162, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨163, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨164, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨165, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨166, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨167, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨168, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨169, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨170, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨172, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨173, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨174, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218),(218,220)]⟩,
  ⟨175, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨176, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨177, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨178, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨189, [(216,224),(224,228),(228,232),(232,234)]⟩,
  ⟨190, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨191, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨192, [(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨193, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨194, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨195, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨196, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨197, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨198, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨199, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨200, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨201, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨202, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨203, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨204, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨205, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨206, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨207, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨208, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨210, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨211, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨212, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨213, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨214, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨215, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨217, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨218, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨219, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨220, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨221, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨223, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨224, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨225, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨226, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨227, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨228, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨229, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨230, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨231, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨232, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨233, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨234, [(75,76),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨236, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨237, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨238, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨239, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨240, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(222,224),(224,228)]⟩,
  ⟨241, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(216,224),(224,232),(232,236)]⟩,
  ⟨242, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨243, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(204,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨244, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨245, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨247, [(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨248, [(75,76),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨249, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨250, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨253, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨254, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨255, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨73728,81920⟩ (sq ⟨73728,81920⟩) (cube ⟨73728,81920⟩) 168 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨1, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨2, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨3, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨4, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨5, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨6, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨7, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨8, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨9, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨10, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨11, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨12, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨13, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨14, [(111,112),(112,113),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨15, [(107,108),(108,109),(109,110),(110,111),(111,112),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨16, [(104,105),(105,106),(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨17, [(101,102),(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨18, [(98,99),(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨19, [(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨20, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨21, [(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨22, [(91,92),(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨23, [(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(178,180),(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨24, [(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨25, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨26, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨27, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨28, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨29, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨30, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(208,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨31, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨32, [(78,79),(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,170),(170,172),(172,174),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨33, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(222,224),(224,226)]⟩,
  ⟨34, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨35, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨36, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨37, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨38, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨39, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨40, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨41, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨42, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨43, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨44, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨45, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨46, [(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨47, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨48, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨49, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨50, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨51, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨52, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨53, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨54, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨55, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨56, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨57, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨58, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨59, [(105,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨60, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨61, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨62, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨63, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨64, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨65, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨66, [(132,134),(134,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨67, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨68, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨69, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨70, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨71, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨72, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨73, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨74, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨75, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨76, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨77, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨78, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨80, [(204,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨81, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨82, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨83, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨84, [(220,224),(224,228)]⟩,
  ⟨114, [(204,206),(206,208),(208,210),(210,212),(212,216),(216,218),(218,220)]⟩,
  ⟨115, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨116, [(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨117, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨118, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨119, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨120, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨121, [(190,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(190,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨123, [(192,208),(208,224),(224,240),(240,256),(256,258)]⟩,
  ⟨124, [(192,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨125, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨128, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨130, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨131, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨132, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨133, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨134, [(218,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨135, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨136, [(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨137, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨138, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨140, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨142, [(188,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨143, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨144, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨145, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨146, [(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨147, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨148, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨149, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨150, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨151, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨152, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨153, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨154, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨155, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨156, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨157, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨158, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨159, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨160, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨161, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨162, [(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨163, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨164, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨165, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨166, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨167, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨168, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨169, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨170, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨171, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨172, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨173, [(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨174, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨175, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨176, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨189, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨190, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨191, [(208,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨192, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,254)]⟩,
  ⟨193, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨194, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨195, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨196, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨197, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨198, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨199, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨200, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨201, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨203, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨204, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨205, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨206, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨207, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨208, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨209, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨210, [(152,154),(154,156),(156,158),(158,160),(160,162),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨211, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨212, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨213, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨214, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨215, [(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨216, [(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨217, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨218, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨219, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨220, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨221, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨222, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨223, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨224, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨225, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨226, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨227, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨228, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨229, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨230, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨231, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨232, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨233, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨234, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨235, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨237, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨238, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨239, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198)]⟩,
  ⟨240, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(222,224),(224,228),(228,230)]⟩,
  ⟨241, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194),(216,224),(224,232),(232,236)]⟩,
  ⟨242, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨243, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(206,208),(208,216),(216,224),(224,240),(240,244),(244,246)]⟩,
  ⟨244, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨245, [(68,69),(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨247, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨248, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨249, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨250, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨251, [(74,75),(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨252, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨253, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨254, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨255, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨81920,90112⟩ (sq ⟨81920,90112⟩) (cube ⟨81920,90112⟩) 168 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨1, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨2, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨3, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨4, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354)]⟩,
  ⟨5, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨6, [(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨7, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨8, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨9, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨10, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨11, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨12, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨13, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨14, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨15, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨16, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨17, [(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨18, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨19, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨20, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨21, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨22, [(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨23, [(94,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(182,184),(184,188),(188,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨24, [(92,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨25, [(85,86),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨26, [(84,85),(85,86),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨27, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨28, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨29, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨30, [(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨31, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨32, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨33, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(222,224),(224,226)]⟩,
  ⟨34, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨35, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨36, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨37, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨38, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨39, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨40, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨41, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨42, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨43, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨44, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨45, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨46, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨47, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨48, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨49, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨50, [(82,83),(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨51, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨52, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨53, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨54, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨55, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨56, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨57, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨58, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨59, [(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨60, [(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨61, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨62, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨63, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨64, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨65, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨66, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨67, [(132,134),(134,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨68, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨69, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨70, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨71, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨72, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨73, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨74, [(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨75, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨76, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨77, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨78, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨79, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨81, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨82, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨83, [(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨84, [(220,224),(224,228)]⟩,
  ⟨117, [(208,210),(210,212),(212,216),(216,220),(220,222)]⟩,
  ⟨118, [(202,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨119, [(198,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨120, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨121, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨122, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨123, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨126, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨128, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨129, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨132, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨133, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨134, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨135, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨136, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨137, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨138, [(212,216),(216,224),(224,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨139, [(204,208),(208,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨140, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨142, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨143, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨144, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨145, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨146, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨147, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨148, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨149, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨150, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨151, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨152, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨153, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨154, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨155, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨156, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨157, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨158, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨159, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨160, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨161, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨162, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨163, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨164, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨165, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨166, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨167, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨168, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨169, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨170, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨171, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨172, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨173, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202)]⟩,
  ⟨174, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨189, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨190, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨191, [(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨192, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨193, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨194, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨195, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨196, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨197, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨198, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨199, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨200, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨201, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨202, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨203, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨204, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨205, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨206, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨207, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨208, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨209, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨210, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨211, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨212, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨213, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨214, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨215, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨216, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨217, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨218, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326)]⟩,
  ⟨219, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨220, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,236),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨221, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨222, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨223, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234),(234,236),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨224, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨225, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨226, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨227, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨228, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨229, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨230, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨231, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨232, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨233, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨234, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨235, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨236, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨237, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨238, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨239, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨240, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(220,224),(224,228),(228,230)]⟩,
  ⟨241, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(216,224),(224,232),(232,236)]⟩,
  ⟨242, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨243, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(208,212),(212,216),(216,224),(224,240),(240,244),(244,246)]⟩,
  ⟨244, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨245, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨247, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨248, [(66,67),(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨249, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨250, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨251, [(70,71),(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨252, [(72,73),(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨253, [(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨254, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨255, [(78,79),(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨90112,98304⟩ (sq ⟨90112,98304⟩) (cube ⟨90112,98304⟩) 168 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨1, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨2, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨3, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨4, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨5, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨6, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨7, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨8, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨9, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨10, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨11, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨12, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨13, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨14, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨15, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨16, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨17, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨18, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨19, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨20, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨21, [(95,96),(96,97),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨22, [(94,95),(95,96),(96,97),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨23, [(93,94),(94,95),(95,96),(96,97),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨24, [(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(180,182),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨25, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨26, [(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨27, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨28, [(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨29, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨30, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨31, [(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨32, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨33, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(222,224),(224,226)]⟩,
  ⟨34, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨35, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨36, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨37, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨38, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨39, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨40, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨41, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨42, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨43, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨44, [(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨45, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨46, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨47, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨48, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨49, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨50, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨51, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨52, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨53, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨54, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨55, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨56, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨57, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨58, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨59, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨60, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨61, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨62, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨63, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨64, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨65, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨66, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨67, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,240)]⟩,
  ⟨68, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,240)]⟩,
  ⟨69, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨70, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨71, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨72, [(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨73, [(204,206),(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨74, [(206,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨75, [(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨76, [(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨77, [(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨78, [(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨79, [(208,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨83, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨84, [(220,224),(224,228)]⟩,
  ⟨106, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨107, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨108, [(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨109, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨110, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨111, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨112, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨113, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨116, [(178,180),(180,184),(184,192),(192,224),(224,256)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨119, [(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨121, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨124, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨126, [(190,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨127, [(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨128, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨131, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨132, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨134, [(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨135, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨136, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨137, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨138, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨140, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨141, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨142, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨143, [(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨144, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨145, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨146, [(172,174),(174,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨147, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨148, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨149, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨150, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨151, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨152, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨153, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨154, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨155, [(152,156),(156,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨156, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨157, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨158, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨159, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨160, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨161, [(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨162, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨163, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨164, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨165, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨166, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨167, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨169, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨170, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨171, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨172, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨173, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨174, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨189, [(216,224),(224,228),(228,232),(232,234)]⟩,
  ⟨190, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨191, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨192, [(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨193, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨194, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨195, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨196, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨197, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨198, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨199, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨200, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨201, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨203, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨204, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨205, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨206, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨207, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨208, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨210, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨211, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨212, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨213, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨214, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨215, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨216, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨217, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨218, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨219, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨220, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨221, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨222, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨223, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨224, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨225, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨226, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨227, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨228, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨229, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨230, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨232, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨235, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨236, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨237, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨238, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨239, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨240, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(222,224),(224,228),(228,230)]⟩,
  ⟨241, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨243, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨244, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨246, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨247, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨248, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨249, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨250, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨251, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨252, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨253, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨254, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨255, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨73728,81920⟩ (sq ⟨73728,81920⟩) (cube ⟨73728,81920⟩) 168 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨1, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨2, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨3, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨4, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨5, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨6, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨7, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨8, [(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨9, [(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨10, [(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨11, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨12, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨13, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨14, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨15, [(107,108),(108,109),(109,110),(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨16, [(104,105),(105,106),(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨17, [(102,103),(103,104),(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨18, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨19, [(97,98),(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨20, [(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨21, [(94,95),(95,96),(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨22, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨23, [(93,94),(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨24, [(91,92),(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,155),(155,156),(156,157),(157,158),(158,159),(183,184),(184,185),(185,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨25, [(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,157),(157,158),(158,159),(159,160),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨26, [(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨27, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(161,162),(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨28, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨29, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,161),(161,162),(162,163),(163,164),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨30, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(208,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨31, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨32, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨33, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,177),(177,178),(178,179),(222,224),(224,226)]⟩,
  ⟨34, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185)]⟩,
  ⟨35, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,191),(191,192)]⟩,
  ⟨36, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(198,199)]⟩,
  ⟨37, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨38, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨39, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨40, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨41, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨42, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨43, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨44, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨45, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨46, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨47, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨48, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨49, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨50, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨51, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨52, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨53, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨54, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨55, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨56, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨57, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨58, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨59, [(110,111),(111,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨60, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨61, [(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨62, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨63, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨64, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨65, [(134,135),(135,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨66, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨67, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨68, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨69, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨70, [(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨71, [(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨72, [(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨73, [(197,198),(198,199),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨74, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨75, [(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨76, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨77, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨78, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨79, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨80, [(208,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244),(244,246)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨83, [(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨84, [(220,224),(224,228),(228,230)]⟩,
  ⟨109, [(197,198),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214)]⟩,
  ⟨110, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨111, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨112, [(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨113, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨114, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨115, [(182,183),(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨116, [(182,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨118, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨119, [(182,183),(183,184),(184,192),(192,224),(224,240),(240,256)]⟩,
  ⟨120, [(183,184),(184,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨121, [(184,188),(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨122, [(185,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨123, [(186,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨124, [(187,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨125, [(189,190),(190,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(191,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨127, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨128, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨129, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨130, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨131, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨134, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨135, [(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨136, [(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨137, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨138, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨140, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨141, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨142, [(186,187),(187,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨143, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨144, [(178,179),(179,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨145, [(175,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨146, [(171,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨147, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨148, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨149, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨150, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨151, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨152, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨153, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨154, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨155, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨156, [(149,150),(150,152),(152,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨157, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨158, [(146,147),(147,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨159, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨160, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨161, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨162, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨163, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨164, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨165, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨166, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨167, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨168, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨169, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨170, [(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨171, [(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,210)]⟩,
  ⟨172, [(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨173, [(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191)]⟩,
  ⟨189, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨190, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨191, [(208,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨192, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨193, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨194, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨195, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨196, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨197, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨198, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨199, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨200, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨201, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨202, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨203, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨204, [(182,183),(183,184),(184,185),(185,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨205, [(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨211, [(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨212, [(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨213, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨214, [(103,104),(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨215, [(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨216, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨217, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨218, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨219, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨220, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨221, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨222, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨223, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨224, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨225, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨226, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨227, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨228, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨229, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨232, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,240)]⟩,
  ⟨233, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨235, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨236, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨237, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨238, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨239, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200)]⟩,
  ⟨240, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(220,224),(224,228),(228,230)]⟩,
  ⟨241, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨243, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨244, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨246, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨247, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨248, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266)]⟩,
  ⟨249, [(68,69),(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨250, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨251, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨252, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨253, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨254, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨255, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨81920,90112⟩ (sq ⟨81920,90112⟩) (cube ⟨81920,90112⟩) 168 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366),(366,368)]⟩,
  ⟨1, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨2, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360),(360,362)]⟩,
  ⟨3, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨4, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨5, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨6, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨7, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨8, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨9, [(139,140),(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨10, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨11, [(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨12, [(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨13, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨14, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨15, [(109,110),(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,317),(317,318)]⟩,
  ⟨16, [(105,106),(106,107),(107,108),(108,109),(109,110),(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,313),(313,314),(314,315)]⟩,
  ⟨17, [(102,103),(103,104),(104,105),(105,106),(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,309),(309,310),(310,311)]⟩,
  ⟨18, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,305),(305,306)]⟩,
  ⟨19, [(97,98),(98,99),(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,301),(301,302)]⟩,
  ⟨20, [(95,96),(96,97),(97,98),(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295),(295,296),(296,297)]⟩,
  ⟨21, [(94,95),(95,96),(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291),(291,292)]⟩,
  ⟨22, [(93,94),(94,95),(95,96),(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(176,177),(177,178),(178,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨23, [(92,93),(93,94),(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨24, [(91,92),(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(185,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨25, [(89,90),(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(149,150),(150,151),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨26, [(87,88),(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,149),(149,150),(150,151),(151,152),(152,153),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨27, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,151),(151,152),(152,153),(153,154),(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨28, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263)]⟩,
  ⟨29, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,155),(155,156),(156,157),(157,158),(203,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨30, [(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(207,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,253)]⟩,
  ⟨31, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,163),(163,164),(210,211),(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247)]⟩,
  ⟨32, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(215,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨33, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,173),(173,174),(174,175),(222,224),(224,226),(226,227),(227,228)]⟩,
  ⟨34, [(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182)]⟩,
  ⟨35, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189)]⟩,
  ⟨36, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,195),(195,196)]⟩,
  ⟨37, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,201),(201,202),(202,203)]⟩,
  ⟨38, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,209)]⟩,
  ⟨39, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨40, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨41, [(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨42, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨43, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨44, [(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨45, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,233)]⟩,
  ⟨46, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨47, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨48, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨49, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨50, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨51, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨52, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨53, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨54, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨55, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨56, [(98,99),(99,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨57, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨58, [(103,104),(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨59, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨60, [(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨61, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨62, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨63, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨64, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨65, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨66, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨67, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨68, [(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨69, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨70, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨71, [(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245),(245,246)]⟩,
  ⟨72, [(177,178),(178,179),(179,180),(180,181),(181,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨73, [(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,251),(251,252),(252,253),(253,254)]⟩,
  ⟨74, [(195,196),(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255),(255,256),(256,257)]⟩,
  ⟨75, [(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨76, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨78, [(203,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255),(255,256),(256,257)]⟩,
  ⟨79, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254),(254,255)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨81, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨82, [(210,211),(211,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,245)]⟩,
  ⟨83, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨84, [(219,220),(220,224),(224,228),(228,230),(230,231),(231,232)]⟩,
  ⟨112, [(201,202),(202,203),(203,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,217)]⟩,
  ⟨113, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨114, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨115, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨116, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨117, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨118, [(187,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨119, [(187,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨120, [(187,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨122, [(188,190),(190,192),(192,224),(224,240),(240,248),(248,256),(256,257)]⟩,
  ⟨123, [(189,190),(190,192),(192,224),(224,256),(256,258),(258,259),(259,260)]⟩,
  ⟨124, [(190,192),(192,208),(208,224),(224,256),(256,260),(260,261),(261,262)]⟩,
  ⟨125, [(192,208),(208,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨126, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨127, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨128, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨129, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨130, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨131, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272)]⟩,
  ⟨132, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨133, [(213,214),(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275)]⟩,
  ⟨134, [(219,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276)]⟩,
  ⟨135, [(236,237),(237,238),(238,239),(239,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277)]⟩,
  ⟨136, [(239,240),(240,241),(241,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,275),(275,276),(276,277),(277,278)]⟩,
  ⟨137, [(234,235),(235,236),(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280)]⟩,
  ⟨138, [(210,211),(211,212),(212,216),(216,224),(224,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨139, [(202,203),(203,204),(204,208),(208,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨140, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨141, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨142, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨143, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨144, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨145, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280)]⟩,
  ⟨146, [(171,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨147, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276),(276,277)]⟩,
  ⟨148, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨149, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨150, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨151, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨152, [(155,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨153, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨154, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨155, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨156, [(149,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨157, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,257),(257,258)]⟩,
  ⟨158, [(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨159, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨160, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨161, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨162, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨163, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨164, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,237)]⟩,
  ⟨165, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨166, [(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨167, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨168, [(152,153),(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218),(218,219)]⟩,
  ⟨169, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,213)]⟩,
  ⟨170, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨171, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,195),(195,196),(196,197)]⟩,
  ⟨189, [(215,216),(216,224),(224,232),(232,234),(234,236),(236,237),(237,238)]⟩,
  ⟨190, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,245)]⟩,
  ⟨191, [(206,207),(207,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250)]⟩,
  ⟨192, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨193, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨194, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨195, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨196, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨197, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,263)]⟩,
  ⟨198, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263)]⟩,
  ⟨199, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263)]⟩,
  ⟨200, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262),(262,263)]⟩,
  ⟨201, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨202, [(185,186),(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨203, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨204, [(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨205, [(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨206, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨207, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨208, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨211, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨212, [(107,108),(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨213, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨214, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨215, [(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨216, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨217, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨218, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨219, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨220, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨221, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨222, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨223, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨224, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨225, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨226, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨227, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨228, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨229, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨231, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨232, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨233, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨235, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨236, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨237, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨238, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205),(205,206)]⟩,
  ⟨239, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,199),(199,200)]⟩,
  ⟨240, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨241, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,195),(195,196),(196,197),(215,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨242, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194),(194,195),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨243, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(200,201),(201,202),(202,203),(203,204),(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨244, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨245, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨246, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨247, [(62,63),(63,64),(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨248, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,267)]⟩,
  ⟨249, [(64,65),(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨250, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨251, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨252, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨253, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨254, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨255, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨90112,98304⟩ (sq ⟨90112,98304⟩) (cube ⟨90112,98304⟩) 168 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨1, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨2, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨3, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨4, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨5, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨6, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨7, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨8, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨9, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨10, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨11, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨12, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨13, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨14, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨15, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨16, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨17, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨18, [(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨19, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨20, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨21, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨22, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨23, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨24, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨25, [(96,97),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨26, [(95,96),(96,97),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨27, [(95,96),(96,97),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨28, [(94,95),(95,96),(96,97),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨29, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨30, [(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨31, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨32, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨33, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(222,224),(224,226)]⟩,
  ⟨34, [(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨35, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨36, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨37, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨38, [(91,92),(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨39, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨40, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨41, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨42, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨43, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨44, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨45, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨46, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨47, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨48, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨49, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨50, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨51, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨52, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨53, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨54, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨55, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨56, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨57, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,228)]⟩,
  ⟨58, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,226)]⟩,
  ⟨59, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,224),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨60, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨61, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218),(222,224),(224,226),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨62, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(218,220),(220,224),(224,228),(228,230),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨63, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(216,224),(224,232),(232,234),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨64, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(214,216),(216,224),(224,232),(232,234),(266,268),(268,270),(270,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨65, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(212,216),(216,224),(224,232),(232,236),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨66, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨67, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨68, [(208,224),(224,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨69, [(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨70, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨71, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨72, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨73, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨74, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨75, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨76, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨77, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨78, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨79, [(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨83, [(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨84, [(220,224),(224,228),(228,230)]⟩,
  ⟨100, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨101, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨102, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨103, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨105, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨106, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨107, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨108, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨109, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨110, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨111, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨117, [(172,174),(174,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨120, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨123, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨124, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨125, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨126, [(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨127, [(190,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨128, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨131, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨132, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨134, [(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨135, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨136, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨137, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨138, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨140, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨142, [(188,190),(190,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨143, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨144, [(180,182),(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨145, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨146, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨147, [(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨148, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨149, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨150, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨151, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨152, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨153, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨154, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨155, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨156, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨157, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,258),(258,260)]⟩,
  ⟨158, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨159, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨160, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨161, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨162, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨163, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨164, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨165, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨166, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨167, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨168, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨169, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210)]⟩,
  ⟨170, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨189, [(216,224),(224,228),(228,232),(232,234)]⟩,
  ⟨190, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨191, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨192, [(206,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨193, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨195, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨196, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨197, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨198, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨199, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨200, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨201, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨202, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨203, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨204, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨205, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨208, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨210, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨211, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨212, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨213, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨214, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨215, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨216, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨217, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨218, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨219, [(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨220, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨221, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨222, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨223, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨224, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨225, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨226, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨227, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨228, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨229, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨230, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨235, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨236, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨237, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨238, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨239, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨240, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(220,224),(224,228),(228,230)]⟩,
  ⟨241, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨243, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨246, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨247, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266)]⟩,
  ⟨248, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨249, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨250, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨251, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨252, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨253, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨254, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨255, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨73728,81920⟩ (sq ⟨73728,81920⟩) (cube ⟨73728,81920⟩) 168 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨1, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨2, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨3, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨4, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨5, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨6, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨7, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨8, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨9, [(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨10, [(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨11, [(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨12, [(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨13, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨14, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨15, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨16, [(108,109),(109,110),(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨17, [(105,106),(106,107),(107,108),(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨18, [(103,104),(104,105),(105,106),(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨19, [(101,102),(102,103),(103,104),(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨20, [(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨21, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨22, [(98,99),(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨23, [(98,99),(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(149,150),(150,151),(184,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨24, [(97,98),(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,149),(149,150),(150,151),(151,152),(152,153),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨25, [(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨26, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,151),(151,152),(152,153),(153,154),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨27, [(93,94),(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨28, [(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨29, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨30, [(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨31, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨32, [(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨33, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(222,224),(224,226)]⟩,
  ⟨34, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨35, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨36, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨37, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨38, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨39, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨40, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨41, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨42, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨43, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨44, [(91,92),(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨45, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,226)]⟩,
  ⟨46, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨47, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨48, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨49, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨50, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨51, [(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨52, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨53, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨54, [(106,107),(107,108),(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨55, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨56, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228)]⟩,
  ⟨57, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298)]⟩,
  ⟨58, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,226),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨59, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,224),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨60, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,222),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨61, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218),(220,224),(224,228),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨62, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,224),(224,232),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨63, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(214,216),(216,224),(224,232),(232,234),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302)]⟩,
  ⟨64, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(212,216),(216,224),(224,232),(232,236),(258,260),(260,264),(264,268),(268,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨65, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨66, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨67, [(208,224),(224,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨68, [(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨69, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨70, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨71, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨72, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨73, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨74, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨75, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨76, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨77, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨78, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨79, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨80, [(208,224),(224,240),(240,244),(244,248),(248,252),(252,254)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨83, [(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨84, [(220,224),(224,228),(228,230)]⟩,
  ⟨103, [(198,200),(200,202),(202,204)]⟩,
  ⟨104, [(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨105, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨106, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨107, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨108, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨109, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨112, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨113, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,256)]⟩,
  ⟨117, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨118, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨119, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨121, [(182,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨122, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨124, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨126, [(190,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨127, [(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨128, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨129, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨131, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨134, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨135, [(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨136, [(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨137, [(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨138, [(212,216),(216,224),(224,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨139, [(204,208),(208,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨140, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨141, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨142, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨143, [(184,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨144, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨145, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨146, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨147, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨148, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨149, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨150, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨151, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨152, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨153, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨154, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨155, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨156, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨157, [(152,153),(153,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨158, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨159, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨160, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨161, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨162, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨163, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨164, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨165, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨166, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨167, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨168, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨169, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨189, [(216,224),(224,232),(232,234)]⟩,
  ⟨190, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨191, [(206,208),(208,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨192, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨194, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨195, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨196, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨197, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨198, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨199, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨200, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨201, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨202, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨203, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨204, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨205, [(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨206, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨207, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(115,116),(116,117),(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨211, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨212, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨213, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨214, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨215, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨216, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨217, [(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨218, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨219, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨220, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨221, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨222, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨223, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨224, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨225, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨226, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨227, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨228, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨229, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨230, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨231, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨236, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨237, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨238, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨239, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨240, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(220,224),(224,228),(228,230)]⟩,
  ⟨241, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨243, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨246, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨247, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨248, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨249, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨251, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨252, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨253, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨254, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨255, [(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨81920,90112⟩ (sq ⟨81920,90112⟩) (cube ⟨81920,90112⟩) 168 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366),(366,368)]⟩,
  ⟨1, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364),(364,366)]⟩,
  ⟨2, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨3, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨4, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨5, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨6, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨7, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨8, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨9, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨10, [(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨11, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨12, [(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨13, [(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨14, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨15, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨16, [(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨17, [(106,107),(107,108),(108,109),(109,110),(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨18, [(103,104),(104,105),(105,106),(106,107),(107,108),(108,109),(109,110),(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨19, [(101,102),(102,103),(103,104),(104,105),(105,106),(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨20, [(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(170,171),(171,172),(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨21, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨22, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨23, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(184,185),(185,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨24, [(97,98),(98,99),(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(188,189),(189,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨25, [(95,96),(96,97),(97,98),(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨26, [(93,94),(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,141),(141,142),(142,143),(143,144),(144,145),(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨27, [(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,143),(143,144),(144,145),(145,146),(146,147),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨28, [(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨29, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,149),(149,150),(150,151),(151,152),(152,153),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨30, [(87,88),(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(207,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨31, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(210,211),(211,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨32, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(215,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨33, [(84,85),(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,171),(171,172),(222,224),(224,226),(226,227),(227,228)]⟩,
  ⟨34, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,177),(177,178)]⟩,
  ⟨35, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186)]⟩,
  ⟨36, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,189),(189,190),(190,191)]⟩,
  ⟨37, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,197)]⟩,
  ⟨38, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,203)]⟩,
  ⟨39, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,207),(207,208)]⟩,
  ⟨40, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨41, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,215)]⟩,
  ⟨42, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218)]⟩,
  ⟨43, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,221)]⟩,
  ⟨44, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨45, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨46, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,226)]⟩,
  ⟨47, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,226),(226,227)]⟩,
  ⟨48, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨49, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨50, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨51, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨52, [(98,99),(99,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨53, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨54, [(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨55, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,230)]⟩,
  ⟨56, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,228),(228,229),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨57, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,226),(226,227),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨58, [(110,111),(111,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,226),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨59, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,224),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨60, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,222),(258,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨61, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218),(218,220),(220,224),(224,228),(228,230),(258,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨62, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,224),(224,232),(232,233),(256,258),(258,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨63, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,224),(224,232),(232,234),(234,235),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨64, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,237),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨65, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨66, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(207,208),(208,224),(224,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302)]⟩,
  ⟨67, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,189),(189,190),(190,191),(191,192),(207,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨68, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨69, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨70, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨71, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨72, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨73, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨74, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨75, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨76, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨77, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨78, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨79, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨80, [(207,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨81, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨82, [(211,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨83, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨84, [(219,220),(220,224),(224,228),(228,230),(230,231),(231,232)]⟩,
  ⟨108, [(195,196),(196,197),(197,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨109, [(189,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨110, [(186,187),(187,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨111, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨112, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨113, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨114, [(181,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨115, [(181,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨116, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(181,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨118, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨120, [(183,184),(184,192),(192,224),(224,256),(256,258)]⟩,
  ⟨121, [(184,188),(188,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨122, [(185,186),(186,188),(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨123, [(186,187),(187,188),(188,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨124, [(188,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨125, [(190,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨126, [(192,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨127, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268),(268,270)]⟩,
  ⟨129, [(199,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨130, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨131, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨132, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨133, [(213,214),(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨134, [(219,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨135, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨136, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨137, [(234,235),(235,236),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨138, [(211,212),(212,216),(216,224),(224,228),(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨139, [(203,204),(204,208),(208,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨140, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨141, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨142, [(187,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨143, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨144, [(179,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨145, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨146, [(173,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨147, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨148, [(167,168),(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨149, [(165,166),(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨150, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨151, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨152, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨153, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨154, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨155, [(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨156, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨157, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨158, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨159, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨160, [(151,152),(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨161, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨162, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨163, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨164, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨165, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218),(218,219)]⟩,
  ⟨166, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,213)]⟩,
  ⟨167, [(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,203),(203,204)]⟩,
  ⟨168, [(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190)]⟩,
  ⟨189, [(214,215),(215,216),(216,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨190, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨191, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨192, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨193, [(198,199),(199,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨194, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨195, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨196, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨198, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨199, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨200, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨201, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨202, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨203, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨204, [(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨205, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨206, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨207, [(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨208, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨211, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨212, [(101,102),(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨213, [(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨214, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨215, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨216, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨217, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨218, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨219, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨220, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨221, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨222, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨225, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨228, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨229, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨230, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨231, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨236, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨237, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,215),(215,216)]⟩,
  ⟨238, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,207)]⟩,
  ⟨239, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201)]⟩,
  ⟨240, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199),(199,200),(220,224),(224,228),(228,230),(230,231),(231,232)]⟩,
  ⟨241, [(55,56),(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(198,199),(214,215),(215,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,197),(197,198),(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨243, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨244, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨246, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨247, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨248, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(62,63),(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨250, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨251, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨252, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨253, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨254, [(72,73),(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨255, [(74,75),(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨90112,98304⟩ (sq ⟨90112,98304⟩) (cube ⟨90112,98304⟩) 168 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((32:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((0:ℝ)*(Real.pi/512)) ((32:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((81920:ℝ)/65536)
    · have hL1 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hf.1,hcut1⟩
      have A : |α-angle 168| ≤ angle 8 := by
        rw [abs_le]
        unfold angle
        constructor <;> linarith only [ha.1,ha.2]
      have B : |β-angle 16| ≤ angle 16 := by
        rw [abs_le]
        unfold angle
        constructor <;> linarith only [hL0.1,hL0.2]
      have F : (⟨73728,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
        constructor <;> norm_num [S] <;> linarith only [hL1.1,hL1.2]
      exact witness_of_grouped_bands 168 16 8 16 73728 81920 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
    · have hR1 : f ∈ Icc ((81920:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((90112:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 16| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨81920,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 16 8 16 81920 90112 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
      · have hR2 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 16| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨90112,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 168 16 8 16 90112 98304 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
  · have hR0 : β ∈ Icc ((32:ℝ)*(Real.pi/512)) ((96:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : β ≤ ((64:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((32:ℝ)*(Real.pi/512)) ((64:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : f ≤ ((81920:ℝ)/65536)
      · have hL2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨73728,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 48 8 16 73728 81920 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : f ∈ Icc ((81920:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((90112:ℝ)/65536)
        · have hL3 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 168| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 48| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have F : (⟨81920,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 168 48 8 16 81920 90112 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 168| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 48| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have F : (⟨90112,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 168 48 8 16 90112 98304 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : β ∈ Icc ((64:ℝ)*(Real.pi/512)) ((96:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : f ≤ ((81920:ℝ)/65536)
      · have hL2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 80| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨73728,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 80 8 16 73728 81920 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((81920:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((90112:ℝ)/65536)
        · have hL3 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 168| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 80| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have F : (⟨81920,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 168 80 8 16 81920 90112 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 168| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 80| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have F : (⟨90112,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 168 80 8 16 90112 98304 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
