import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
  ⟨0, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨2, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨5, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨6, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨7, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨8, [(156,158),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨9, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨10, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨11, [(150,152),(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨12, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨13, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨14, [(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨15, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨16, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨17, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨18, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨19, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨20, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨21, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨22, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨23, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,316)]⟩,
  ⟨24, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨25, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨26, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨28, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280)]⟩,
  ⟨32, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨33, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨34, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨35, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨36, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨37, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨39, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨40, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(216,224),(224,232),(232,236)]⟩,
  ⟨41, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168)]⟩,
  ⟨42, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172)]⟩,
  ⟨43, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180)]⟩,
  ⟨44, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨45, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨46, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨47, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨48, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨49, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨50, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216)]⟩,
  ⟨51, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨52, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨53, [(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨54, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨55, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨56, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨57, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,224)]⟩,
  ⟨58, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨59, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨60, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨61, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224)]⟩,
  ⟨62, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224)]⟩,
  ⟨63, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,224)]⟩,
  ⟨64, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,208),(208,224)]⟩,
  ⟨65, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨66, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨67, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨68, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(268,272),(272,276)]⟩,
  ⟨69, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,216),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨70, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨71, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨72, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,196),(196,200),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨73, [(176,180),(180,184),(184,188),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨74, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨75, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨76, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨77, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨78, [(216,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨79, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨80, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨81, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨82, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨83, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨84, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨85, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨86, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨87, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨88, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨89, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨90, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨91, [(220,224),(224,232),(232,236)]⟩,
  ⟨104, [(204,208),(208,212)]⟩,
  ⟨105, [(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨106, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨107, [(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨108, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨110, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨111, [(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨113, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨114, [(168,176),(176,192),(192,256)]⟩,
  ⟨115, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨142, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨143, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨144, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨145, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨148, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨149, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨151, [(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨152, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨153, [(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨154, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨155, [(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨157, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨158, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨159, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨160, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨161, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨162, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨163, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨164, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨165, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨166, [(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨167, [(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨168, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨169, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨170, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨171, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨172, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨173, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨174, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨175, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨176, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨177, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨178, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨179, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨180, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨181, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨182, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨197, [(220,224),(224,228),(228,232)]⟩,
  ⟨198, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨200, [(208,224),(224,240)]⟩,
  ⟨201, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨207, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨209, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨210, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨211, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨212, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨213, [(154,156),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨214, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨215, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨216, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨217, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨218, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨219, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨220, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨221, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨222, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨223, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨224, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨225, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨226, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨228, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨230, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨231, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨232, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨233, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨234, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨235, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨236, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨237, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨238, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨239, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨240, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨241, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨242, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212)]⟩,
  ⟨247, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨248, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(220,224),(224,228)]⟩,
  ⟨249, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨250, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨251, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨252, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨254, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨255, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 88 136 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨1, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372)]⟩,
  ⟨2, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨4, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨5, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨6, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨7, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨8, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨9, [(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨10, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨11, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨12, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨13, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨14, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨15, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨16, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨17, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨18, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨19, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨20, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨21, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨22, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨23, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨24, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨27, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨28, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨29, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨30, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨32, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨33, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨34, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨35, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨36, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨37, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(206,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨39, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨40, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(216,224),(224,232)]⟩,
  ⟨41, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨42, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174)]⟩,
  ⟨43, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180)]⟩,
  ⟨44, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨45, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨46, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨47, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨48, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨49, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨50, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨51, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨52, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨53, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨54, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨55, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨56, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨57, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨58, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨59, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨60, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨61, [(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨62, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨63, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨64, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,212)]⟩,
  ⟨65, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,210)]⟩,
  ⟨66, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,204),(204,208),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨67, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,204),(204,206),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨68, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,202),(202,204),(240,244),(244,248),(248,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨69, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(236,240),(240,248),(248,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨70, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨71, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨72, [(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨73, [(224,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨74, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨79, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨82, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨83, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨84, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨85, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264)]⟩,
  ⟨86, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨87, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨88, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨89, [(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨90, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨91, [(220,224),(224,232),(232,236)]⟩,
  ⟨102, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨103, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨104, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨105, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨106, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240)]⟩,
  ⟨109, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(168,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨127, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(190,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨135, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨141, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨142, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨143, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨144, [(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨145, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨148, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨149, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨151, [(182,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨154, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨155, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨157, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨158, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨159, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨160, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨161, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨162, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨163, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨164, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨165, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨166, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨167, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨168, [(142,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨169, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨170, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨171, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨172, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨173, [(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨174, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨175, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨176, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨177, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨178, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨179, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨180, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨181, [(176,178),(178,180),(180,182)]⟩,
  ⟨197, [(216,220),(220,224),(224,228)]⟩,
  ⟨198, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(202,204),(204,208),(208,224),(224,240)]⟩,
  ⟨201, [(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨202, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨207, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨209, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨210, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨211, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨212, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨213, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨214, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨215, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨216, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨217, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨218, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨219, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨220, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨221, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨222, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨223, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨224, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨225, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨229, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨230, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨231, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨232, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨233, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨234, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨235, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨236, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨237, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨238, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨239, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨240, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨241, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨242, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨243, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨244, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨247, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨248, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(220,224),(224,228)]⟩,
  ⟨249, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨250, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨251, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨252, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨254, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨255, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 88 152 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨1, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨2, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374)]⟩,
  ⟨4, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨5, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨6, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨8, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨9, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨10, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨11, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨12, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨13, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨14, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨15, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨16, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨17, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨18, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334)]⟩,
  ⟨19, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨20, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326)]⟩,
  ⟨21, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨22, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨23, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨24, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨25, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨26, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300),(300,302)]⟩,
  ⟨27, [(119,120),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨28, [(118,119),(119,120),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨29, [(117,118),(118,119),(119,120),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(178,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨30, [(117,118),(118,119),(119,120),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨31, [(118,119),(119,120),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨32, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨33, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨34, [(134,136),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨35, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨36, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨37, [(130,132),(132,134),(134,136),(136,138),(138,140),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨38, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨39, [(118,119),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(212,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨40, [(117,118),(118,119),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨41, [(117,118),(118,119),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(222,224),(224,226)]⟩,
  ⟨42, [(116,117),(117,118),(118,119),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨43, [(116,117),(117,118),(118,119),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨44, [(117,118),(118,119),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨45, [(117,118),(118,119),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨46, [(118,119),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨47, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨48, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨49, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨50, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨51, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨52, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨53, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨54, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨55, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨56, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨57, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨58, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨59, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,202),(202,204)]⟩,
  ⟨60, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨61, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨62, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(276,278)]⟩,
  ⟨63, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨64, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,194),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨65, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(242,244),(244,248),(248,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,302)]⟩,
  ⟨66, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(236,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨67, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨68, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨69, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨70, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨71, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨72, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨73, [(214,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨76, [(208,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨77, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨78, [(206,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨79, [(206,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨82, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨83, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨84, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨85, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨86, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨87, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨88, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨89, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨90, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨91, [(218,220),(220,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨92, [(222,224),(224,226),(226,228)]⟩,
  ⟨100, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨101, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨102, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨103, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨105, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨107, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨108, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨112, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨113, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨115, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨117, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨122, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨126, [(174,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨133, [(190,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨141, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨142, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨143, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨144, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨145, [(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(228,230),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨148, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨151, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨154, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨155, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨156, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨157, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨158, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨159, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨160, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨161, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨162, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨163, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨164, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨165, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨166, [(146,148),(148,152),(152,160),(160,192),(192,224),(224,256)]⟩,
  ⟨167, [(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨169, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨170, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨171, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨172, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨173, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨174, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨175, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨176, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨177, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨178, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨197, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨198, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨199, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨200, [(200,202),(202,204),(204,208),(208,224),(224,240)]⟩,
  ⟨201, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨202, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨204, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨205, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨207, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨208, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨209, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨211, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨212, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨213, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨214, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨215, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨216, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨217, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨218, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨219, [(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨220, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨222, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨223, [(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨224, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨225, [(91,92),(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨226, [(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨227, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨228, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨229, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨230, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨231, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨232, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨233, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨234, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨235, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨236, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨237, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨238, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨239, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨240, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨241, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨242, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨244, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨246, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨247, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨248, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(220,224),(224,228),(228,230)]⟩,
  ⟨249, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨250, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨252, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨253, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨254, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨255, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 88 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨1, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨2, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨4, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨5, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨6, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨7, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨8, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨9, [(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨10, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨11, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨12, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨13, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨14, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨15, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨16, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨17, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨18, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨19, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨20, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨21, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨22, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨23, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨24, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨25, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨27, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨28, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨29, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨30, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨31, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨32, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨33, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨34, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨35, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨36, [(132,134),(134,136),(136,138),(138,140),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨37, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨39, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨40, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(216,224),(224,232)]⟩,
  ⟨41, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨42, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨43, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨44, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨45, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨46, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨47, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨48, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨49, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨50, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨51, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨52, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨53, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨54, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨55, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨56, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨57, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨58, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨59, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨60, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨61, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨62, [(244,248),(248,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨63, [(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨64, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨65, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312)]⟩,
  ⟨66, [(224,240),(240,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨67, [(220,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨68, [(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨69, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨70, [(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨74, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨75, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨76, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨77, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨78, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨79, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨80, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨81, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨82, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨83, [(204,208),(208,224),(224,240),(240,256),(256,272),(272,276),(276,280)]⟩,
  ⟨84, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨85, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨86, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨87, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨88, [(212,216),(216,224),(224,240),(240,248),(248,256)]⟩,
  ⟨89, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨90, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨91, [(216,224),(224,232),(232,236)]⟩,
  ⟨97, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨98, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200)]⟩,
  ⟨99, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨100, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨101, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨102, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨103, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨106, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨108, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨109, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨117, [(158,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨125, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨126, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨127, [(174,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨128, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(190,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨137, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨141, [(216,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨142, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨143, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨144, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨145, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,236),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨151, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨153, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨154, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨155, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨156, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨158, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨159, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨160, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨161, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨162, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨163, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨164, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨165, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨166, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨167, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨168, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨169, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨172, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨173, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨174, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,216)]⟩,
  ⟨175, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨176, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨177, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨197, [(216,220),(220,224),(224,232)]⟩,
  ⟨198, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨201, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨204, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨212, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨213, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨214, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨215, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨216, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨217, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨219, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨220, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨226, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨227, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨228, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨229, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨230, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨231, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨232, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨233, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨234, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨235, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨236, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨237, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨238, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨239, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨244, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨247, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212)]⟩,
  ⟨248, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(220,224),(224,228)]⟩,
  ⟨249, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨250, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨251, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨252, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨253, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨254, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨255, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨65536,69632⟩ (sq ⟨65536,69632⟩) (cube ⟨65536,69632⟩) 88 184 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨1, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨2, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨4, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨5, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨6, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨8, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨9, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨10, [(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨11, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨12, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨13, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨14, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨15, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨16, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨17, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨18, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨19, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨20, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨21, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨22, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨23, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨24, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨27, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨28, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨29, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(178,180),(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨30, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨32, [(130,132),(132,134),(134,136),(136,138),(138,140),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨33, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨34, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨35, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨36, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨37, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨38, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(208,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨39, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨40, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(222,224),(224,226)]⟩,
  ⟨42, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨43, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨44, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨45, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨46, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨47, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨48, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨49, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨50, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨51, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194)]⟩,
  ⟨52, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194)]⟩,
  ⟨53, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194)]⟩,
  ⟨54, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194)]⟩,
  ⟨55, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194)]⟩,
  ⟨56, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192)]⟩,
  ⟨57, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨58, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨59, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨60, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(258,260),(260,264),(264,268),(268,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨61, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨62, [(242,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨63, [(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨64, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312)]⟩,
  ⟨65, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312)]⟩,
  ⟨66, [(224,240),(240,256),(256,288),(288,304),(304,312)]⟩,
  ⟨67, [(220,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨68, [(216,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨69, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨70, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨73, [(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨74, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨75, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨76, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨77, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨78, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨79, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨80, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨81, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨82, [(200,202),(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨83, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,276),(276,280)]⟩,
  ⟨84, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨85, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨86, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨87, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨88, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨89, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨90, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨91, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨92, [(220,224),(224,228),(228,230)]⟩,
  ⟨98, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨99, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨100, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨101, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨102, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨103, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨107, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨108, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨111, [(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨114, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨116, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨118, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨121, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨126, [(174,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(182,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(190,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨134, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨138, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨141, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨142, [(226,228),(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨143, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨144, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨145, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨148, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨151, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨154, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨155, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨156, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨157, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨158, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨159, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨160, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,266)]⟩,
  ⟨161, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨162, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨163, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨164, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨165, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨166, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨167, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨168, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨169, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨172, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨173, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨174, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨175, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨176, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨197, [(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨198, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,240)]⟩,
  ⟨200, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨201, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨203, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨205, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨206, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨208, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨211, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨212, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨213, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨214, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨215, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨216, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨217, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨219, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨220, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨226, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨227, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨228, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨229, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨231, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨233, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨234, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨235, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨236, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨237, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨241, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨242, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨244, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨246, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨247, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨248, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨249, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨250, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨252, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨253, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨254, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨255, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 88 184 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨2, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨3, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨5, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨6, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨8, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨9, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨10, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨11, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨12, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨14, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨15, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨16, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨17, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨18, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨19, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨20, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨21, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨22, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨23, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨24, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨25, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨26, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨28, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(178,180),(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨34, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨35, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨36, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨37, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨38, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨39, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨40, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(222,224),(224,226)]⟩,
  ⟨42, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174)]⟩,
  ⟨43, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨44, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨45, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨46, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨47, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,202)]⟩,
  ⟨48, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨49, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨50, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨51, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨52, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨53, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨54, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨55, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨56, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨57, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨58, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨59, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨60, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨61, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨62, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨63, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨64, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,224)]⟩,
  ⟨65, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨66, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨67, [(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨68, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,218),(254,256),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨69, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨70, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,212),(212,214),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨71, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,210),(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨72, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨73, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨74, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,190),(190,192),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(220,224),(224,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(216,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨77, [(214,216),(216,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(214,216),(216,224),(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨79, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨82, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨83, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨84, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨85, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨86, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨87, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨88, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨89, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨90, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246)]⟩,
  ⟨91, [(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨92, [(220,224),(224,228)]⟩,
  ⟨107, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨108, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨109, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨110, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨111, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨112, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨113, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨114, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨117, [(174,176),(176,192),(192,256)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,258)]⟩,
  ⟨119, [(174,176),(176,192),(192,256),(256,260)]⟩,
  ⟨120, [(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨121, [(176,180),(180,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨122, [(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨123, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨128, [(184,192),(192,256),(256,272)]⟩,
  ⟨129, [(186,188),(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨131, [(190,192),(192,256),(256,272),(272,276)]⟩,
  ⟨132, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨133, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨138, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨142, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨143, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨144, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨145, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨146, [(210,212),(212,216),(216,224),(224,228),(228,230),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨148, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨149, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨150, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨151, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨152, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨153, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨154, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨155, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨156, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨157, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨158, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨159, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨160, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨161, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨162, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨163, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨164, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨165, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨166, [(140,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨167, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨168, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨169, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨170, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨171, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨172, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨173, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨174, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨175, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨176, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨177, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨178, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨179, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨180, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨181, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨182, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨197, [(216,224),(224,232),(232,234)]⟩,
  ⟨198, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨199, [(206,208),(208,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨200, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨202, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨203, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨205, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨206, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨207, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨208, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨211, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨212, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨213, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨214, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨215, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨216, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨217, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨218, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨219, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨220, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨221, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨222, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨223, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨224, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨225, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨226, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨228, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨229, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨230, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨231, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨232, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨233, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨234, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨235, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨236, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨237, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨238, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨242, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨243, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨244, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨245, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨247, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨248, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(220,224),(224,228),(228,230)]⟩,
  ⟨249, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨250, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨251, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨252, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨253, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨254, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨255, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨73728,81920⟩ (sq ⟨73728,81920⟩) (cube ⟨73728,81920⟩) 88 136 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨1, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨2, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨3, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨5, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨6, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨8, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨9, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨10, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨11, [(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨12, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨14, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨15, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨16, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨17, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨18, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨19, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨20, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨21, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨22, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨23, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨24, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨25, [(125,126),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨26, [(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨27, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(130,132),(132,134),(134,136),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨28, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨29, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨30, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨31, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨32, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(126,128),(128,130),(130,132),(132,134),(134,136),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨33, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨34, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨35, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨36, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨37, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨38, [(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨39, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨40, [(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(222,224),(224,226)]⟩,
  ⟨42, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨43, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨44, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨45, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨46, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨47, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨48, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨49, [(111,112),(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨50, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨51, [(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨52, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨53, [(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨54, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨55, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨56, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨57, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨58, [(122,123),(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨59, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨60, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨61, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨62, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨63, [(132,134),(134,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨64, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,212),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨65, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,210),(258,260),(260,264),(264,268),(268,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨66, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,210),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨67, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,204),(204,208),(244,248),(248,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨68, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,204),(204,206),(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨69, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,202),(202,204),(234,236),(236,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨70, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨71, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨72, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(224,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨73, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨74, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨76, [(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨77, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨78, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨79, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨81, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨82, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨83, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨84, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨85, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270)]⟩,
  ⟨86, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨87, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨88, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨89, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨90, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨91, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨92, [(220,224),(224,228)]⟩,
  ⟨105, [(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨106, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨107, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨108, [(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨109, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨113, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨116, [(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨118, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨120, [(172,174),(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨121, [(174,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨122, [(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨123, [(176,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨125, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨128, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨132, [(190,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨133, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨138, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨142, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨143, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨144, [(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨145, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨146, [(210,212),(212,216),(216,224),(224,228),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨148, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨149, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨151, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨152, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨153, [(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨154, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨155, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨156, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨157, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨158, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨159, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨160, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨161, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨162, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨163, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨164, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨165, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨166, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨167, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨168, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨169, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨170, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨171, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨172, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨173, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨174, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨175, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨176, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨177, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨178, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨179, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨180, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨197, [(214,216),(216,224),(224,232)]⟩,
  ⟨198, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨199, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨200, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨201, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨203, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨204, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨206, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨207, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨211, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨212, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨213, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨214, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨215, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨216, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨217, [(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨218, [(115,116),(116,117),(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨219, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨220, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨221, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨222, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨223, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨224, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨225, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨227, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨228, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨229, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨230, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨231, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨232, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨233, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨234, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨235, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨236, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨237, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨238, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨239, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨240, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨241, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨242, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨243, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨244, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨246, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨247, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨248, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(220,224),(224,228),(228,230)]⟩,
  ⟨249, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨250, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨252, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨253, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨254, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨255, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨73728,81920⟩ (sq ⟨73728,81920⟩) (cube ⟨73728,81920⟩) 88 152 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨1, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨2, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨3, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨4, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨5, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨6, [(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨7, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨8, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨9, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨10, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨11, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨12, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358)]⟩,
  ⟨13, [(153,154),(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨14, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨15, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨16, [(151,152),(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨17, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨18, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,337),(337,338),(338,339)]⟩,
  ⟨19, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,333),(333,334),(334,335)]⟩,
  ⟨20, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,329),(329,330),(330,331)]⟩,
  ⟨21, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,325),(325,326),(326,327)]⟩,
  ⟨22, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,321),(321,322),(322,323)]⟩,
  ⟨23, [(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,317),(317,318),(318,319)]⟩,
  ⟨24, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,313),(313,314),(314,315)]⟩,
  ⟨25, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,309),(309,310)]⟩,
  ⟨26, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,305),(305,306)]⟩,
  ⟨27, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,301),(301,302)]⟩,
  ⟨28, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297)]⟩,
  ⟨29, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨30, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨31, [(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨32, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨33, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨34, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨35, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨36, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨37, [(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(205,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨38, [(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,251)]⟩,
  ⟨39, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(211,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,245)]⟩,
  ⟨40, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(215,216),(216,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨41, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(161,162),(222,224),(224,226),(226,227)]⟩,
  ⟨42, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168)]⟩,
  ⟨43, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174)]⟩,
  ⟨44, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179)]⟩,
  ⟨45, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183)]⟩,
  ⟨46, [(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,185),(185,186),(186,187)]⟩,
  ⟨47, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,189),(189,190),(190,191)]⟩,
  ⟨48, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194)]⟩,
  ⟨49, [(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,195),(195,196),(196,197)]⟩,
  ⟨50, [(119,120),(120,121),(121,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199)]⟩,
  ⟨51, [(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,201)]⟩,
  ⟨52, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201),(201,202)]⟩,
  ⟨53, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203)]⟩,
  ⟨54, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204)]⟩,
  ⟨55, [(125,126),(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨56, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205)]⟩,
  ⟨57, [(128,129),(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,202),(202,204),(204,205)]⟩,
  ⟨58, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,202),(202,204)]⟩,
  ⟨59, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,202),(202,204)]⟩,
  ⟨60, [(134,135),(135,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203)]⟩,
  ⟨61, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨62, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,201),(262,263),(263,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,297),(297,298)]⟩,
  ⟨63, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,199),(253,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,303),(303,304)]⟩,
  ⟨64, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,197),(197,198),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,307),(307,308)]⟩,
  ⟨65, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,309),(309,310)]⟩,
  ⟨66, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,195),(235,236),(236,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,311),(311,312)]⟩,
  ⟨67, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(230,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,313)]⟩,
  ⟨68, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,189),(189,190),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,313)]⟩,
  ⟨69, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,185),(185,186),(223,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,313)]⟩,
  ⟨70, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨71, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,311)]⟩,
  ⟨72, [(215,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,309),(309,310)]⟩,
  ⟨73, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨74, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨75, [(211,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,305)]⟩,
  ⟨76, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨77, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,299),(299,300)]⟩,
  ⟨78, [(207,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,297),(297,298)]⟩,
  ⟨79, [(207,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,295)]⟩,
  ⟨80, [(206,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291),(291,292)]⟩,
  ⟨81, [(206,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨82, [(206,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨83, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨84, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨85, [(207,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨86, [(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270)]⟩,
  ⟨87, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨88, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨89, [(211,212),(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨90, [(213,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨91, [(216,224),(224,232),(232,236),(236,238),(238,240),(240,241),(241,242)]⟩,
  ⟨92, [(220,224),(224,228),(228,229),(229,230),(230,231)]⟩,
  ⟨102, [(198,199),(199,200),(200,201),(201,202)]⟩,
  ⟨103, [(187,188),(188,189),(189,190),(190,191),(191,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨104, [(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨105, [(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨106, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨107, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨108, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨109, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨110, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨111, [(167,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨113, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨114, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨115, [(166,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨116, [(167,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(167,168),(168,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨118, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,265)]⟩,
  ⟨120, [(171,172),(172,176),(176,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨121, [(172,173),(173,174),(174,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨122, [(174,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨123, [(175,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨124, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨125, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,273)]⟩,
  ⟨126, [(179,180),(180,184),(184,192),(192,256),(256,272),(272,274),(274,275)]⟩,
  ⟨127, [(181,182),(182,184),(184,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨128, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,277)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨132, [(191,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨133, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨136, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨138, [(207,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨139, [(211,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨140, [(215,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨142, [(231,232),(232,233),(233,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨143, [(244,245),(245,246),(246,247),(247,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨144, [(248,249),(249,250),(250,251),(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨145, [(246,247),(247,248),(248,249),(249,250),(250,251),(251,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281)]⟩,
  ⟨146, [(210,211),(211,212),(212,216),(216,224),(224,228),(228,229),(229,230),(241,242),(242,243),(243,244),(244,245),(245,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨148, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨149, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283),(283,284)]⟩,
  ⟨150, [(185,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283),(283,284)]⟩,
  ⟨151, [(180,181),(181,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283),(283,284)]⟩,
  ⟨152, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨153, [(172,173),(173,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨154, [(169,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨155, [(165,166),(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,279),(279,280)]⟩,
  ⟨156, [(162,163),(163,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨157, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨158, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨159, [(155,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨160, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨161, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨162, [(149,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨163, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨164, [(146,147),(147,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,258),(258,259)]⟩,
  ⟨165, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨166, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨167, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨168, [(143,144),(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨169, [(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨170, [(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨171, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨172, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨173, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨174, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,223)]⟩,
  ⟨175, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,217)]⟩,
  ⟨176, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨177, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,201),(201,202)]⟩,
  ⟨178, [(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189)]⟩,
  ⟨197, [(212,213),(213,214),(214,216),(216,224),(224,232),(232,233)]⟩,
  ⟨198, [(205,206),(206,207),(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨199, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,241)]⟩,
  ⟨200, [(196,197),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨201, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨202, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨203, [(185,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨204, [(181,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨205, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨206, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨207, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨208, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨209, [(159,160),(160,161),(161,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨210, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨211, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨212, [(143,144),(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨213, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,257)]⟩,
  ⟨214, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨215, [(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,259)]⟩,
  ⟨216, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,258),(258,260),(260,261)]⟩,
  ⟨217, [(117,118),(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,261),(261,262)]⟩,
  ⟨218, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨219, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨220, [(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨221, [(99,100),(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨222, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨223, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨224, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨225, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨226, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨227, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨228, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨229, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨230, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨231, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨232, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨233, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨234, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨235, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨236, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨237, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨238, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨239, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨240, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨241, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨242, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨244, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨246, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,215),(215,216)]⟩,
  ⟨247, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,215)]⟩,
  ⟨248, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,215),(215,216),(216,217),(217,218),(218,219),(219,220),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨249, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨250, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨252, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨253, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260),(260,261)]⟩,
  ⟨254, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨255, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨73728,81920⟩ (sq ⟨73728,81920⟩) (cube ⟨73728,81920⟩) 88 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨1, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382)]⟩,
  ⟨2, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨4, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨5, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨6, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨8, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨9, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨10, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨11, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨12, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨14, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨15, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨16, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨17, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨18, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨19, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨20, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨21, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨22, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨23, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨24, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨25, [(122,123),(123,124),(124,125),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨26, [(120,121),(121,122),(122,123),(123,124),(124,125),(134,136),(136,138),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨27, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨28, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨29, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨30, [(120,121),(121,122),(122,123),(123,124),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨31, [(121,122),(122,123),(123,124),(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨32, [(122,123),(123,124),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨33, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨34, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨35, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨36, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨37, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨38, [(123,124),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨39, [(121,122),(122,123),(123,124),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨40, [(120,121),(121,122),(122,123),(123,124),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(222,224),(224,226)]⟩,
  ⟨42, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨43, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨44, [(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨45, [(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨46, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨47, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨48, [(122,123),(123,124),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨49, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨50, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨51, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨52, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨53, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨54, [(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨55, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨56, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192)]⟩,
  ⟨57, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨58, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨59, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨60, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨61, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨62, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(242,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨63, [(164,166),(166,168),(168,170),(170,172),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨64, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨65, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨66, [(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨67, [(220,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨68, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨69, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨71, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨72, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨73, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨74, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨75, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨76, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨78, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨81, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨82, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨83, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨84, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨85, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨86, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨87, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨88, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨89, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨90, [(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨91, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨92, [(220,224),(224,228),(228,230)]⟩,
  ⟨99, [(192,194),(194,196),(196,198)]⟩,
  ⟨100, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨101, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨102, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨103, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨105, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨106, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨107, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨108, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨111, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨112, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨114, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨116, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨121, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨124, [(174,176),(176,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨125, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨128, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨132, [(190,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨133, [(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨138, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨142, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨143, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨144, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨145, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨148, [(196,198),(198,200),(200,208),(208,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨149, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨151, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨154, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨155, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨157, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨158, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨159, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨160, [(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨161, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨162, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨163, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨164, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨165, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨166, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨167, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨168, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨169, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨170, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨171, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨172, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨173, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨174, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨175, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨176, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨197, [(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨198, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240)]⟩,
  ⟨200, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨201, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨202, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨203, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨204, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨205, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨207, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨208, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨209, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨211, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨212, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨213, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨214, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨215, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨216, [(117,118),(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨217, [(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨220, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨221, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨222, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨223, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨224, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨225, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨226, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨227, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨228, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨229, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨230, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨231, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨232, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨233, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨234, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨235, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨236, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨237, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨238, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨239, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨240, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨241, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨242, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨244, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨246, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨247, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨248, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(220,224),(224,228),(228,230)]⟩,
  ⟨249, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨250, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨252, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨253, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨254, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨255, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 88 184 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨1, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨2, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨3, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨5, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨6, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨7, [(160,161),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨8, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨9, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨10, [(155,156),(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨11, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨12, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨13, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨14, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨15, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨16, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨17, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨18, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨19, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨20, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨21, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨22, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨23, [(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨24, [(136,137),(137,138),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨25, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(158,159),(159,160),(160,161),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨26, [(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨27, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨28, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨29, [(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨30, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨31, [(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨32, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨33, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨34, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨35, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨36, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨37, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨38, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨39, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨40, [(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,157),(157,158),(158,159),(159,160),(160,161),(222,224),(224,226)]⟩,
  ⟨42, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨43, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨44, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨45, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨46, [(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨47, [(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨48, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨49, [(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨50, [(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨51, [(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨52, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨53, [(127,128),(128,129),(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨54, [(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨55, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192)]⟩,
  ⟨56, [(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192)]⟩,
  ⟨57, [(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨58, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨59, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨60, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(256,258),(258,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨61, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨62, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(242,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨63, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨64, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨65, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨66, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨67, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨68, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨69, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨70, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨71, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨73, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨74, [(206,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨75, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨76, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨78, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨79, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨80, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨81, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨82, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨83, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨84, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨85, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨86, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨87, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨88, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨89, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨90, [(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨91, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨92, [(220,224),(224,228),(228,230)]⟩,
  ⟨101, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨102, [(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨103, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨104, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨105, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨106, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨107, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨108, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨109, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨111, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨115, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨117, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨120, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨124, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨125, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨128, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(186,188),(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(188,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨131, [(190,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨132, [(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨133, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨137, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨138, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨139, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨140, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨141, [(222,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨142, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨143, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨144, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨145, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨148, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨149, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨151, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨152, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨154, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨155, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨157, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,266),(266,268),(268,270)]⟩,
  ⟨158, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨159, [(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨160, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨161, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨162, [(150,151),(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨163, [(149,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨164, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨165, [(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨166, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨167, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨169, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨170, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨171, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨172, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨173, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨174, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨175, [(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202)]⟩,
  ⟨176, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨197, [(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨198, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨199, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨200, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨202, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨203, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨204, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨205, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨206, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨207, [(160,161),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨208, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨210, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨211, [(139,140),(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨212, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨213, [(129,130),(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨214, [(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨215, [(119,120),(120,121),(121,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨216, [(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨217, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨218, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨220, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨221, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨222, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨223, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨224, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨225, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨226, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨227, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨228, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨229, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨230, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨231, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨232, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨233, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨234, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨235, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨236, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨237, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨238, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨239, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨240, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨241, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨242, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨244, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨246, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨247, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨248, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(220,224),(224,228),(228,230)]⟩,
  ⟨249, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨250, [(54,55),(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨251, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨252, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨253, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨254, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨255, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 88 184 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : f ≤ ((73728:ℝ)/65536)
  · have hL0 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut0⟩
    by_cases hcut1 : β ≤ ((160:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((128:ℝ)*(Real.pi/512)) ((160:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : β ≤ ((144:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((128:ℝ)*(Real.pi/512)) ((144:ℝ)*(Real.pi/512)) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 136| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL0.1,hL0.2]
        exact witness_of_grouped_bands 88 136 8 8 65536 73728 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : β ∈ Icc ((144:ℝ)*(Real.pi/512)) ((160:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 152| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL0.1,hL0.2]
        exact witness_of_grouped_bands 88 152 8 8 65536 73728 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : β ∈ Icc ((160:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : β ≤ ((176:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((160:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL0.1,hL0.2]
        exact witness_of_grouped_bands 88 168 8 8 65536 73728 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : β ∈ Icc ((176:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((69632:ℝ)/65536)
        · have hL3 : f ∈ Icc ((65536:ℝ)/65536) ((69632:ℝ)/65536) := ⟨hL0.1,hcut3⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have F : (⟨65536,69632⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 88 184 8 8 65536 69632 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
        · have hR3 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 88 184 8 8 69632 73728 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut0).le,hf.2⟩
    by_cases hcut1 : β ≤ ((160:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((128:ℝ)*(Real.pi/512)) ((160:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : β ≤ ((144:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((128:ℝ)*(Real.pi/512)) ((144:ℝ)*(Real.pi/512)) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 136| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨73728,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR0.1,hR0.2]
        exact witness_of_grouped_bands 88 136 8 8 73728 81920 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : β ∈ Icc ((144:ℝ)*(Real.pi/512)) ((160:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 152| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have F : (⟨73728,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR0.1,hR0.2]
        exact witness_of_grouped_bands 88 152 8 8 73728 81920 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
    · have hR1 : β ∈ Icc ((160:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : β ≤ ((176:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((160:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨73728,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR0.1,hR0.2]
        exact witness_of_grouped_bands 88 168 8 8 73728 81920 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
      · have hR2 : β ∈ Icc ((176:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((77824:ℝ)/65536)
        · have hL3 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hR0.1,hcut3⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 88 184 8 8 73728 77824 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
        · have hR3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR2.1,hR2.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 88 184 8 8 77824 81920 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
