import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  ⟨0, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨2, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨3, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨4, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨5, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨6, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨7, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨8, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨9, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨10, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨11, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨12, [(154,155),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨13, [(153,154),(154,155),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨14, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨15, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨16, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨17, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨18, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨19, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨20, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨21, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨22, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨23, [(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨24, [(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨25, [(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨26, [(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨27, [(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨28, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨29, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨30, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(178,180),(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨31, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨32, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨33, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨34, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨35, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨36, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨37, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨38, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨39, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨40, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨41, [(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(212,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨42, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨43, [(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158)]⟩,
  ⟨44, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨45, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨46, [(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨47, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨48, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨49, [(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨50, [(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨51, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨52, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨53, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨54, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨55, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182)]⟩,
  ⟨56, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨57, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨58, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨60, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨61, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298)]⟩,
  ⟨62, [(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨63, [(244,248),(248,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨64, [(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨65, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨66, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨67, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨68, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨69, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨70, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨71, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨72, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨73, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨74, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨75, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨76, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306)]⟩,
  ⟨77, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨78, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨79, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨80, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨81, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨82, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨83, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨84, [(198,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨85, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨86, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨87, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨88, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨89, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨90, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨91, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨92, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨93, [(218,220),(220,224),(224,228),(228,232),(232,236),(236,238)]⟩,
  ⟨99, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨100, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨101, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨102, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨103, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨105, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨107, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨108, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨111, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨112, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨115, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨117, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨119, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨122, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨126, [(174,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨132, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨135, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨139, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨141, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨142, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨143, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨144, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨145, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨146, [(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨147, [(220,222),(222,224),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨148, [(208,212),(212,216),(216,224),(224,228),(228,230),(230,232),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨149, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨150, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨151, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨152, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨153, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨154, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨155, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨156, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨157, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨158, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨159, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨160, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨161, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨162, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨163, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨164, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨165, [(149,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨166, [(148,149),(149,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨167, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨168, [(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨169, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨170, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨171, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨172, [(147,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨173, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨174, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨175, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨176, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨177, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202)]⟩,
  ⟨178, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨198, [(222,224),(224,226)]⟩,
  ⟨199, [(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨200, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨201, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨202, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨204, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨205, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨206, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨207, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨209, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨212, [(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨213, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨214, [(135,136),(136,137),(137,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨215, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨216, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨217, [(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(117,118),(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨219, [(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨220, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨221, [(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨222, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨224, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨225, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨226, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨227, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨228, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨229, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨230, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨231, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨232, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨233, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨234, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨235, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨236, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨237, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨238, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨239, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨240, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨242, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨243, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨245, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨246, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,236)]⟩,
  ⟨247, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨248, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨249, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨250, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨251, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨252, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨253, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨255, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 72 200 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386)]⟩,
  ⟨1, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨2, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨3, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382)]⟩,
  ⟨4, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨5, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨6, [(165,166),(166,167),(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨7, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨8, [(162,163),(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨9, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨10, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨11, [(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨12, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨13, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨14, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨15, [(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨16, [(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨17, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨18, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨19, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨20, [(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨21, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨22, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨23, [(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨24, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨25, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨26, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨27, [(134,135),(135,136),(136,137),(137,138),(138,139),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨28, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨29, [(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨30, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294)]⟩,
  ⟨31, [(134,135),(135,136),(136,137),(137,138),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨32, [(184,185),(185,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨33, [(188,189),(189,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨34, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨35, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨36, [(196,197),(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨37, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨38, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨39, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨40, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨41, [(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,243)]⟩,
  ⟨42, [(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(217,218),(218,220),(220,224),(224,228),(228,232),(232,234),(234,235),(235,236)]⟩,
  ⟨43, [(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160)]⟩,
  ⟨44, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167)]⟩,
  ⟨45, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(170,171)]⟩,
  ⟨46, [(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174)]⟩,
  ⟨47, [(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,173),(173,174),(174,175),(175,176),(176,177)]⟩,
  ⟨48, [(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,177),(177,178),(178,179)]⟩,
  ⟨49, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181)]⟩,
  ⟨50, [(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183)]⟩,
  ⟨51, [(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183),(183,184)]⟩,
  ⟨52, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,183),(183,184)]⟩,
  ⟨53, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,183),(183,184)]⟩,
  ⟨54, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,183),(183,184)]⟩,
  ⟨55, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,183),(183,184)]⟩,
  ⟨56, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183)]⟩,
  ⟨57, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,179),(179,180),(180,181)]⟩,
  ⟨58, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178)]⟩,
  ⟨59, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174)]⟩,
  ⟨60, [(268,269),(269,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨61, [(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨62, [(249,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨63, [(242,243),(243,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨64, [(237,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨65, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨66, [(227,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(223,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨68, [(219,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨69, [(215,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨71, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨73, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨74, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨75, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨76, [(199,200),(200,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨77, [(198,199),(199,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306)]⟩,
  ⟨78, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨79, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨80, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨81, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨82, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨83, [(198,199),(199,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨84, [(198,199),(199,200),(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨85, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨86, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨87, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,275),(275,276)]⟩,
  ⟨88, [(204,205),(205,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨89, [(206,207),(207,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨90, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨91, [(211,212),(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨92, [(213,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248),(248,249)]⟩,
  ⟨93, [(217,218),(218,220),(220,224),(224,228),(228,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨100, [(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207)]⟩,
  ⟨101, [(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,215)]⟩,
  ⟨102, [(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220),(220,221)]⟩,
  ⟨103, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨104, [(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨105, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨106, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨107, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨108, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨109, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨110, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨112, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨113, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,258),(258,259)]⟩,
  ⟨115, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,261)]⟩,
  ⟨116, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨117, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,265)]⟩,
  ⟨118, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨120, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨121, [(167,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,273)]⟩,
  ⟨123, [(171,172),(172,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨124, [(173,174),(174,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,272),(272,274),(274,275),(275,276)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,276),(276,277)]⟩,
  ⟨127, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨129, [(181,182),(182,184),(184,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,280),(280,281)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,276),(276,280),(280,281)]⟩,
  ⟨133, [(190,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨134, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨135, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨137, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨139, [(207,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281)]⟩,
  ⟨141, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281)]⟩,
  ⟨142, [(219,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281)]⟩,
  ⟨143, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280)]⟩,
  ⟨144, [(239,240),(240,241),(241,242),(242,243),(243,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280)]⟩,
  ⟨145, [(247,248),(248,249),(249,250),(250,251),(251,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280)]⟩,
  ⟨146, [(251,252),(252,253),(253,254),(254,255),(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278),(278,279)]⟩,
  ⟨147, [(218,219),(219,220),(220,222),(222,224),(224,225),(249,250),(250,251),(251,252),(252,253),(253,254),(254,255),(255,256),(256,257),(257,258),(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278)]⟩,
  ⟨148, [(206,207),(207,208),(208,212),(212,216),(216,224),(224,228),(228,230),(230,232),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277)]⟩,
  ⟨149, [(199,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241),(241,242),(242,243),(243,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278)]⟩,
  ⟨150, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,275),(275,276),(276,277),(277,278),(278,279)]⟩,
  ⟨151, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨152, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280)]⟩,
  ⟨153, [(179,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨154, [(175,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨155, [(171,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276),(276,277),(277,278)]⟩,
  ⟨156, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,275),(275,276)]⟩,
  ⟨157, [(165,166),(166,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275)]⟩,
  ⟨158, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,271),(271,272),(272,273)]⟩,
  ⟨159, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271)]⟩,
  ⟨160, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨161, [(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨162, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨163, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,261)]⟩,
  ⟨164, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨165, [(148,149),(149,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨166, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨167, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨169, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨170, [(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨171, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨172, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨173, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226),(226,227)]⟩,
  ⟨174, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨175, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨176, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(208,209)]⟩,
  ⟨177, [(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,199),(199,200)]⟩,
  ⟨178, [(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188)]⟩,
  ⟨198, [(219,220),(220,222),(222,224),(224,226),(226,227)]⟩,
  ⟨199, [(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨200, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨201, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨202, [(189,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨203, [(184,185),(185,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨204, [(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,249)]⟩,
  ⟨205, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨206, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨207, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨208, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨209, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨210, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257),(257,258)]⟩,
  ⟨211, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259)]⟩,
  ⟨212, [(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨213, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,261),(261,262)]⟩,
  ⟨214, [(133,134),(134,135),(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨215, [(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨216, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨217, [(119,120),(120,121),(121,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,269)]⟩,
  ⟨218, [(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨219, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273)]⟩,
  ⟨220, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨221, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨222, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277),(277,278)]⟩,
  ⟨223, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨224, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨225, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨226, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨227, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨228, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279),(279,280)]⟩,
  ⟨229, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨230, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨231, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,277)]⟩,
  ⟨232, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,275),(275,276)]⟩,
  ⟨233, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,275)]⟩,
  ⟨234, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,273)]⟩,
  ⟨235, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨236, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,269),(269,270)]⟩,
  ⟨237, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨238, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨239, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨240, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨241, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨242, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨243, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨245, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨246, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234),(234,235)]⟩,
  ⟨247, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨248, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,217)]⟩,
  ⟨249, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216),(216,217)]⟩,
  ⟨250, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨251, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨252, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,249)]⟩,
  ⟨253, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨254, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨255, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 72 200 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨5, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨7, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨11, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨13, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨15, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨16, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨17, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨18, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨19, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨20, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨21, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨22, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨23, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨24, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨25, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨26, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨27, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨28, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨29, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨30, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨31, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨32, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨33, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨34, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨35, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨37, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨38, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨39, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨40, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨41, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨42, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨43, [(136,140),(140,144),(144,148),(220,224),(224,228),(228,232)]⟩,
  ⟨44, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160)]⟩,
  ⟨45, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164)]⟩,
  ⟨46, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168)]⟩,
  ⟨47, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172)]⟩,
  ⟨48, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨49, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨50, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨51, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨52, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨53, [(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨54, [(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨55, [(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨56, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨57, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨58, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨59, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184)]⟩,
  ⟨60, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨61, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨62, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308)]⟩,
  ⟨63, [(160,164),(164,168),(168,172),(172,176),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨64, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,312)]⟩,
  ⟨65, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨66, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨67, [(224,240),(240,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨71, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨72, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨73, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨76, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨77, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨78, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨79, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨80, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨81, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨82, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨83, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨84, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨85, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨86, [(200,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨87, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨88, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨89, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨90, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨92, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨94, [(220,224),(224,228),(228,232)]⟩,
  ⟨100, [(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨101, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨102, [(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨103, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨105, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨106, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240)]⟩,
  ⟨109, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280)]⟩,
  ⟨134, [(192,256),(256,272),(272,280)]⟩,
  ⟨135, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨143, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨144, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨145, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨146, [(260,264)]⟩,
  ⟨148, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨150, [(196,200),(200,208),(208,224),(224,240),(240,244),(252,256),(256,260),(260,264)]⟩,
  ⟨151, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨152, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨153, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨154, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨155, [(172,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨156, [(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨158, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨159, [(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨160, [(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨161, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨162, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨163, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨164, [(148,152),(152,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨165, [(148,152),(152,160),(160,192),(192,224),(224,256)]⟩,
  ⟨166, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨167, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨168, [(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨169, [(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨170, [(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨171, [(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨172, [(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨173, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨174, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨175, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨176, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216)]⟩,
  ⟨177, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨178, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨179, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨201, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨210, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨213, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨214, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨215, [(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨216, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨217, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨219, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨220, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨221, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨224, [(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨225, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨226, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨227, [(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨228, [(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨229, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨230, [(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨231, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨232, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨233, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨234, [(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨235, [(64,66),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨236, [(62,64),(64,66),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨240, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨243, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨247, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨250, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨251, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨253, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨255, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 68 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨12, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨15, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨23, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨25, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨26, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨27, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨28, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨29, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨30, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨31, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨32, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨33, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨34, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨35, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨37, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨38, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨41, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨42, [(216,224),(224,232)]⟩,
  ⟨43, [(122,124),(136,140),(140,144),(144,148),(148,152),(152,156)]⟩,
  ⟨44, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164)]⟩,
  ⟨45, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168)]⟩,
  ⟨46, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172)]⟩,
  ⟨47, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨48, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨49, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨50, [(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨51, [(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨52, [(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨53, [(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨54, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184)]⟩,
  ⟨55, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184)]⟩,
  ⟨56, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨57, [(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨58, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨59, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨60, [(156,160),(160,164),(164,168),(168,172),(172,176),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308)]⟩,
  ⟨61, [(160,164),(164,168),(168,172),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨62, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨63, [(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨64, [(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨65, [(224,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨66, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨67, [(220,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨70, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨71, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨72, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨73, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨76, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨77, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨79, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨80, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨81, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨82, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨83, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨84, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨85, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨86, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,276),(276,280)]⟩,
  ⟨87, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨88, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨89, [(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨90, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨91, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨92, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨93, [(216,224),(224,232),(232,236)]⟩,
  ⟨99, [(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨100, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨101, [(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨102, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨103, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨104, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨105, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨108, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(168,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280)]⟩,
  ⟨133, [(192,256),(256,272),(272,280)]⟩,
  ⟨134, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨143, [(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨144, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨145, [(256,260),(260,264),(264,268)]⟩,
  ⟨147, [(212,216),(216,224),(224,228)]⟩,
  ⟨148, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,240),(240,244),(252,256),(256,260),(260,264)]⟩,
  ⟨150, [(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨151, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨152, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨153, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨154, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨155, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨158, [(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨159, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨160, [(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨161, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨162, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨163, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨164, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨165, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨166, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨167, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨168, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨169, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨172, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨173, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨174, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨175, [(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨176, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨177, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨198, [(212,216),(216,224),(224,232)]⟩,
  ⟨199, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨201, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨203, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨205, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨207, [(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨209, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨212, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨213, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨214, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨215, [(120,122),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨216, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨217, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨218, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨219, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨220, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨224, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨225, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨226, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨227, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨228, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨229, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨231, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨232, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨233, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨235, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨236, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨239, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨242, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨244, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨247, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨248, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨249, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨250, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨251, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨255, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 76 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨2, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨7, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨9, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨11, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨16, [(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(144,146),(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(144,146),(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(142,144),(144,146),(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(144,146),(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(144,146),(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(146,148),(148,150),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨23, [(146,148),(148,150),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨25, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨26, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨27, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨28, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨29, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨30, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨31, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨32, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨33, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨34, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨35, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨37, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨38, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨39, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨41, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨42, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(216,224),(224,232),(232,236)]⟩,
  ⟨43, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(220,224),(224,228)]⟩,
  ⟨44, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨45, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨46, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨47, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨48, [(140,142),(142,144),(144,146),(146,148),(148,150),(156,160)]⟩,
  ⟨49, [(140,142),(142,144),(144,146),(146,148),(148,150),(156,160)]⟩,
  ⟨50, [(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨51, [(146,148)]⟩,
  ⟨58, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨59, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨60, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨61, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨62, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨63, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨64, [(224,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨65, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨66, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨67, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨68, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨71, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨72, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨73, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨76, [(192,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨77, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨78, [(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨79, [(188,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨80, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨81, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨82, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨83, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨84, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨85, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨86, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨87, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨88, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨89, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨90, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256)]⟩,
  ⟨92, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨94, [(220,224),(224,228),(228,232)]⟩,
  ⟨98, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨99, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨100, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨101, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨102, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨103, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨106, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨108, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(156,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨125, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨126, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨127, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨128, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨129, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨134, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨135, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨141, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨142, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨143, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨144, [(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨145, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨146, [(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨147, [(260,264),(264,268)]⟩,
  ⟨148, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨149, [(200,204),(204,208),(208,224),(224,232),(232,236),(252,256),(256,260),(260,264)]⟩,
  ⟨150, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨151, [(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨152, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨153, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨154, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨155, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨156, [(172,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨157, [(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨158, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨159, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨160, [(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨161, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨162, [(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨163, [(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨164, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨165, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨166, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨167, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨168, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨169, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨171, [(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨172, [(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨173, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224)]⟩,
  ⟨174, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨175, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨176, [(164,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨177, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨199, [(212,216),(216,224),(224,232)]⟩,
  ⟨200, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨202, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨210, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨213, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨214, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨215, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨217, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨218, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨226, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨227, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨228, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨230, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨232, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨233, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨234, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨236, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨237, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨243, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨245, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨246, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨247, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨248, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨249, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨250, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨251, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨252, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨253, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨255, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 68 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨3, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨12, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨15, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨18, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨20, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨22, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨23, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨25, [(160,162),(162,164),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨26, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨27, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨28, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨29, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨30, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨31, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨32, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨33, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨34, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨35, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨37, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨38, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨39, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨40, [(208,224),(224,240),(240,248)]⟩,
  ⟨41, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨42, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨43, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(220,224),(224,228),(228,232)]⟩,
  ⟨44, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162)]⟩,
  ⟨45, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨46, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨47, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨48, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨49, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨50, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨51, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨52, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨53, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨54, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨58, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨59, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨60, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308)]⟩,
  ⟨61, [(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨62, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨63, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨64, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨65, [(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨66, [(220,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨67, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨70, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨71, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨72, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨73, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨76, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨77, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨78, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨79, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨80, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨81, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨82, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨83, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨84, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨85, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨86, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨87, [(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨88, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨89, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨90, [(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨92, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨94, [(220,224),(224,228),(228,232)]⟩,
  ⟨99, [(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨100, [(162,164),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220)]⟩,
  ⟨101, [(160,162),(162,164),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨102, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨103, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(158,160),(160,162),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨107, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(160,162),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨126, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨130, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨135, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨143, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨144, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨145, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨146, [(260,264)]⟩,
  ⟨148, [(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨149, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨150, [(196,200),(200,208),(208,224),(224,240),(240,244),(256,260)]⟩,
  ⟨151, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨152, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨153, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨154, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨155, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨156, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨157, [(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨158, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨159, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨160, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨161, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨162, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨163, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨164, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨165, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨166, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨167, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨168, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨169, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨172, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨173, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨174, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨175, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨176, [(158,160),(160,162),(164,168),(168,172),(172,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨177, [(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨199, [(212,216),(216,224),(224,232)]⟩,
  ⟨200, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨202, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨204, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨210, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨213, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨214, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨215, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨216, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨217, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨218, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨219, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨223, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨224, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨225, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨226, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨227, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨230, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨232, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨233, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨238, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨242, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨246, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨247, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨248, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨249, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨250, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨251, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨252, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨255, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 68 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨5, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨15, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨18, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨19, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨20, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨22, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨23, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨24, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨25, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨26, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨27, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨28, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨29, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨30, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨31, [(180,182),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨32, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨33, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨34, [(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨35, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨37, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨38, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨39, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨40, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨41, [(208,224),(224,232),(232,240),(240,244)]⟩,
  ⟨42, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨43, [(140,142),(142,144),(144,146),(146,148),(148,150),(220,224),(224,228),(228,232)]⟩,
  ⟨44, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158)]⟩,
  ⟨45, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨46, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨47, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨48, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨49, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨50, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨51, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨52, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨53, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨54, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨55, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨58, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨59, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨60, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨61, [(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨62, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨63, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨64, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨65, [(224,240),(240,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨66, [(220,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨67, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨69, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨70, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨71, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨72, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨73, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨74, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨76, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨78, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨79, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨80, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨81, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨82, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨83, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨84, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨85, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨86, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨87, [(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨88, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨89, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨90, [(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨91, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨92, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨93, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨94, [(220,224),(224,228),(228,232)]⟩,
  ⟨98, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨99, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200)]⟩,
  ⟨100, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨101, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨102, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨103, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨104, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨105, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨108, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨115, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(166,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨132, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨133, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨134, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨143, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨144, [(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨145, [(252,256),(256,260)]⟩,
  ⟨148, [(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨149, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨150, [(196,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨151, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨152, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨153, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨154, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨155, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨156, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨158, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨159, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨160, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨161, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨162, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨163, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨164, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨165, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨166, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨167, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨169, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨172, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨173, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨174, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216)]⟩,
  ⟨175, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208)]⟩,
  ⟨176, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨177, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨199, [(212,216),(216,224),(224,232)]⟩,
  ⟨200, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨201, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨202, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨212, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨213, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨214, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨215, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨216, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨217, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨218, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨219, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨220, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨221, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨222, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨224, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨225, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨226, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨228, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨231, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨232, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨233, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨236, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨242, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨243, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨250, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨251, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨253, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨255, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 68 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨2, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨6, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨7, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨8, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨9, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨10, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨11, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨12, [(150,152),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(150,152),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨14, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨15, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨16, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨18, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨19, [(144,146),(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨20, [(144,146),(146,148),(148,150),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨21, [(146,148),(148,150),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨22, [(148,150),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨23, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨24, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨26, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨27, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨28, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨36, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨37, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨40, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨41, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨42, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(216,224),(224,228),(228,232)]⟩,
  ⟨43, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨44, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨45, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨46, [(140,142),(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨47, [(142,144),(144,146),(146,148),(148,150)]⟩,
  ⟨48, [(144,146),(146,148),(148,150)]⟩,
  ⟨49, [(146,148),(148,150)]⟩,
  ⟨50, [(148,150)]⟩,
  ⟨56, [(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨57, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨58, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨59, [(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨60, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨61, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨62, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨63, [(224,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨64, [(220,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨65, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨66, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨67, [(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨70, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨71, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨72, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨73, [(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨74, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨76, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨77, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨78, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨79, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨80, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨81, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨82, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨83, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨84, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨85, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨86, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨87, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨88, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨89, [(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨90, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨91, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨92, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨93, [(220,224),(224,232),(232,236)]⟩,
  ⟨97, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨98, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨99, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨100, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨101, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨102, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨103, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨105, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨106, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨108, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨109, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨112, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(156,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨126, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨127, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨128, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨135, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨143, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨144, [(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨145, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨146, [(260,264),(264,268)]⟩,
  ⟨147, [(212,216),(216,224),(224,228)]⟩,
  ⟨148, [(204,208),(208,216),(216,224),(224,232),(232,236),(252,256),(256,260),(260,264)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨150, [(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨151, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨152, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨153, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨154, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨155, [(172,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨156, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨157, [(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨158, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨159, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨160, [(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨161, [(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨162, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨163, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨164, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨165, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨166, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨167, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨168, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨169, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨170, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨171, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨172, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨173, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216)]⟩,
  ⟨174, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨175, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨198, [(212,216),(216,224),(224,232)]⟩,
  ⟨199, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨201, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨212, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨213, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨215, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨216, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨217, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨218, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨219, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨226, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨227, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨231, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨233, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨236, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨244, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨245, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨246, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨247, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨248, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨249, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨250, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨251, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨252, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨254, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨255, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 76 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨2, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(164,166),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨9, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨11, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨14, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨16, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨18, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨19, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨20, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨21, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨22, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨23, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨24, [(160,162),(162,164),(164,166),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(164,166),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨26, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨27, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨28, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨29, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨30, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨36, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨37, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(208,224),(224,232),(232,240),(240,244)]⟩,
  ⟨41, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨42, [(142,144),(144,146),(146,148),(148,150),(216,224),(224,232)]⟩,
  ⟨43, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160)]⟩,
  ⟨44, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨45, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨46, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨47, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨48, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨49, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨50, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨51, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨52, [(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨56, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨57, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨58, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨59, [(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨60, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨61, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨62, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨63, [(224,240),(240,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨64, [(220,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨65, [(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨66, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨67, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨70, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨71, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨72, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨73, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨74, [(192,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨75, [(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨76, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨77, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨78, [(188,192),(192,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨79, [(188,192),(192,208),(208,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨80, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨81, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨82, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨83, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨84, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨85, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨86, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨87, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨88, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨89, [(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨90, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨91, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨92, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨93, [(220,224),(224,232),(232,236)]⟩,
  ⟨98, [(162,164),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨99, [(160,162),(162,164),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨100, [(160,162),(162,164),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨101, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨102, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨103, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨106, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨134, [(192,256),(256,272),(272,280)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨143, [(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨144, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨145, [(256,260),(260,264)]⟩,
  ⟨147, [(212,216),(216,224),(224,228)]⟩,
  ⟨148, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,232),(232,240),(240,244)]⟩,
  ⟨150, [(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨151, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨152, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨153, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨154, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨155, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨156, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨158, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨159, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨160, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨161, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨162, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨163, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨164, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨165, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨166, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨167, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨168, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨169, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨170, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨171, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224)]⟩,
  ⟨172, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨173, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨174, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨175, [(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨198, [(212,216),(216,224),(224,232)]⟩,
  ⟨199, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨201, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨203, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨205, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(162,164),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨209, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨212, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨213, [(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨215, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨217, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨218, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨224, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨225, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨226, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨228, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨231, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨232, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨233, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨234, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨236, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨240, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨244, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨246, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨247, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨248, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨249, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨250, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨251, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨252, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨254, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨255, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 76 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨16, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨22, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨23, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨24, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨26, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨27, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨28, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨29, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨31, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨32, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨37, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(208,224),(224,240),(240,244)]⟩,
  ⟨41, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨42, [(216,224),(224,232)]⟩,
  ⟨43, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156)]⟩,
  ⟨44, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160)]⟩,
  ⟨45, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨46, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨47, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨48, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨49, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨50, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨51, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨52, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨56, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨57, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨58, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨59, [(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨60, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨61, [(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨62, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨63, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨64, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨65, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨69, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨70, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨71, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨72, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨73, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨74, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨75, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨76, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨77, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨78, [(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨79, [(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨80, [(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨81, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨82, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨83, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨84, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨85, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨86, [(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨87, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨88, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨89, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨90, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨91, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨92, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨93, [(216,224),(224,232),(232,236)]⟩,
  ⟨97, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨98, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196)]⟩,
  ⟨99, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨100, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220)]⟩,
  ⟨101, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨102, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨103, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨105, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨107, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨108, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(168,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(182,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨133, [(190,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨134, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨137, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨143, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨144, [(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨147, [(212,216),(216,224),(224,228)]⟩,
  ⟨148, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨149, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨150, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨151, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨152, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨153, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨154, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨155, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨156, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨158, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨159, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨160, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨161, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨162, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨163, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨164, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨165, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨166, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨167, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨168, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨169, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨170, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨171, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨172, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216)]⟩,
  ⟨173, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨174, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨175, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨198, [(212,216),(216,224),(224,232)]⟩,
  ⟨199, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(192,194),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨201, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨203, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨205, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨207, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨209, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨212, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨213, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨215, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨217, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨218, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨219, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨221, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨223, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨224, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨225, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨226, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨227, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨228, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨229, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨230, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨231, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨232, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨233, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨242, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨244, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨248, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨249, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨250, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨251, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨255, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 76 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((208:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((77824:ℝ)/65536)
    · have hL1 : f ∈ Icc ((69632:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 72| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 72 200 8 8 69632 73728 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 72| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 72 200 8 8 73728 77824 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : α ≤ ((72:ℝ)*(Real.pi/512))
      · have hL2 : α ∈ Icc ((64:ℝ)*(Real.pi/512)) ((72:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut2⟩
        have A : |α-angle 68| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 68 200 4 8 77824 81920 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : α ∈ Icc ((72:ℝ)*(Real.pi/512)) ((80:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,ha.2⟩
        have A : |α-angle 76| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 76 200 4 8 77824 81920 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
  · have hR0 : β ∈ Icc ((208:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : α ≤ ((72:ℝ)*(Real.pi/512))
    · have hL1 : α ∈ Icc ((64:ℝ)*(Real.pi/512)) ((72:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut1⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 68| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 68 216 4 8 69632 73728 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((77824:ℝ)/65536)
        · have hL3 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 68| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 216| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 68 216 4 8 73728 77824 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
        · have hR3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 68| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 216| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 68 216 4 8 77824 81920 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
    · have hR1 : α ∈ Icc ((72:ℝ)*(Real.pi/512)) ((80:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,ha.2⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 76| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 76 216 4 8 69632 73728 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((77824:ℝ)/65536)
        · have hL3 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 76| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 216| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 76 216 4 8 73728 77824 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
        · have hR3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 76| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 216| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 76 216 4 8 77824 81920 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
