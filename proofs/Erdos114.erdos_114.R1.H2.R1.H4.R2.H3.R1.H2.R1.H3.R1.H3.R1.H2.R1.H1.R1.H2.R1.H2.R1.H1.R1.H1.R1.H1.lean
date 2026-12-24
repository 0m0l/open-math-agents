import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  ⟨0, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨1, [(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨2, [(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨3, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨4, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨5, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨6, [(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨7, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨8, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨9, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨10, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨11, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨12, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨13, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨14, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨15, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨16, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨17, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨18, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨19, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨20, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨21, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨22, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨23, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨24, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨25, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨26, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨27, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨28, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨29, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨30, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨32, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨33, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨34, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨35, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨36, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨37, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨39, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨40, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨42, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨43, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨44, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨45, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨46, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨47, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨48, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨49, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨50, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨51, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨52, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨53, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨54, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨55, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨56, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨57, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨58, [(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨59, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨60, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨61, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨62, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨63, [(120,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨64, [(120,124),(124,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨65, [(124,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨66, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨67, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨68, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨69, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨70, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨71, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨72, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨73, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨74, [(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨75, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨76, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨77, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨79, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,268)]⟩,
  ⟨81, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨82, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨83, [(188,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨84, [(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨85, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨86, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨87, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨88, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨89, [(212,216),(216,224),(224,228)]⟩,
  ⟨90, [(216,220),(220,224),(224,228)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨117, [(204,208),(208,224),(224,232)]⟩,
  ⟨118, [(200,208),(208,224),(224,240)]⟩,
  ⟨119, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨120, [(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨121, [(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(188,192),(192,224),(224,256)]⟩,
  ⟨123, [(188,192),(192,256),(256,260)]⟩,
  ⟨124, [(188,192),(192,256),(256,264)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨128, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,280)]⟩,
  ⟨132, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨139, [(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨143, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨144, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨145, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨146, [(216,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨147, [(208,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨148, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨150, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨151, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨152, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨153, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨154, [(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨155, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨156, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨158, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨159, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨160, [(156,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨161, [(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨162, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨163, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨164, [(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨165, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨166, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨167, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨168, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨169, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨171, [(128,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨172, [(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨173, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨174, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨175, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨176, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨177, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨178, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨179, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨180, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨181, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨182, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨183, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨184, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨185, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨186, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨187, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨188, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨189, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨190, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨191, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨192, [(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨193, [(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨194, [(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨195, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨196, [(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨197, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(220,224),(224,228)]⟩,
  ⟨198, [(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨200, [(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨201, [(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨202, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨203, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨204, [(160,164),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨205, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨206, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨207, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨208, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨209, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨210, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨211, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨212, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨213, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨214, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨215, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨216, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨217, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨218, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨219, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨220, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨221, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨222, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨223, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(264,268),(268,272)]⟩,
  ⟨224, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨225, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨226, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨227, [(216,224),(224,232)]⟩,
  ⟨228, [(216,224),(224,232)]⟩,
  ⟨229, [(216,224),(224,232)]⟩,
  ⟨230, [(216,224),(224,232)]⟩,
  ⟨231, [(220,224),(224,228)]⟩,
  ⟨232, [(220,224),(224,228)]⟩,
  ⟨234, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨235, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨236, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨237, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨238, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨239, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨240, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨241, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨242, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨243, [(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨244, [(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨245, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨246, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨247, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨248, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨249, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,228),(228,232)]⟩,
  ⟨250, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨251, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨252, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨253, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 88 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨1, [(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨2, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨3, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340)]⟩,
  ⟨4, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨5, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨6, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨7, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨8, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨9, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨10, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨11, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨12, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨13, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨14, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨15, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨16, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨17, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨18, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨19, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨20, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨21, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨22, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨23, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨24, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨25, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨26, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨27, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨28, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨29, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨30, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨32, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨33, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨35, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨36, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨37, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(208,224),(224,240),(240,248)]⟩,
  ⟨39, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨40, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨42, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196)]⟩,
  ⟨43, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨44, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨45, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨46, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨47, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨48, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨49, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨50, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨51, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨52, [(100,102),(102,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨53, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨54, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨55, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨56, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨57, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨58, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨59, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨60, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨61, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨62, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨63, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨64, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨65, [(118,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨66, [(120,122),(122,124),(124,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨67, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨68, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨69, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨70, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨71, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨72, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨73, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨74, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨75, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨76, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨77, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨78, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨79, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨80, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨81, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨82, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨83, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨84, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨85, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨86, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨87, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨88, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨89, [(212,216),(216,224),(224,232)]⟩,
  ⟨90, [(216,220),(220,224),(224,228)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨119, [(212,216),(216,224)]⟩,
  ⟨120, [(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨121, [(200,208),(208,224),(224,240)]⟩,
  ⟨122, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨123, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨124, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨125, [(192,208),(208,224),(224,256)]⟩,
  ⟨126, [(192,256),(256,260)]⟩,
  ⟨127, [(192,256),(256,264)]⟩,
  ⟨128, [(192,256),(256,264),(264,268)]⟩,
  ⟨129, [(192,256),(256,264),(264,268)]⟩,
  ⟨130, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨131, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨132, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨137, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨143, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨144, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨145, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨146, [(216,224),(224,228),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨147, [(208,216),(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨148, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨150, [(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨151, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨152, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨153, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨154, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨155, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨156, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨157, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨158, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨159, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨160, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨161, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨162, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨163, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨164, [(140,142),(142,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨165, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨166, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨167, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨168, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨169, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨170, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨171, [(126,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨172, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨173, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨174, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨175, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨176, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨177, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨178, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨179, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨180, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨181, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨182, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨183, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨184, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨185, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨186, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨187, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨188, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨189, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨190, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨191, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨192, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨193, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨194, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨195, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨196, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨197, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(220,224),(224,228)]⟩,
  ⟨198, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨200, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨201, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨202, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨203, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨204, [(204,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨205, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨206, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨207, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨208, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨209, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨210, [(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨211, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨212, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨213, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨214, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨215, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨216, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨217, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨218, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨219, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨220, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨221, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨222, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨223, [(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨224, [(208,224),(224,240),(240,244)]⟩,
  ⟨225, [(212,216),(216,224),(224,240)]⟩,
  ⟨226, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨227, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨228, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨229, [(216,224),(224,232)]⟩,
  ⟨230, [(216,224),(224,232)]⟩,
  ⟨231, [(160,162),(162,164),(164,166),(166,168),(216,224),(224,232)]⟩,
  ⟨232, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(216,224),(224,228)]⟩,
  ⟨233, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(220,224),(224,228)]⟩,
  ⟨234, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨235, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨236, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨237, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨238, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨239, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨240, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,228)]⟩,
  ⟨241, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨242, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,228)]⟩,
  ⟨243, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨244, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨245, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨246, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨247, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨248, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨249, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(216,224),(224,228),(228,232)]⟩,
  ⟨250, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨251, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨252, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨253, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 88 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(190,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨3, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨4, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨5, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨6, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨7, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨8, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨10, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨11, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨12, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨13, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨14, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨15, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨16, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨17, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨18, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨19, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨20, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨21, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨22, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨23, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨24, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨27, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨28, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨29, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨33, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨36, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨37, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨38, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(206,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨39, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨40, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨42, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194)]⟩,
  ⟨43, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨44, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨45, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨46, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨47, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨48, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨49, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨50, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨51, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨52, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨53, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨54, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨55, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨56, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨57, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨58, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨59, [(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨60, [(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨61, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨62, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨63, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨64, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨65, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨66, [(118,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨67, [(120,124),(124,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨68, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨69, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨70, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨71, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨72, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨73, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨74, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨75, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨76, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨77, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨78, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨79, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨80, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨81, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨82, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨83, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨84, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨85, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨86, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨87, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨88, [(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨89, [(208,210),(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨90, [(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨91, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨92, [(222,224),(224,226)]⟩,
  ⟨122, [(218,220),(220,222)]⟩,
  ⟨123, [(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨124, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨125, [(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨126, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,258),(258,260)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨130, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨131, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨132, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨133, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨134, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨138, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨142, [(222,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨143, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨144, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨145, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨146, [(212,214),(214,216),(216,224),(224,228),(228,230),(230,232),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨147, [(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨148, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨149, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨150, [(188,190),(190,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨151, [(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨152, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨153, [(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨154, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨155, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨157, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨158, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨159, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨160, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨161, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨162, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨163, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨164, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨165, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨166, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨167, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨168, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨169, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨170, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨171, [(126,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨172, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨173, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨174, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨175, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨176, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨177, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨178, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨179, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨180, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨181, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨182, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨183, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨184, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨185, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨186, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨187, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨188, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨189, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨190, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨191, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨192, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨193, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨194, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨195, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨196, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨197, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨198, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨200, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨201, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨202, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨203, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨204, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨205, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨206, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨207, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨208, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨209, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨210, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨211, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨212, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨213, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨214, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨215, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨216, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨217, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨218, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨219, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨220, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨221, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨222, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨223, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨224, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨225, [(206,208),(208,224),(224,240),(240,242),(242,244),(280,284),(284,288),(288,292)]⟩,
  ⟨226, [(208,224),(224,240)]⟩,
  ⟨227, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨228, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨229, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨230, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨231, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨232, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(216,224),(224,232)]⟩,
  ⟨233, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(216,224),(224,228),(228,230)]⟩,
  ⟨234, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(218,220),(220,224),(224,228)]⟩,
  ⟨235, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨236, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨237, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨238, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨239, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨240, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,228),(228,230)]⟩,
  ⟨241, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,228),(228,230)]⟩,
  ⟨242, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨243, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨244, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨245, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨246, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨247, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨248, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨249, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(216,218),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨251, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨252, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨253, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨254, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨255, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 88 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨1, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨2, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨3, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨5, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨6, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨7, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨8, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨9, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨12, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨13, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨14, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨15, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨16, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨17, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨18, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨19, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨20, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨21, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨22, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨23, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨24, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨27, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨28, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨29, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨31, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨32, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨33, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨34, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨35, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨36, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨37, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨38, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨39, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨40, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(216,218),(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,182),(182,184),(184,186),(222,224),(224,226)]⟩,
  ⟨42, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190)]⟩,
  ⟨43, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨44, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨45, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨46, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨47, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨48, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨49, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨50, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨51, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨52, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨53, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨54, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨55, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨56, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨57, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨58, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨59, [(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨60, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨61, [(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨62, [(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨63, [(108,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨64, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨65, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨66, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨67, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨68, [(120,124),(124,128),(128,160),(160,192),(192,256),(256,272)]⟩,
  ⟨69, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨70, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨71, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨72, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨73, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨74, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨75, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨76, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨77, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262)]⟩,
  ⟨78, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨79, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨80, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨81, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨82, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨83, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨84, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨85, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨86, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨87, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨88, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨89, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨90, [(210,212),(212,216),(216,224),(224,232)]⟩,
  ⟨91, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨92, [(222,224),(224,226)]⟩,
  ⟨126, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨127, [(208,224),(224,240),(240,242)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨130, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨131, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨132, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨133, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨134, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨136, [(206,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨137, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨138, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨139, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨141, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨142, [(226,228),(228,230),(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨143, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨144, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨145, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨146, [(212,214),(214,216),(216,224),(224,228),(228,230),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨147, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨148, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨149, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨151, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨154, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨155, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨156, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨157, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨158, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨159, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨160, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨161, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨162, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨163, [(140,142),(142,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨164, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨165, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨166, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨167, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨168, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨169, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨170, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨171, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨172, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨173, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨174, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨175, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨176, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨177, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨178, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨179, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨180, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨181, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨182, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨183, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨184, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨185, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨186, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨187, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨188, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨189, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨190, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨191, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨192, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨193, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨194, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨195, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨196, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨197, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨198, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨199, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨200, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨201, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨202, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨203, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨204, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨205, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨206, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨207, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨208, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨209, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨210, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨211, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨212, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨213, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨214, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨215, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨216, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨217, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨218, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨219, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨220, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨221, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨222, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨223, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨224, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨225, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨226, [(206,208),(208,224),(224,240),(240,242),(242,244),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨227, [(208,224),(224,240),(240,242),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨228, [(208,224),(224,240),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296)]⟩,
  ⟨229, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨230, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(210,212),(212,216),(216,224),(224,232),(232,236),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨231, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(212,216),(216,224),(224,232),(232,234),(284,286),(286,288),(288,290)]⟩,
  ⟨232, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(214,216),(216,224),(224,232),(232,234),(288,290)]⟩,
  ⟨233, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(216,224),(224,232)]⟩,
  ⟨234, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨235, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,214),(220,224),(224,228)]⟩,
  ⟨236, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨237, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨238, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨239, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨240, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,228),(228,230)]⟩,
  ⟨241, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,228),(228,230)]⟩,
  ⟨242, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨243, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨244, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨245, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨246, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨247, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨248, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨249, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨251, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨252, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨253, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨254, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 88 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨1, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨2, [(190,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨3, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨4, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨5, [(182,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨11, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨12, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨13, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨16, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨17, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨18, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨19, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨20, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨21, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨22, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨23, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨24, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨25, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨26, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨27, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨28, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨29, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨30, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨31, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨32, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨33, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨34, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨35, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨36, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨37, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨38, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨39, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨40, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨41, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(222,224),(224,226)]⟩,
  ⟨42, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨43, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨44, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨45, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨46, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨47, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨48, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨49, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨50, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨51, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨52, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨53, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨54, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨55, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨56, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨57, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨58, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨59, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨60, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨61, [(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨62, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨63, [(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨64, [(106,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨65, [(108,110),(110,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨66, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨67, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨68, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨69, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨70, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨71, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨72, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨73, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨74, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨75, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨76, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨77, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨78, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨79, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨80, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨81, [(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨82, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨83, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨84, [(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨85, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨86, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨87, [(194,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨88, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨89, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨90, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨91, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨92, [(220,222),(222,224),(224,226)]⟩,
  ⟨129, [(216,224),(224,232),(232,236)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,242)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨133, [(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨134, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨135, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨136, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨137, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨138, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨139, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨140, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨141, [(222,224),(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨142, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨143, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨144, [(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨145, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨146, [(212,214),(214,216),(216,224),(224,228),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨148, [(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨151, [(182,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨153, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨154, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨155, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨156, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨157, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨158, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨159, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨160, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨161, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨162, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨163, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨164, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨165, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨166, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨167, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨168, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨169, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨170, [(124,126),(126,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨171, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨172, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨173, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨174, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨175, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨176, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨177, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨178, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨179, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨180, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨181, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨182, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨183, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨184, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨185, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨186, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨187, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨188, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨189, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨190, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨191, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨192, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨193, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨194, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨195, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166)]⟩,
  ⟨197, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨198, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨199, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨200, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨201, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨202, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨203, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨204, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨205, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨206, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨207, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨208, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨209, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨210, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨211, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨212, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨213, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨214, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨215, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨216, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨217, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨218, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨219, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨220, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨221, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨222, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨223, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨224, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨225, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨226, [(204,208),(208,224),(224,240),(240,244),(244,246),(246,248),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨227, [(206,208),(208,224),(224,240),(240,242),(242,244),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨228, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(206,208),(208,224),(224,240),(240,242),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨229, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(208,224),(224,240),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨230, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨231, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(212,216),(216,224),(224,232),(232,236),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨232, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(212,216),(216,224),(224,232),(232,234),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨233, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198),(214,216),(216,224),(224,232),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨234, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(216,224),(224,228),(228,230),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨235, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,218),(218,220),(220,224),(224,228),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨236, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224),(224,226),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨237, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨238, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨239, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨240, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨241, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,228),(228,230)]⟩,
  ⟨242, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨243, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨244, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨245, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨246, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨247, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨248, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨249, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨250, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨251, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨252, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨253, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨254, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨255, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 88 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨1, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨2, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨3, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨4, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨5, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨6, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨7, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨8, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨9, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨10, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨11, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨12, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨13, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨14, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨15, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨16, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨17, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨18, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨19, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨20, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨21, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨22, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨23, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨24, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨25, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨26, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨27, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨28, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨29, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨30, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨32, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨33, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨34, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨35, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨36, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨37, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨39, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨40, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨42, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨43, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨44, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨45, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨46, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨47, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨48, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨49, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨50, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨51, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨52, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨53, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨54, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨55, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨56, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨57, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨58, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨59, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨60, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨61, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨62, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨63, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨64, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨65, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨66, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨67, [(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨68, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨69, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨70, [(144,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨71, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨72, [(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨73, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨74, [(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨75, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨76, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨77, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨78, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨79, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨80, [(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨81, [(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨82, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨83, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨84, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨85, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨86, [(216,220),(220,224),(224,232)]⟩,
  ⟨87, [(216,220),(220,224),(224,232)]⟩,
  ⟨88, [(220,224),(224,228)]⟩,
  ⟨89, [(220,224),(224,228)]⟩,
  ⟨90, [(220,224),(224,228)]⟩,
  ⟨110, [(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨111, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨112, [(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(176,180),(180,184),(184,192),(192,256)]⟩,
  ⟨117, [(176,192),(192,256),(256,260)]⟩,
  ⟨118, [(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨125, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨135, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨140, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨143, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨144, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨145, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨146, [(216,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨147, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨150, [(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨151, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨152, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨153, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨154, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨155, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨156, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨158, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨159, [(156,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨160, [(156,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨161, [(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨162, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨163, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨164, [(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨165, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨166, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨167, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨168, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨169, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨171, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨172, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨173, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨174, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨175, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨176, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨177, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨178, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨179, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨180, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨181, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨182, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨183, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨184, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨185, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨186, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨187, [(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨188, [(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨189, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨190, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨191, [(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨192, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨193, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨194, [(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨195, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨196, [(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨197, [(152,156),(156,160),(160,164),(164,168),(168,172),(220,224),(224,228)]⟩,
  ⟨198, [(220,224),(224,232),(232,236)]⟩,
  ⟨199, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨200, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨201, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨203, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨204, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨205, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨206, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨207, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨210, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨212, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨213, [(208,224),(224,240),(240,248)]⟩,
  ⟨214, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨215, [(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(208,224),(224,240)]⟩,
  ⟨217, [(208,224),(224,240)]⟩,
  ⟨218, [(208,224),(224,240)]⟩,
  ⟨219, [(208,224),(224,240)]⟩,
  ⟨220, [(208,224),(224,240)]⟩,
  ⟨221, [(208,224),(224,240)]⟩,
  ⟨222, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨223, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨224, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨225, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨226, [(212,216),(216,224),(224,232)]⟩,
  ⟨227, [(164,168),(168,172),(172,176),(176,180),(180,184),(212,216),(216,224),(224,232)]⟩,
  ⟨228, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨229, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨230, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨232, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨233, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨235, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨236, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨237, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨238, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨239, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨240, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨241, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨242, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨243, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨244, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨245, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨247, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212)]⟩,
  ⟨248, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨249, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨250, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨251, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨252, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨253, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨254, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨255, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 88 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨1, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨3, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨4, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨5, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨6, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨7, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨8, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨9, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨10, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨11, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨12, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨13, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨14, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨15, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨16, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨17, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨18, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨19, [(132,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨20, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨21, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨22, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨23, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨24, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨27, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨28, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨29, [(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(106,108),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨33, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨35, [(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨36, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨37, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(208,224),(224,240),(240,248)]⟩,
  ⟨39, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨40, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨42, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨43, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨44, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨45, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨46, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨47, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨48, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨49, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨50, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨51, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨52, [(104,106),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨53, [(104,106),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨54, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨55, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨56, [(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨57, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨58, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨59, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨60, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨61, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨62, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨63, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨64, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨65, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨66, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨67, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨68, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨69, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨70, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨71, [(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨72, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨73, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨74, [(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨75, [(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨76, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨77, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨78, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨79, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨80, [(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨81, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨82, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨83, [(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨84, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨85, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨86, [(212,216),(216,224),(224,232)]⟩,
  ⟨87, [(216,224),(224,232)]⟩,
  ⟨88, [(216,224),(224,232)]⟩,
  ⟨89, [(220,224),(224,232)]⟩,
  ⟨90, [(220,224),(224,228)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨112, [(204,208),(208,212),(212,216),(216,224)]⟩,
  ⟨113, [(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨114, [(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨115, [(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨116, [(184,188),(188,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(180,184),(184,192),(192,256)]⟩,
  ⟨119, [(180,184),(184,192),(192,256)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨125, [(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨128, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨133, [(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨143, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨144, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨145, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨146, [(216,224),(224,232),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨147, [(208,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨151, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨152, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨153, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨154, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨155, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨158, [(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨159, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨160, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨161, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨162, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨163, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨164, [(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨165, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨166, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨167, [(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨168, [(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨169, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨171, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨172, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨173, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨174, [(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨175, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨176, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨177, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨178, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨179, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨180, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨181, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨182, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨183, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨184, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨185, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨186, [(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨187, [(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨188, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨189, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨190, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨191, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨192, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨193, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨194, [(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨195, [(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨197, [(220,224),(224,228)]⟩,
  ⟨198, [(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨200, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨201, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨203, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨204, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨205, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨206, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨207, [(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨210, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨211, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨212, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨213, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨214, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨215, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨216, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨217, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(204,208),(208,224),(224,240)]⟩,
  ⟨219, [(204,208),(208,224),(224,240)]⟩,
  ⟨220, [(208,224),(224,240)]⟩,
  ⟨221, [(208,224),(224,240)]⟩,
  ⟨222, [(208,224),(224,240)]⟩,
  ⟨223, [(208,224),(224,240)]⟩,
  ⟨224, [(208,224),(224,240)]⟩,
  ⟨225, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨226, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨227, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨228, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨229, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨230, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨232, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨233, [(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨236, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨237, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨238, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨239, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨240, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨241, [(104,106),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨242, [(102,104),(104,106),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨243, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨244, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨245, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨246, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212)]⟩,
  ⟨247, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨248, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨249, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨250, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨251, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨252, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨253, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨254, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨255, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 88 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨1, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨2, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨3, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨4, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨5, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨6, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨7, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨8, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨9, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨10, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨11, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨12, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨13, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨14, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨15, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨16, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨17, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨18, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨19, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨20, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨21, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨22, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨23, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨24, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨26, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨28, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨29, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨33, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨36, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨37, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(208,212),(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨39, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨40, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨42, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨43, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨44, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨45, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨46, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨47, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨48, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨49, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨50, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨51, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨52, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨53, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨54, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨55, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨56, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨57, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨58, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨59, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨60, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨61, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨62, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨63, [(116,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨64, [(118,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨65, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨66, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨67, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨68, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨69, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨70, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨71, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨72, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨73, [(146,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨74, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨75, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨76, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨77, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨78, [(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨79, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨80, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨81, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨82, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨83, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨84, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨85, [(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨86, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨87, [(212,216),(216,224),(224,232)]⟩,
  ⟨88, [(216,224),(224,232)]⟩,
  ⟨89, [(216,224),(224,232)]⟩,
  ⟨90, [(220,224),(224,232)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨115, [(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨116, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨117, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨118, [(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨119, [(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨120, [(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(186,188),(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(186,188),(188,192),(192,256)]⟩,
  ⟨123, [(188,192),(192,256),(256,260)]⟩,
  ⟨124, [(188,192),(192,256),(256,264)]⟩,
  ⟨125, [(188,192),(192,256),(256,264)]⟩,
  ⟨126, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨128, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨129, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨131, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨132, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨133, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨143, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨144, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨145, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨146, [(216,224),(224,228),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨151, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨154, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨155, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨156, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨157, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨158, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨159, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨160, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨161, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨162, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨163, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨164, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨165, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨166, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨167, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨168, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨169, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨170, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨171, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨172, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨173, [(124,126),(126,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨174, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨175, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨176, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨177, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨178, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨179, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨180, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨181, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨182, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨183, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨184, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨185, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨186, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨187, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨188, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨189, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨190, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨191, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨192, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨193, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨194, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨195, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨197, [(220,224),(224,228),(228,232)]⟩,
  ⟨198, [(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨200, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨201, [(208,216),(216,224),(224,240),(240,248)]⟩,
  ⟨202, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨203, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨204, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨205, [(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨206, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨207, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨208, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨209, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨210, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨211, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨212, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨213, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨214, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨215, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨216, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨217, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨218, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨220, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨221, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨222, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨223, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨224, [(208,224),(224,240)]⟩,
  ⟨225, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(208,224),(224,240)]⟩,
  ⟨226, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(208,224),(224,240)]⟩,
  ⟨227, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨228, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨229, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨230, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨232, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨233, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨237, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨238, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨239, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨240, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨241, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨242, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨243, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨244, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨245, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨246, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨247, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨248, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨249, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨250, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨251, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨252, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨253, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨254, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨255, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 88 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨1, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨2, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356)]⟩,
  ⟨3, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨4, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨5, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨6, [(172,174),(174,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨7, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨8, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨9, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨10, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨11, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨12, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨14, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨15, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨16, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨17, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨18, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨19, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨20, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨21, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨22, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨23, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨24, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨25, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨26, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨28, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨29, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨33, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨36, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨37, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨38, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨39, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨40, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(216,218),(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(222,224),(224,226)]⟩,
  ⟨42, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨43, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨44, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨45, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨46, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨47, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨48, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨49, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨50, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨51, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨52, [(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨53, [(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨54, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨55, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨56, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨57, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨58, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨59, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨60, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨61, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨62, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨63, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨64, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨65, [(116,118),(118,120),(120,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨66, [(120,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨67, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨68, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨69, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨70, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨71, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨72, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨73, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨74, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨75, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨76, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨77, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨78, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨79, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨80, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨81, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨82, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨83, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨84, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨85, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨86, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨87, [(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨88, [(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨89, [(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨90, [(216,224),(224,232)]⟩,
  ⟨91, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨92, [(222,224),(224,226)]⟩,
  ⟨118, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨119, [(200,202),(202,204),(204,208),(208,224),(224,232),(232,234)]⟩,
  ⟨120, [(198,200),(200,208),(208,224),(224,240)]⟩,
  ⟨121, [(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨122, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨124, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨125, [(192,208),(208,224),(224,256),(256,258)]⟩,
  ⟨126, [(192,256),(256,260)]⟩,
  ⟨127, [(192,256),(256,260),(260,264)]⟩,
  ⟨128, [(192,256),(256,264),(264,266)]⟩,
  ⟨129, [(192,256),(256,264),(264,268)]⟩,
  ⟨130, [(192,256),(256,264),(264,268)]⟩,
  ⟨131, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨132, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨137, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨138, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨142, [(222,224),(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨143, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨144, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨145, [(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(228,230),(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨148, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨151, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨152, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨153, [(172,174),(174,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨154, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨155, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨156, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨157, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨158, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨159, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨160, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨161, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨162, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨163, [(142,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨164, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨165, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨166, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨167, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨168, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨169, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨170, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨171, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨172, [(124,126),(126,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨173, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨174, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨175, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨176, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨177, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨178, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨179, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨180, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨181, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨182, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨183, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨184, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨185, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨186, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨187, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨188, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨189, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨190, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨191, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨192, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨193, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨194, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨197, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨198, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨199, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨200, [(208,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨201, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨202, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨203, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨204, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨205, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨206, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨207, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨208, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨209, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨210, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨211, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨212, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨213, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨215, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨216, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨217, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨218, [(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨219, [(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨220, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨221, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨222, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨223, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨224, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨225, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(202,204),(204,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨226, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨227, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨228, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨229, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨230, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨231, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨232, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨233, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨234, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨237, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨238, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,240)]⟩,
  ⟨239, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨241, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨242, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨243, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨244, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨245, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨246, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨247, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨248, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212),(222,224),(224,226),(226,228)]⟩,
  ⟨249, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨250, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨251, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨252, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨253, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨254, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨255, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 88 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,190),(190,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨1, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨2, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨3, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨4, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨5, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨6, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362)]⟩,
  ⟨7, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨8, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨9, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨10, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨11, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨12, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨13, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨14, [(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨15, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨16, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨17, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨18, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨19, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨20, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨21, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨22, [(125,126),(126,127),(127,128),(128,129),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨23, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨24, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨25, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨26, [(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨27, [(107,108),(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨28, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨29, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨30, [(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨31, [(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨32, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨33, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨34, [(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨35, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨36, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨37, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨38, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨39, [(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨40, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(222,224),(224,226)]⟩,
  ⟨42, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨43, [(91,92),(92,93),(93,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨44, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨45, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨46, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨47, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨48, [(91,92),(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨49, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨50, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨51, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨52, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨53, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨54, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨55, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨56, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨57, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨58, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨59, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨60, [(103,104),(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨61, [(105,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨62, [(106,107),(107,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨63, [(108,109),(109,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨64, [(110,111),(111,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨65, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨66, [(115,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨67, [(117,118),(118,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨68, [(120,121),(121,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨69, [(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨70, [(127,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨71, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,258)]⟩,
  ⟨72, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨73, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨74, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨75, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨76, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨77, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨78, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨79, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨80, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨81, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨82, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨83, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨84, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨85, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨86, [(200,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨87, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨88, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨89, [(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨90, [(214,216),(216,224),(224,232)]⟩,
  ⟨91, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨92, [(222,224),(224,226)]⟩,
  ⟨122, [(212,216),(216,224),(224,228)]⟩,
  ⟨123, [(206,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨124, [(204,208),(208,224),(224,240)]⟩,
  ⟨125, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨128, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨129, [(198,200),(200,208),(208,224),(224,256),(256,258),(258,260)]⟩,
  ⟨130, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨131, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨132, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨133, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨135, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨136, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨137, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨138, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨139, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨140, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨142, [(228,230),(230,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨143, [(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨144, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨145, [(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(228,230),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨148, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨149, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨151, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨152, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨153, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨154, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨155, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨156, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨157, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨158, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨159, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨160, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨161, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨162, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨163, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨164, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨165, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨166, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨167, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨168, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨169, [(127,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨170, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨171, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨172, [(123,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨173, [(122,123),(123,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨174, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨175, [(121,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨176, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨177, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨178, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨179, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨180, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨181, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨182, [(122,123),(123,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨183, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨184, [(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨185, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨186, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨187, [(128,129),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨188, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨189, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨190, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨191, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨192, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨197, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨198, [(212,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨199, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨200, [(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨201, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨202, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨203, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨204, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨205, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨206, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨207, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨208, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨209, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨210, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨211, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨212, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨213, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨214, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨215, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨216, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨217, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨218, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨219, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨220, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨221, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨222, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨223, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨224, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨225, [(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨226, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨227, [(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨228, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨229, [(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨230, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨231, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨232, [(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨233, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨234, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨237, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨238, [(87,88),(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨239, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨241, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨242, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234),(234,236)]⟩,
  ⟨243, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨244, [(79,80),(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨245, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨246, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨247, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨248, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(222,224),(224,226)]⟩,
  ⟨249, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨250, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨251, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨252, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨253, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨254, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨255, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 88 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((32:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((0:ℝ)*(Real.pi/512)) ((32:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 16| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 88 16 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 16| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 88 16 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((57344:ℝ)/65536)
      · have hL2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 16| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 88 16 8 16 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((57344:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((65536:ℝ)/65536)
        · have hL3 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 16| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 88 16 8 16 57344 65536 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
        · have hR3 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 16| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 88 16 8 16 65536 73728 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : β ∈ Icc ((32:ℝ)*(Real.pi/512)) ((64:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 88 48 8 16 32768 40960 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 88 48 8 16 40960 49152 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((57344:ℝ)/65536)
      · have hL2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 88 48 8 16 49152 57344 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
      · have hR2 : f ∈ Icc ((57344:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((65536:ℝ)/65536)
        · have hL3 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 48| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 88 48 8 16 57344 65536 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
        · have hR3 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 48| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 88 48 8 16 65536 73728 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
