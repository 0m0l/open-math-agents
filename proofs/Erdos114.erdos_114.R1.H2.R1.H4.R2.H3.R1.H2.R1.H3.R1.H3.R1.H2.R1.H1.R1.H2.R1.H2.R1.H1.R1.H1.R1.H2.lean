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
  ⟨0, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨2, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨3, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨4, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨5, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨6, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨7, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨8, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨9, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨10, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨11, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨12, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨13, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨14, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨15, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨16, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨17, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨18, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨19, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨20, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨21, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨22, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨23, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨24, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨25, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨26, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨27, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨28, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨29, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨30, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨31, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨32, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨33, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨34, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨35, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨36, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨37, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨39, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨40, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196)]⟩,
  ⟨42, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨43, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨44, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨45, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨46, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨47, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨48, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨49, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨50, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨51, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨52, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨53, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨54, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨55, [(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨56, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨57, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨58, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨59, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨60, [(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨61, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨62, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨63, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨64, [(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨65, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨66, [(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨67, [(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨68, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨69, [(152,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨70, [(156,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨71, [(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨72, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨73, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨74, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨75, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨76, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨78, [(196,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨79, [(208,212),(212,216),(216,220),(220,224),(224,228)]⟩,
  ⟨80, [(220,224),(224,228)]⟩,
  ⟨81, [(220,224),(224,228)]⟩,
  ⟨82, [(220,224),(224,228)]⟩,
  ⟨83, [(220,224),(224,228)]⟩,
  ⟨84, [(220,224),(224,228)]⟩,
  ⟨85, [(220,224),(224,228)]⟩,
  ⟨86, [(220,224),(224,228)]⟩,
  ⟨87, [(220,224),(224,228)]⟩,
  ⟨88, [(220,224),(224,228)]⟩,
  ⟨89, [(220,224),(224,228)]⟩,
  ⟨90, [(220,224),(224,228)]⟩,
  ⟨104, [(196,200),(200,204),(204,208),(208,216),(216,224)]⟩,
  ⟨105, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨106, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨108, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(168,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨126, [(172,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨127, [(172,176),(176,192),(192,256),(256,288)]⟩,
  ⟨128, [(176,192),(192,256),(256,288)]⟩,
  ⟨129, [(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨130, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨131, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨133, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨134, [(188,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨135, [(188,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨136, [(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨140, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨143, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨144, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨145, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨146, [(216,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨147, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨150, [(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨151, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨152, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨153, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨154, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨155, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨156, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨158, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨159, [(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨160, [(156,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨161, [(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨162, [(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨163, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨164, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨165, [(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨166, [(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨167, [(140,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨168, [(140,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨169, [(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨170, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨171, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨172, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨173, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨174, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨175, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨176, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨177, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨178, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨179, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨180, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨181, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨182, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨183, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨184, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨185, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨186, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨187, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨188, [(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨189, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨190, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨191, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨192, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨193, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨194, [(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨197, [(220,224),(224,228)]⟩,
  ⟨198, [(220,224),(224,228),(228,232)]⟩,
  ⟨199, [(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨201, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨202, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨204, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨205, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨206, [(208,212),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨207, [(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨208, [(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨209, [(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨210, [(208,224),(224,240)]⟩,
  ⟨211, [(208,224),(224,240)]⟩,
  ⟨212, [(208,224),(224,240)]⟩,
  ⟨213, [(208,224),(224,240)]⟩,
  ⟨214, [(208,224),(224,240)]⟩,
  ⟨215, [(208,224),(224,240)]⟩,
  ⟨216, [(208,224),(224,240)]⟩,
  ⟨217, [(208,224),(224,240)]⟩,
  ⟨218, [(208,224),(224,240)]⟩,
  ⟨219, [(208,224),(224,240)]⟩,
  ⟨220, [(204,208),(208,224),(224,240)]⟩,
  ⟨221, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨222, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨223, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨224, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨225, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨226, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨229, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨230, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨234, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨235, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨236, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨237, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨238, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨239, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨240, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨241, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨242, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨243, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨244, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨245, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨247, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨248, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(220,224),(224,228)]⟩,
  ⟨249, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨250, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨251, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨252, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨253, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨255, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 88 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨2, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨3, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨4, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨5, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨6, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨7, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨8, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨9, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨10, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨11, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨12, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨13, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨14, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨15, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨16, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨17, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨18, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨19, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨20, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨21, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨22, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨23, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨24, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨27, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨28, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨29, [(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨30, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨32, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨33, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨34, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨35, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨36, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨37, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(208,212),(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨39, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(216,224),(224,232),(232,240)]⟩,
  ⟨40, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨42, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨43, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨44, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨45, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨46, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨47, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨48, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨49, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨50, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨51, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨52, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨53, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨54, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨55, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨56, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨57, [(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨58, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨59, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨60, [(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨61, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨62, [(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨63, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨64, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨65, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨66, [(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨67, [(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨68, [(144,152),(152,160),(160,192),(192,224),(224,256)]⟩,
  ⟨69, [(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨70, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨71, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨72, [(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨73, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨74, [(168,172),(172,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨75, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨76, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨77, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨78, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨79, [(200,204),(204,208),(208,212),(212,216),(216,220),(220,224),(224,232)]⟩,
  ⟨80, [(220,224),(224,232)]⟩,
  ⟨81, [(220,224),(224,232)]⟩,
  ⟨82, [(216,224),(224,232)]⟩,
  ⟨83, [(216,224),(224,232)]⟩,
  ⟨84, [(216,224),(224,232)]⟩,
  ⟨85, [(216,224),(224,232)]⟩,
  ⟨86, [(216,224),(224,232)]⟩,
  ⟨87, [(216,224),(224,232)]⟩,
  ⟨88, [(216,224),(224,232)]⟩,
  ⟨89, [(216,224),(224,228)]⟩,
  ⟨90, [(220,224),(224,228)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨106, [(200,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨107, [(192,196),(196,200),(200,208),(208,224),(224,228)]⟩,
  ⟨108, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨110, [(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨111, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨113, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨114, [(172,176),(176,192),(192,256)]⟩,
  ⟨115, [(168,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨128, [(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨130, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨134, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨135, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨143, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨144, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨145, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨146, [(212,216),(216,224),(224,232),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨147, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨151, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨152, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨153, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨154, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨155, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨158, [(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨159, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨160, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨161, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨162, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨163, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨164, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨165, [(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨166, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨167, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨168, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨169, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨171, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨172, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨173, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨174, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨175, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨176, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨177, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨178, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨179, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨180, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨181, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨182, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨183, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨184, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨185, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨186, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨187, [(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨188, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨189, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨190, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨191, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨192, [(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨197, [(220,224),(224,228)]⟩,
  ⟨198, [(216,224),(224,232)]⟩,
  ⟨199, [(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨201, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨202, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨203, [(208,224),(224,232),(232,240),(240,244)]⟩,
  ⟨204, [(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(208,224),(224,240),(240,244)]⟩,
  ⟨206, [(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(208,224),(224,240),(240,244)]⟩,
  ⟨208, [(208,224),(224,240),(240,244)]⟩,
  ⟨209, [(208,224),(224,240)]⟩,
  ⟨210, [(204,208),(208,224),(224,240)]⟩,
  ⟨211, [(204,208),(208,224),(224,240)]⟩,
  ⟨212, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨213, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨214, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨215, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨217, [(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨220, [(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨221, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨222, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨223, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨224, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨225, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨226, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨230, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨235, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨236, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨237, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨238, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨239, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨240, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨241, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨242, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨243, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨244, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨245, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨247, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨248, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(220,224),(224,228)]⟩,
  ⟨249, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨250, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨251, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨252, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨253, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨255, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 88 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨1, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨2, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨3, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨4, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨5, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨6, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨7, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨8, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨9, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨10, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨11, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨12, [(148,150),(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨13, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨14, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨15, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨16, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨17, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨18, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨19, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨20, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨21, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨22, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨23, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨24, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨26, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨28, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨29, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨33, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨34, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨35, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨36, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨37, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨39, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨40, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184)]⟩,
  ⟨42, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨43, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨44, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨45, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨46, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨47, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨48, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨49, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨50, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨51, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨52, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨53, [(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨54, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨55, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨56, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨57, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨58, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨59, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨60, [(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨61, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨62, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨63, [(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨64, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨65, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨66, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨67, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨68, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨69, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨70, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨71, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨72, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨73, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨74, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨75, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨76, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨77, [(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨78, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨79, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨80, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨81, [(216,224),(224,232)]⟩,
  ⟨82, [(216,224),(224,232)]⟩,
  ⟨83, [(216,224),(224,232)]⟩,
  ⟨84, [(216,224),(224,232)]⟩,
  ⟨85, [(216,224),(224,232)]⟩,
  ⟨86, [(216,224),(224,232)]⟩,
  ⟨87, [(216,224),(224,232)]⟩,
  ⟨88, [(216,224),(224,232)]⟩,
  ⟨89, [(216,224),(224,232)]⟩,
  ⟨90, [(216,224),(224,228),(228,232)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨109, [(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨110, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨111, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨112, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(176,184),(184,192),(192,256)]⟩,
  ⟨117, [(176,192),(192,256)]⟩,
  ⟨118, [(176,192),(192,256),(256,260)]⟩,
  ⟨119, [(176,192),(192,256),(256,264)]⟩,
  ⟨120, [(176,192),(192,256),(256,264)]⟩,
  ⟨121, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨123, [(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨143, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨144, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨145, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨147, [(204,208),(208,224),(224,232),(232,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨151, [(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨152, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨153, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨154, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨155, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨157, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨158, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨159, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨160, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨161, [(148,150),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨162, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨163, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨164, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨165, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨166, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨167, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨168, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨169, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨171, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨172, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨173, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨174, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨175, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨176, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨177, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨178, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨179, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨180, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨181, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨182, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨183, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨184, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨185, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨186, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨187, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨188, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨189, [(144,146),(146,148),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨190, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨197, [(220,224),(224,228)]⟩,
  ⟨198, [(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨200, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨201, [(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨202, [(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨204, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨205, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨206, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨207, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨208, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨209, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨210, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨211, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨212, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨213, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨214, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨215, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨217, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨220, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨221, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨222, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨223, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨224, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨225, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨226, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨227, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨235, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨236, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨237, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨238, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨239, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨240, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨241, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨242, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨243, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨244, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨245, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212)]⟩,
  ⟨247, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨248, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(220,224),(224,228)]⟩,
  ⟨249, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨250, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨251, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨252, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨253, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨255, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 88 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨1, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨2, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨3, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨4, [(172,174),(174,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨5, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨6, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨7, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨8, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨9, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨10, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨11, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨12, [(150,152),(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨13, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨14, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨15, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨16, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨17, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨18, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨19, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨20, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨21, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨22, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨23, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨24, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨25, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨26, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨28, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨29, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨30, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨32, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨33, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨35, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨36, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨37, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(208,210),(210,212),(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨39, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨40, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(216,218),(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(222,224),(224,226)]⟩,
  ⟨42, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨43, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨44, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨45, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨46, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨47, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨48, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨49, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨50, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨51, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨52, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨53, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨54, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨55, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨56, [(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨57, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨58, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨59, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨60, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨61, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨62, [(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨63, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨64, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨65, [(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨66, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨67, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨68, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨69, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨70, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨71, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨72, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨73, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨74, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨75, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨76, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨77, [(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨78, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨79, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨80, [(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨81, [(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨82, [(212,214),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨83, [(212,214),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨84, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨85, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨86, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨87, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨88, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨89, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨90, [(216,224),(224,232),(232,234)]⟩,
  ⟨91, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨92, [(222,224),(224,226)]⟩,
  ⟨111, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨112, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨113, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨114, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨115, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨116, [(182,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨117, [(182,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(180,184),(184,192),(192,256)]⟩,
  ⟨120, [(180,184),(184,192),(192,256)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨123, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨124, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(182,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨127, [(184,192),(192,256),(256,272)]⟩,
  ⟨128, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(186,188),(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨132, [(190,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨133, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨134, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨142, [(222,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨143, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨144, [(242,244),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨145, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(228,230),(230,232),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨148, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨149, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨151, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨152, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨153, [(172,174),(174,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨154, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨155, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨156, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨157, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨158, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨159, [(152,154),(154,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨160, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨161, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨162, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨163, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨164, [(140,142),(142,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨165, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨166, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨167, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨168, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨169, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨170, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨171, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨172, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨173, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨174, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨175, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨176, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨177, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨178, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨179, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨180, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨181, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨182, [(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨183, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨184, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨185, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨186, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨187, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,210)]⟩,
  ⟨188, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨189, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨190, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨197, [(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨198, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨200, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨201, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(206,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨203, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨205, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(202,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨209, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨210, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨211, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨212, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨213, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨214, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨215, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨216, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨217, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨218, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨219, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨220, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨221, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨222, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨223, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨224, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨225, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨226, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨227, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨228, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨233, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨235, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨236, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨237, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨238, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨239, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨240, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨241, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨242, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨243, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨244, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨245, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨246, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨247, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨248, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(220,224),(224,228)]⟩,
  ⟨249, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨251, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨252, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨253, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨255, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 88 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨1, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨2, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨3, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨4, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨5, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨6, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨7, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨8, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨9, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨10, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358)]⟩,
  ⟨11, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨12, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨13, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨14, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨15, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨16, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨17, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨18, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨19, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨20, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨21, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326)]⟩,
  ⟨22, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨23, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨24, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨25, [(113,114),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨26, [(110,111),(111,112),(112,113),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨27, [(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨28, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨29, [(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨30, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨31, [(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨32, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨33, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨34, [(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨35, [(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨36, [(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨37, [(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨38, [(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨39, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨40, [(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(222,224),(224,226)]⟩,
  ⟨42, [(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨43, [(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨44, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨45, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨46, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨47, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨48, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨49, [(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨50, [(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨51, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨52, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨53, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨54, [(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨55, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨56, [(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨57, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨58, [(106,107),(107,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨59, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨60, [(109,110),(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨61, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨62, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨63, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨64, [(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨65, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨66, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨67, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨68, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨69, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨70, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨71, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨72, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨73, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨74, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨75, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨76, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨77, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨78, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨79, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨80, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨81, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨82, [(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨83, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨84, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨85, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨86, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨87, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨88, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨89, [(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨90, [(216,224),(224,232),(232,234)]⟩,
  ⟨91, [(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨92, [(222,224),(224,226),(226,228)]⟩,
  ⟨114, [(206,208),(208,210),(210,212),(212,214),(214,216),(216,218),(218,220)]⟩,
  ⟨115, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨116, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨117, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨118, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨119, [(188,190),(190,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨120, [(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨121, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨122, [(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨123, [(188,192),(192,224),(224,256)]⟩,
  ⟨124, [(188,192),(192,256),(256,258)]⟩,
  ⟨125, [(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨126, [(188,192),(192,256),(256,264)]⟩,
  ⟨127, [(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨128, [(190,192),(192,256),(256,264),(264,268)]⟩,
  ⟨129, [(190,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨130, [(190,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨131, [(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨132, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨137, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨138, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨141, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨142, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨143, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨144, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨145, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(228,230),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨148, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨149, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨150, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨151, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨152, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨153, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨154, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨155, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨156, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨157, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨158, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨159, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨160, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨161, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨162, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨163, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨164, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨165, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨166, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨167, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨168, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨169, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨170, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨171, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨172, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨173, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨174, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨175, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨176, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨177, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨178, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨179, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨180, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨181, [(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨182, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨183, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨184, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,218),(218,220)]⟩,
  ⟨185, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨186, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨187, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨188, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨197, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨198, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨199, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨200, [(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨201, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨202, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨203, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨204, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨205, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨206, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨207, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨208, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨209, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨210, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨211, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨212, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨213, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨214, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨215, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨216, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨217, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨218, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨219, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨220, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨221, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨222, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨223, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨224, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨225, [(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨226, [(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨228, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(91,92),(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨233, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨234, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨235, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨236, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨237, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨238, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨239, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨240, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨241, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨242, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨243, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨244, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨245, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨246, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨247, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨248, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210),(210,212),(222,224),(224,228)]⟩,
  ⟨249, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨250, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨251, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨252, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨253, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨254, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨255, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 88 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨1, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨2, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨4, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨5, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨6, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨7, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨8, [(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨9, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨10, [(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨11, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨12, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨13, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨14, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨15, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨16, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨17, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨18, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨19, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨20, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨21, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨22, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨23, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨24, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨25, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨26, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨27, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨28, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨29, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨30, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨31, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨32, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨33, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨34, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨35, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨36, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨37, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨39, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(216,224),(224,232),(232,240)]⟩,
  ⟨40, [(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(220,224),(224,232)]⟩,
  ⟨41, [(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨42, [(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨43, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨44, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨45, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨46, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨47, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨48, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨49, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨50, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨51, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨52, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨53, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨54, [(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨55, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨56, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨57, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨58, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨59, [(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨60, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨61, [(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨62, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨63, [(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨64, [(148,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨65, [(148,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨66, [(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨67, [(156,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨68, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨69, [(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨70, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨71, [(180,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨72, [(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨79, [(220,224),(224,228)]⟩,
  ⟨80, [(220,224),(224,228)]⟩,
  ⟨81, [(220,224),(224,228)]⟩,
  ⟨82, [(220,224),(224,228)]⟩,
  ⟨83, [(220,224),(224,228)]⟩,
  ⟨84, [(216,224),(224,228),(228,232)]⟩,
  ⟨85, [(216,224),(224,232),(232,236)]⟩,
  ⟨86, [(216,224),(224,232),(232,236)]⟩,
  ⟨87, [(216,224),(224,232),(232,236)]⟩,
  ⟨88, [(220,224),(224,232),(232,236)]⟩,
  ⟨89, [(220,224),(224,232),(232,236)]⟩,
  ⟨90, [(220,224),(224,228),(228,232)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨99, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨100, [(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨101, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨102, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨103, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨104, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240)]⟩,
  ⟨105, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨106, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨107, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨108, [(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨110, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨115, [(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨116, [(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨117, [(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨118, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨119, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨120, [(160,192),(192,256),(256,288)]⟩,
  ⟨121, [(160,192),(192,256),(256,288)]⟩,
  ⟨122, [(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨123, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨124, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨125, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨126, [(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨127, [(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨128, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨129, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨130, [(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨131, [(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨132, [(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨133, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨134, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨135, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨136, [(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨138, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨140, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨143, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨144, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨145, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨146, [(216,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨147, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨150, [(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨151, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨152, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨153, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨154, [(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨155, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨156, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨157, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨158, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨159, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨160, [(160,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨161, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨162, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨163, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨164, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨165, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨166, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨167, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨168, [(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨169, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨170, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨171, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨172, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨173, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨174, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨175, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨176, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨177, [(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨178, [(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨179, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨180, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨181, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨182, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨183, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨184, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨185, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨186, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨187, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨188, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨189, [(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨197, [(220,224),(224,228)]⟩,
  ⟨198, [(220,224),(224,228)]⟩,
  ⟨199, [(216,224),(224,232)]⟩,
  ⟨200, [(216,224),(224,232)]⟩,
  ⟨201, [(212,216),(216,224),(224,232)]⟩,
  ⟨202, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨206, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨207, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨208, [(212,216),(216,224),(224,240)]⟩,
  ⟨209, [(212,216),(216,224),(224,240)]⟩,
  ⟨210, [(208,224),(224,240)]⟩,
  ⟨211, [(208,224),(224,240)]⟩,
  ⟨212, [(208,224),(224,240)]⟩,
  ⟨213, [(204,208),(208,224),(224,240)]⟩,
  ⟨214, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨215, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨216, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨217, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨220, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨221, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨222, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨223, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨224, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨225, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨226, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨229, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨230, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨231, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨232, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨233, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨234, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨235, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨236, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨237, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨238, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨239, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨240, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨241, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨242, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨243, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨244, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨247, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨248, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(220,224),(224,228)]⟩,
  ⟨249, [(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨250, [(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨251, [(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨252, [(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨254, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨255, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 88 112 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨1, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨2, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨5, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨6, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨7, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨8, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨9, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨10, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨11, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨12, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨13, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨14, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨15, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨16, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨17, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨18, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨19, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨20, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨21, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨22, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨23, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨24, [(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨25, [(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨27, [(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨28, [(112,114),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨29, [(112,114),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨30, [(110,112),(112,114),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(110,112),(112,114),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨32, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨33, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨34, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨35, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨36, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨37, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨39, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨40, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(220,224),(224,232)]⟩,
  ⟨41, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨42, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨43, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨44, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨45, [(110,112),(112,114),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨46, [(110,112),(112,114),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨47, [(112,114),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨48, [(112,114),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨49, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨50, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨51, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨52, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨53, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨54, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨55, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨56, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨57, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨58, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨59, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨60, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨61, [(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨62, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨63, [(140,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨64, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨65, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨66, [(148,152),(152,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨67, [(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨68, [(156,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨69, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨70, [(164,168),(168,176),(176,192),(192,208),(208,224)]⟩,
  ⟨71, [(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨72, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨78, [(220,224),(224,228)]⟩,
  ⟨79, [(220,224),(224,228)]⟩,
  ⟨80, [(216,224),(224,228)]⟩,
  ⟨81, [(216,224),(224,232)]⟩,
  ⟨82, [(216,224),(224,232)]⟩,
  ⟨83, [(216,224),(224,232)]⟩,
  ⟨84, [(216,224),(224,232),(232,236)]⟩,
  ⟨85, [(216,224),(224,232),(232,236)]⟩,
  ⟨86, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨87, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨88, [(216,224),(224,232),(232,236)]⟩,
  ⟨89, [(216,224),(224,232),(232,236)]⟩,
  ⟨90, [(220,224),(224,228),(228,232)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨101, [(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨102, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨103, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨104, [(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨106, [(172,176),(176,184),(184,192),(192,224),(224,240)]⟩,
  ⟨107, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨117, [(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨118, [(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨122, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨124, [(168,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨125, [(168,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨126, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨127, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨128, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨129, [(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨130, [(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨131, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨133, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨134, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨135, [(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨136, [(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨137, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨140, [(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨143, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨144, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨145, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨146, [(212,216),(216,224),(224,232),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨147, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨148, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨151, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨152, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨153, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨154, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨155, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨156, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨157, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨158, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨159, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨160, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨161, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨162, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨163, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨164, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨165, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨166, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨167, [(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨168, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨169, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨170, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨171, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨172, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨173, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨174, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨175, [(136,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨176, [(136,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨177, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨178, [(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨179, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨180, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨181, [(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨182, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨183, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨184, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨185, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨186, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨187, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨197, [(220,224),(224,228)]⟩,
  ⟨198, [(216,224),(224,232)]⟩,
  ⟨199, [(216,224),(224,232)]⟩,
  ⟨200, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(208,224),(224,240)]⟩,
  ⟨205, [(208,224),(224,240)]⟩,
  ⟨206, [(208,224),(224,240)]⟩,
  ⟨207, [(208,224),(224,240)]⟩,
  ⟨208, [(208,224),(224,240)]⟩,
  ⟨209, [(208,224),(224,240)]⟩,
  ⟨210, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨211, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨212, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨213, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨214, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨215, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨217, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨220, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨221, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨222, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨225, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨226, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨227, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(110,112),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨231, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨232, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨233, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨234, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨235, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨236, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨237, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨238, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨239, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨240, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨241, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨242, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨243, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨244, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨245, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨247, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨248, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(220,224),(224,228)]⟩,
  ⟨249, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨250, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨251, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨252, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨254, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨255, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 88 112 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨1, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨2, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨3, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨4, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨5, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨6, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨7, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨8, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨9, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨10, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨11, [(148,150),(150,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨12, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨13, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨14, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨15, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨16, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨17, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨18, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨19, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨20, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨21, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨22, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨23, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨24, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨25, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨26, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨27, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨28, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨29, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨30, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨32, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨33, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨34, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨35, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨36, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨37, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(206,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨38, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨39, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(214,216),(216,224),(224,232),(232,240)]⟩,
  ⟨40, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(220,224),(224,232)]⟩,
  ⟨41, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨42, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨43, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨44, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨45, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨46, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨47, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨48, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨49, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨50, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨51, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨52, [(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨53, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨54, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨55, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨56, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨57, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨58, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨59, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨60, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨61, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨62, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨63, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨64, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨65, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨66, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨67, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨68, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨69, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨70, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,208),(208,224)]⟩,
  ⟨71, [(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220)]⟩,
  ⟨72, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216)]⟩,
  ⟨73, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨74, [(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨77, [(220,224),(224,228)]⟩,
  ⟨78, [(220,224),(224,228)]⟩,
  ⟨79, [(216,224),(224,232)]⟩,
  ⟨80, [(216,224),(224,232)]⟩,
  ⟨81, [(214,216),(216,224),(224,232)]⟩,
  ⟨82, [(214,216),(216,224),(224,232)]⟩,
  ⟨83, [(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨84, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨85, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨86, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨87, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨88, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨89, [(216,224),(224,232),(232,236)]⟩,
  ⟨90, [(216,224),(224,232)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨103, [(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,214)]⟩,
  ⟨104, [(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨105, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨106, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨107, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240)]⟩,
  ⟨109, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(164,166),(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨126, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨127, [(174,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨128, [(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨129, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨130, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨131, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨133, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨134, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨135, [(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨136, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨137, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨143, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨144, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨145, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨148, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨150, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨151, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨154, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨155, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨156, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨157, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨158, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨159, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨160, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨161, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨162, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨163, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨164, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨165, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨166, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨167, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨168, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨169, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨170, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨171, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨172, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨173, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨174, [(134,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨175, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨176, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨177, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨178, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨179, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨180, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨181, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨182, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨183, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨184, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨185, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨186, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨187, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨197, [(220,224),(224,228)]⟩,
  ⟨198, [(216,224),(224,232)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨202, [(208,224),(224,240)]⟩,
  ⟨203, [(206,208),(208,224),(224,240)]⟩,
  ⟨204, [(206,208),(208,224),(224,240)]⟩,
  ⟨205, [(206,208),(208,224),(224,240)]⟩,
  ⟨206, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨208, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨209, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨210, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨211, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨212, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨213, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨214, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨215, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨216, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨217, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨220, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨221, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨222, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨223, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨225, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨227, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨228, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨229, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨230, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨231, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨232, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨233, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨234, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨235, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨236, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨237, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨238, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨239, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨240, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨241, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨242, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨243, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨244, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨245, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨247, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214)]⟩,
  ⟨248, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(220,224),(224,228)]⟩,
  ⟨249, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨250, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨251, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨252, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨254, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨255, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 88 112 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨1, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨2, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨3, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨4, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨5, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨6, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨8, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨9, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨10, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨11, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,350)]⟩,
  ⟨12, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350)]⟩,
  ⟨13, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨14, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨15, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨16, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨17, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨18, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334)]⟩,
  ⟨19, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨20, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨21, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨22, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨23, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨24, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨25, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨26, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨27, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨28, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨29, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨30, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨31, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨32, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨33, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨34, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨35, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨36, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨37, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨38, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨39, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(214,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨40, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(216,218),(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨41, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(222,224),(224,226)]⟩,
  ⟨42, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨43, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨44, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨45, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨46, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨47, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨48, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨49, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨50, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨51, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨52, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨53, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨54, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨55, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨56, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨57, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨58, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨59, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨60, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨61, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨62, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨63, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨64, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨65, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨66, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨67, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,232)]⟩,
  ⟨68, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,228),(228,230)]⟩,
  ⟨69, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨70, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨71, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨72, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218),(218,220)]⟩,
  ⟨73, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨74, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨76, [(220,224),(224,228)]⟩,
  ⟨77, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨78, [(216,224),(224,232)]⟩,
  ⟨79, [(214,216),(216,224),(224,232)]⟩,
  ⟨80, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨81, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨83, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨84, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248)]⟩,
  ⟨85, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248)]⟩,
  ⟨86, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248)]⟩,
  ⟨87, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨88, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨89, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨90, [(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨91, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨92, [(222,224),(224,226),(226,228)]⟩,
  ⟨106, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨107, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨108, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨109, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨113, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨114, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨115, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨116, [(170,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨118, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨122, [(174,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(174,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨124, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨127, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨129, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨133, [(190,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨134, [(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨135, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨139, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨141, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨142, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨143, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨144, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨145, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨146, [(212,216),(216,224),(224,228),(228,230),(230,232),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨147, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨148, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨150, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨151, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨152, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨153, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨154, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨155, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨156, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨157, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨158, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨159, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨160, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨161, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨162, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨163, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨164, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨165, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨166, [(140,142),(142,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨167, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨168, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨169, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨170, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨171, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨172, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨173, [(134,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨174, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨175, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨176, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨177, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨178, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨179, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨180, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨181, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨182, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨183, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨184, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,210)]⟩,
  ⟨185, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨186, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨197, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨198, [(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨200, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨201, [(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨202, [(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨205, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨206, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨207, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨208, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨209, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨210, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨211, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨212, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨213, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨214, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨215, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨216, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨217, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨218, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨219, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨220, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨221, [(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨222, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨223, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨224, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨225, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨226, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨227, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨228, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨229, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨230, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨231, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨232, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨233, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨234, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨235, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨236, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨237, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨238, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨239, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨240, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨241, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨242, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨243, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨244, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨245, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,216)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨248, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(220,224),(224,228),(228,230)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨250, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨251, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨252, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨254, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨255, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 88 112 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨1, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374)]⟩,
  ⟨2, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨3, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨4, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨5, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨6, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨7, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨8, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨9, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨10, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨11, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨12, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨13, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨14, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨15, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨16, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨17, [(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨18, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨19, [(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨20, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨21, [(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨22, [(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨23, [(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨24, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨25, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨26, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨27, [(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨28, [(109,110),(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨29, [(107,108),(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨30, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨31, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨32, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨33, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(168,169),(187,188),(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨34, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(166,167),(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨35, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(197,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨36, [(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,159),(159,160),(160,161),(161,162),(162,163),(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨37, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(205,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨38, [(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(208,209),(209,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨39, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨40, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,169),(169,170),(170,171),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨41, [(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(222,224),(224,226)]⟩,
  ⟨42, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,181),(181,182)]⟩,
  ⟨43, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,187),(187,188),(188,189)]⟩,
  ⟨44, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,193),(193,194),(194,195)]⟩,
  ⟨45, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,201),(201,202)]⟩,
  ⟨46, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,207),(207,208)]⟩,
  ⟨47, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212),(212,213),(213,214)]⟩,
  ⟨48, [(103,104),(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,217),(217,218)]⟩,
  ⟨49, [(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,221)]⟩,
  ⟨50, [(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨51, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨52, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨53, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨54, [(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨55, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨56, [(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨57, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨58, [(114,115),(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨59, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨60, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨61, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨62, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨63, [(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨64, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨65, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨66, [(130,131),(131,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨67, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨68, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,228),(228,230)]⟩,
  ⟨69, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨70, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨71, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨72, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨73, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,217)]⟩,
  ⟨74, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨75, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,203),(203,204),(204,205),(222,224),(224,226)]⟩,
  ⟨76, [(217,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨77, [(216,224),(224,232)]⟩,
  ⟨78, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨79, [(213,214),(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨80, [(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨81, [(211,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨82, [(211,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨83, [(211,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨84, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨85, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨86, [(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨87, [(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨88, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨89, [(213,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨90, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨91, [(217,218),(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨92, [(222,224),(224,226),(226,228)]⟩,
  ⟨108, [(201,202),(202,203),(203,204),(204,205),(205,206),(206,207),(207,208),(208,209),(209,210),(210,211),(211,212),(212,213)]⟩,
  ⟨109, [(192,193),(193,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,224)]⟩,
  ⟨110, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨111, [(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨112, [(181,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨113, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨114, [(178,179),(179,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨115, [(177,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨118, [(176,180),(180,184),(184,192),(192,256)]⟩,
  ⟨119, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,258)]⟩,
  ⟨120, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨122, [(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨123, [(179,180),(180,184),(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨128, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(185,186),(186,188),(188,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨130, [(187,188),(188,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨132, [(190,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨133, [(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨134, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨135, [(197,198),(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨136, [(199,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨138, [(205,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨141, [(217,218),(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨142, [(224,226),(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨143, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨144, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨145, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨146, [(210,211),(211,212),(212,216),(216,224),(224,228),(228,230),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨147, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,290)]⟩,
  ⟨148, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨149, [(189,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨150, [(184,185),(185,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨151, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨152, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨153, [(172,174),(174,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨154, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨155, [(164,165),(165,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨156, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨157, [(158,159),(159,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨158, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨159, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨160, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨161, [(148,149),(149,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨162, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨163, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨164, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨165, [(140,141),(141,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨166, [(139,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨167, [(137,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨168, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨169, [(134,135),(135,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨170, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨171, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨172, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨173, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨174, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨175, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨176, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨177, [(134,135),(135,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨178, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨179, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨180, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨181, [(141,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨182, [(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,215)]⟩,
  ⟨183, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,207),(207,208)]⟩,
  ⟨184, [(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,199),(199,200)]⟩,
  ⟨185, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189)]⟩,
  ⟨197, [(217,218),(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨198, [(212,213),(213,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨199, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨200, [(207,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨202, [(203,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨203, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨204, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨205, [(199,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨206, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨207, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨209, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨210, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨211, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨212, [(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨213, [(180,181),(181,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨214, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨215, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨216, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨217, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨218, [(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨219, [(129,130),(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨220, [(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨221, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨222, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨223, [(109,110),(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨224, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨225, [(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨228, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨229, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨231, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨232, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨233, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨234, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨235, [(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨236, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨237, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨238, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨239, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨240, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨241, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨242, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨243, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨244, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨245, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨246, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,214),(214,215),(215,216)]⟩,
  ⟨247, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,215)]⟩,
  ⟨248, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,215),(215,216),(220,224),(224,228),(228,230)]⟩,
  ⟨249, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨250, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨251, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨252, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨253, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨254, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,258),(258,260)]⟩,
  ⟨255, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 88 112 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((96:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((64:ℝ)*(Real.pi/512)) ((96:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 80| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 88 80 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 80| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 88 80 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((57344:ℝ)/65536)
      · have hL2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 80| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 88 80 8 16 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((57344:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((65536:ℝ)/65536)
        · have hL3 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 80| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 88 80 8 16 57344 65536 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
        · have hR3 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 80| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 88 80 8 16 65536 73728 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : β ∈ Icc ((96:ℝ)*(Real.pi/512)) ((128:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 112| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 88 112 8 16 32768 40960 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 112| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 88 112 8 16 40960 49152 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((57344:ℝ)/65536)
      · have hL2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 88| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 112| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 88 112 8 16 49152 57344 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
      · have hR2 : f ∈ Icc ((57344:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : f ≤ ((65536:ℝ)/65536)
        · have hL3 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 112| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 88 112 8 16 57344 65536 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
        · have hR3 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 88| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 112| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 88 112 8 16 65536 73728 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
