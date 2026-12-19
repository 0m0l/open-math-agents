import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
  ⟨0, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨1, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨2, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨3, [(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨4, [(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨5, [(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨6, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨7, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨8, [(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨9, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨10, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨11, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨12, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨13, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨14, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨15, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨16, [(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨17, [(177,178),(178,179),(179,180),(180,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨18, [(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨19, [(185,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨20, [(188,189),(189,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨21, [(190,191),(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨22, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨23, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨24, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨26, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨27, [(203,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(205,206),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(208,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨31, [(213,214),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(216,224),(224,232),(232,233),(233,234)]⟩,
  ⟨33, [(222,224),(224,226)]⟩,
  ⟨38, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨39, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨40, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨41, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨42, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326)]⟩,
  ⟨43, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨44, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨45, [(229,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨46, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨47, [(221,222),(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨48, [(217,218),(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨49, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨50, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨51, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨52, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨53, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨54, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨55, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨56, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨57, [(189,190),(190,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨58, [(186,187),(187,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨59, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨60, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨61, [(179,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨62, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨63, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨64, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨65, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨66, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨67, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨68, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨69, [(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨70, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨71, [(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨72, [(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨73, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨74, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨75, [(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨76, [(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨77, [(189,190),(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨78, [(194,195),(195,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨79, [(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨80, [(203,204),(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨81, [(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨82, [(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨83, [(214,215),(215,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨84, [(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(220,224),(224,228),(228,230),(230,231),(231,232),(232,233)]⟩,
  ⟨85, [(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179)]⟩,
  ⟨86, [(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187)]⟩,
  ⟨87, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194)]⟩,
  ⟨88, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,199),(199,200),(200,201),(201,202),(202,203)]⟩,
  ⟨89, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,211),(211,212)]⟩,
  ⟨90, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨91, [(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,229)]⟩,
  ⟨93, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨94, [(139,140),(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨97, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨98, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨100, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨102, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,258)]⟩,
  ⟨104, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨105, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨106, [(146,147),(147,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨107, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨108, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨109, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(152,153),(153,154),(154,156),(156,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨111, [(154,156),(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨112, [(156,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨113, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨114, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨115, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨116, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨117, [(166,167),(167,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨118, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(171,172),(172,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨120, [(173,174),(174,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨121, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨122, [(179,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨123, [(181,182),(182,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨124, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨125, [(187,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨126, [(190,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨127, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨129, [(199,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨130, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨131, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨132, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨133, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨134, [(219,220),(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨135, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨136, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨137, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨138, [(214,216),(216,220),(220,224),(224,228),(228,229),(232,233),(233,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨139, [(207,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨140, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨141, [(198,199),(199,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨142, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨143, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨144, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨145, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨146, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨147, [(185,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨148, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨149, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨150, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨151, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨152, [(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨153, [(186,187),(187,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨154, [(189,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219)]⟩,
  ⟨155, [(198,199),(199,200),(200,201),(201,202),(202,203),(203,204),(204,205),(205,206),(206,207)]⟩,
  ⟨189, [(210,211),(211,212),(212,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨190, [(201,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨192, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨193, [(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨195, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨196, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨197, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨198, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨199, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨200, [(147,148),(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨201, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨202, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨203, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨204, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨205, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨206, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨207, [(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨208, [(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨209, [(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨210, [(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨211, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨212, [(98,99),(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨213, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨214, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨215, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨216, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨217, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨218, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨219, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨221, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨222, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨224, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨225, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨226, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨227, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨228, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨230, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨231, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨232, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨233, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨234, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨235, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨237, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨238, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨239, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210),(210,211)]⟩,
  ⟨240, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,211),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨241, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨244, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨246, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨247, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,266)]⟩,
  ⟨248, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨249, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨251, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨252, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨253, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨254, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨255, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨65536,69632⟩ (sq ⟨65536,69632⟩) (cube ⟨65536,69632⟩) 168 200 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨1, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨2, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨3, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨4, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨5, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨6, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨7, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨8, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨9, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨10, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨11, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨12, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨13, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨14, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨15, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨16, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨17, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨18, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨19, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨20, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨21, [(188,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨22, [(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨27, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨29, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨30, [(208,224),(224,240),(240,244)]⟩,
  ⟨31, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨32, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨33, [(216,224),(224,232)]⟩,
  ⟨39, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨40, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨41, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨42, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨43, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨44, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨45, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨46, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨47, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨48, [(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨49, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨50, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨51, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨52, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨53, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨54, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨55, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨56, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨57, [(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨58, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨59, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨60, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨61, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨65, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨66, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨71, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨72, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨73, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨76, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨79, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨82, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨83, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨84, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨86, [(160,164),(164,168),(168,172)]⟩,
  ⟨87, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨88, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨89, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨90, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨91, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨104, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨107, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨108, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨109, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(152,156),(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨112, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨113, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨114, [(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨115, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨122, [(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨124, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨127, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨128, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨131, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨134, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨135, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨136, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨137, [(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨138, [(216,220),(220,224),(224,228),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨139, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨140, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨141, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨143, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨144, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨145, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨146, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨147, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨148, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨149, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨150, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨151, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨152, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨154, [(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨155, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨156, [(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨189, [(216,224),(224,232)]⟩,
  ⟨190, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨193, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨195, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨196, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨198, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨199, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨200, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨201, [(144,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨202, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨203, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨204, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨206, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨207, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨210, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨213, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨214, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨217, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨218, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(72,74),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(72,74),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨224, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨226, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨227, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨230, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨231, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨232, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨238, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(220,224),(224,228)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨247, [(70,72),(72,74),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(72,74),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨249, [(72,74),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨250, [(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨251, [(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨253, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨254, [(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 164 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨1, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨3, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨4, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨5, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨6, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨8, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨9, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨10, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨11, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨12, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨13, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨14, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨15, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨16, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨19, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨21, [(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨22, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨29, [(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(208,212),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨31, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(216,224),(224,232)]⟩,
  ⟨37, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨38, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨39, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨40, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨41, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨42, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨43, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨44, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨45, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨46, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨47, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨48, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨49, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨50, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨51, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨52, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨53, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨55, [(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨56, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨57, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨58, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨59, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨60, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨61, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨66, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨75, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨79, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨81, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨84, [(220,224),(224,228)]⟩,
  ⟨85, [(160,164),(164,168),(168,172)]⟩,
  ⟨86, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨87, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨88, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨89, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨90, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨91, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨92, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨93, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨102, [(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨103, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨104, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨107, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨108, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨109, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨112, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨113, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨114, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨126, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨127, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨130, [(204,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨134, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨135, [(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨136, [(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨137, [(220,224),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨138, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨139, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨140, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨143, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨144, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨145, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨146, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨147, [(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨148, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨149, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨150, [(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨151, [(184,188),(188,192),(192,208),(208,224),(224,232)]⟩,
  ⟨152, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨153, [(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨154, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨188, [(216,220),(220,224),(224,228)]⟩,
  ⟨189, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨191, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨200, [(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨204, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨205, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨206, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨208, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨209, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨210, [(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨211, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨212, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨214, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨217, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨226, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(224,228)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨246, [(70,72),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨247, [(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨248, [(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨249, [(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨250, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨251, [(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨254, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 172 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨1, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨2, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨3, [(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨4, [(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨5, [(150,152),(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨6, [(150,152),(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨7, [(150,152),(152,154),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨8, [(150,152),(152,154),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨9, [(150,152),(152,154),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨10, [(150,152),(152,154),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨11, [(150,152),(152,154),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨12, [(152,154),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨13, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨14, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨15, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨16, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨17, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨18, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨19, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨20, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨21, [(188,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨22, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨23, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨24, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨26, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨27, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨29, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨30, [(208,224),(224,240),(240,244)]⟩,
  ⟨31, [(208,212),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨32, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨33, [(216,224),(224,232)]⟩,
  ⟨38, [(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨39, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨40, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨41, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨42, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨43, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨44, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨45, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨46, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨47, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨48, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨49, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨50, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨51, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨52, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨53, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨55, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨57, [(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨58, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨59, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨76, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨79, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨81, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨82, [(208,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨83, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨84, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨86, [(152,154)]⟩,
  ⟨87, [(150,152),(152,154)]⟩,
  ⟨88, [(148,150),(150,152),(152,154),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨89, [(148,150),(150,152),(152,154),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨90, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨91, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨92, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨93, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(150,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨108, [(150,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨109, [(152,156),(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨110, [(152,154),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨125, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨126, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨127, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨131, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨134, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨135, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨136, [(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨137, [(248,252)]⟩,
  ⟨138, [(216,220),(220,224),(224,228),(244,248),(248,252),(252,256)]⟩,
  ⟨139, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨140, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨141, [(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨143, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨144, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨145, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨146, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨147, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨148, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨149, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨150, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨151, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨152, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨154, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨155, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨156, [(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨189, [(212,216),(216,224),(224,232)]⟩,
  ⟨190, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨196, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨198, [(152,154),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨199, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨200, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨201, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨202, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨203, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨204, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨205, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨206, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨207, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨208, [(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨210, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨211, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨212, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨214, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨216, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(220,224),(224,228)]⟩,
  ⟨241, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨243, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨247, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨249, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨250, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨251, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨253, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨254, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 164 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨1, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨3, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨4, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨5, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨6, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨8, [(150,152),(152,154),(154,156),(156,158),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨9, [(150,152),(152,154),(154,156),(156,158),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨10, [(152,154),(154,156),(156,158),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨11, [(154,156),(156,158),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨12, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨13, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨14, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨15, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨16, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨18, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨21, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨22, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨29, [(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(208,224),(224,232),(232,240)]⟩,
  ⟨31, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(216,224),(224,232)]⟩,
  ⟨37, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨38, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨39, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨40, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨41, [(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨42, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨43, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨44, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨45, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨46, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨47, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨48, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨49, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨50, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨51, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨52, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨53, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨55, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨57, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨58, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨59, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨71, [(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨72, [(180,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨73, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨75, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨77, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨79, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨81, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨84, [(156,158),(220,224),(224,228)]⟩,
  ⟨85, [(150,152),(152,154),(154,156),(156,158)]⟩,
  ⟨86, [(148,150),(150,152),(152,154),(154,156),(156,158),(168,172)]⟩,
  ⟨87, [(148,150),(150,152),(152,154),(154,156),(156,158),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨88, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨89, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨90, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨107, [(150,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨108, [(150,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨109, [(152,156),(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨110, [(154,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(156,158),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(176,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨124, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨126, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨134, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨135, [(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨136, [(248,252)]⟩,
  ⟨137, [(220,224),(240,244),(244,248),(248,252)]⟩,
  ⟨138, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨139, [(204,208),(208,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨140, [(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨143, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨144, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨145, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨146, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨147, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨148, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨149, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨150, [(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨151, [(184,188),(188,192),(192,208),(208,224),(224,232)]⟩,
  ⟨152, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨153, [(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨154, [(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨188, [(216,220),(220,224),(224,228)]⟩,
  ⟨189, [(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨191, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨199, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨200, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨201, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨204, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨206, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨207, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨210, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨214, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨216, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨225, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(224,228)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨245, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨246, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨247, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨248, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨250, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨251, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨254, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 172 200 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨1, [(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨2, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨3, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨4, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨5, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨6, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328),(328,330)]⟩,
  ⟨7, [(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨8, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨9, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨10, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨11, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨12, [(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨13, [(171,172),(172,173),(173,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨14, [(175,176),(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨15, [(178,179),(179,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨16, [(180,181),(181,182),(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨17, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨18, [(185,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨19, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨20, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨21, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263)]⟩,
  ⟨22, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨23, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨24, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨25, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨26, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨28, [(206,208),(208,224),(224,240),(240,242),(242,244),(244,245)]⟩,
  ⟨29, [(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨30, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨31, [(212,214),(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨32, [(215,216),(216,224),(224,232)]⟩,
  ⟨33, [(222,224),(224,226)]⟩,
  ⟨36, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨37, [(266,267),(267,268),(268,269),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨38, [(259,260),(260,261),(261,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨39, [(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨40, [(246,247),(247,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨41, [(241,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨42, [(235,236),(236,238),(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334)]⟩,
  ⟨43, [(230,231),(231,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨44, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨45, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨46, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨47, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨48, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨49, [(207,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨50, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨51, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨52, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨53, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨54, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨55, [(189,190),(190,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨56, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨57, [(183,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨58, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨59, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨60, [(175,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨61, [(173,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨62, [(171,172),(172,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨64, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨65, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨66, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨67, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨68, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨70, [(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨71, [(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨72, [(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨73, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨74, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨75, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨76, [(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨77, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨78, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(190,191),(191,192),(192,193),(193,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨79, [(197,198),(198,199),(199,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨80, [(202,203),(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨81, [(206,207),(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨82, [(210,211),(211,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨83, [(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(214,215),(215,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,245)]⟩,
  ⟨84, [(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(220,224),(224,228),(228,230),(230,231),(231,232),(232,233)]⟩,
  ⟨85, [(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,177),(177,178),(178,179),(179,180),(180,181)]⟩,
  ⟨86, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188)]⟩,
  ⟨87, [(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,191),(191,192),(192,193),(193,194),(194,195)]⟩,
  ⟨88, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,201),(201,202),(202,203),(203,204)]⟩,
  ⟨89, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,213)]⟩,
  ⟨90, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,219),(219,220)]⟩,
  ⟨91, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨92, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨93, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨94, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨95, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨97, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨98, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨100, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨101, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨102, [(142,143),(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,257)]⟩,
  ⟨103, [(143,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,258),(258,259)]⟩,
  ⟨104, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨105, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨106, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨107, [(149,150),(150,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨108, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨109, [(152,153),(153,154),(154,156),(156,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨110, [(154,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨112, [(158,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨113, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨114, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨115, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨116, [(166,167),(167,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨117, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨118, [(171,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨119, [(173,174),(174,176),(176,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨120, [(176,184),(184,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨122, [(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨124, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨125, [(189,190),(190,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨126, [(192,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨127, [(195,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨128, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨129, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨132, [(211,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,265),(265,266),(266,267),(267,268)]⟩,
  ⟨133, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,265),(265,266),(266,267)]⟩,
  ⟨134, [(222,224),(224,228),(228,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,263),(263,264),(264,265),(265,266)]⟩,
  ⟨135, [(236,237),(237,238),(238,239),(239,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,261),(261,262),(262,263),(263,264),(264,265)]⟩,
  ⟨136, [(239,240),(240,241),(241,242),(242,243),(243,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260),(260,261),(261,262),(262,263)]⟩,
  ⟨137, [(236,237),(237,238),(238,239),(239,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260),(260,261),(261,262)]⟩,
  ⟨138, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,226),(226,227),(234,235),(235,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261),(261,262)]⟩,
  ⟨139, [(208,209),(209,210),(210,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,259),(259,260),(260,261)]⟩,
  ⟨140, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260)]⟩,
  ⟨141, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,256),(256,257),(257,258),(258,259)]⟩,
  ⟨142, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252),(252,254),(254,255),(255,256),(256,257)]⟩,
  ⟨143, [(194,195),(195,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨144, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,249),(249,250),(250,251)]⟩,
  ⟨145, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨146, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243),(243,244)]⟩,
  ⟨147, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,241)]⟩,
  ⟨148, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨149, [(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,233)]⟩,
  ⟨150, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨151, [(193,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,222)]⟩,
  ⟨152, [(198,199),(199,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,213)]⟩,
  ⟨181, [(267,268),(268,269)]⟩,
  ⟨182, [(265,266),(266,267),(267,268),(268,269)]⟩,
  ⟨183, [(266,267),(267,268),(268,269)]⟩,
  ⟨184, [(268,269)]⟩,
  ⟨189, [(209,210),(210,211),(211,212),(212,214),(214,216),(216,224),(224,228),(228,230),(230,232)]⟩,
  ⟨190, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨192, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨193, [(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨194, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨195, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨196, [(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨197, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨198, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨199, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,263),(263,264),(264,265)]⟩,
  ⟨200, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨201, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨202, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨203, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨204, [(128,129),(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨205, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨206, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨207, [(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨208, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨209, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨210, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨211, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨212, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨213, [(94,95),(95,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨214, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨215, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨216, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨217, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨218, [(82,83),(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨219, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨220, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨221, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨222, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨223, [(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨224, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨225, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨226, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨227, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨228, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,265)]⟩,
  ⟨229, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨230, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨231, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨232, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨233, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨234, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨235, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨236, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232),(232,233)]⟩,
  ⟨237, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224),(224,225)]⟩,
  ⟨238, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨239, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210)]⟩,
  ⟨240, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209),(209,210),(210,211),(220,224),(224,228),(228,230),(230,231),(231,232)]⟩,
  ⟨241, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨242, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨243, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251),(251,252)]⟩,
  ⟨244, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨245, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨246, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨247, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨248, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨249, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨250, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨251, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨252, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨253, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨254, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨255, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨65536,69632⟩ (sq ⟨65536,69632⟩) (cube ⟨65536,69632⟩) 168 216 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨1, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨3, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨4, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨5, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨6, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨8, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨9, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨10, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨11, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨12, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨13, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨14, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨15, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨16, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨19, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨21, [(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨22, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨29, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(208,224),(224,240),(240,244)]⟩,
  ⟨31, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨32, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨33, [(216,224),(224,232)]⟩,
  ⟨36, [(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨37, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨38, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨39, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨40, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨41, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨42, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨43, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨44, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨45, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨46, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨47, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨48, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨49, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨50, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨51, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨52, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨53, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨55, [(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨57, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨58, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨59, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨66, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨72, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨74, [(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨76, [(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨79, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨81, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨82, [(208,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨83, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨84, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨85, [(146,148)]⟩,
  ⟨86, [(144,146),(146,148),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨87, [(144,146),(146,148),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨88, [(142,144),(144,146),(146,148),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨89, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨90, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(140,142),(142,144),(144,146),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨96, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨104, [(144,146),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨108, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨109, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(152,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨113, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨114, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨124, [(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨126, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨131, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨134, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨135, [(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨138, [(216,220),(220,224),(224,228)]⟩,
  ⟨139, [(208,212),(212,216),(216,224),(224,232),(232,236),(244,248)]⟩,
  ⟨140, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨141, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨143, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252)]⟩,
  ⟨144, [(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨145, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨146, [(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨147, [(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨148, [(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨149, [(184,188),(188,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨150, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨151, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨152, [(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨153, [(192,196),(196,200),(200,208),(208,216),(216,220)]⟩,
  ⟨189, [(216,224),(224,232)]⟩,
  ⟨190, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨193, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨195, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨196, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨198, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨199, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨200, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨201, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨204, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨205, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨206, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨207, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨208, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨209, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨210, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨211, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨212, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨214, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨215, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨216, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨217, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨218, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨219, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨222, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨223, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨224, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨225, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨226, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨227, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨230, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨231, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨232, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(220,224),(224,228)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨247, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨251, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨252, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨253, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨254, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 164 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(158,160),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(156,158),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨4, [(156,158),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨5, [(156,158),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨6, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨7, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨8, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨9, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨10, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨11, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨12, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨13, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨14, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨15, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨16, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨17, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨18, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨20, [(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨21, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨22, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨31, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(216,224),(224,232)]⟩,
  ⟨35, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨36, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨37, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨38, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨39, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨40, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨41, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨42, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨43, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨44, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨45, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨46, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨47, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨48, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨49, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨50, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨54, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨55, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨56, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨57, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨58, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨59, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨71, [(156,158),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨72, [(156,158),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨73, [(156,158),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(156,158),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨75, [(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨79, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨81, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(150,152),(152,154),(154,156),(156,158),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(148,150),(150,152),(152,154),(154,156),(156,158),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨84, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(220,224),(224,228)]⟩,
  ⟨85, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨86, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨87, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨88, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨89, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨90, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨91, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨92, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨93, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨102, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨103, [(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨104, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨105, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨107, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨108, [(150,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨109, [(152,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(154,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(156,158),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨126, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨134, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨135, [(244,248)]⟩,
  ⟨137, [(220,224)]⟩,
  ⟨138, [(212,216),(216,224),(224,232)]⟩,
  ⟨139, [(208,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨140, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨141, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨143, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨144, [(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨145, [(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨146, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨147, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨148, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨149, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨150, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨151, [(196,200),(200,208),(208,216),(216,220)]⟩,
  ⟨188, [(216,220),(220,224),(224,228)]⟩,
  ⟨189, [(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨191, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨197, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨198, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨200, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨202, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨203, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨204, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨205, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨206, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨207, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨208, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨209, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨210, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨211, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨212, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨214, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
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
  ⟨226, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(224,228)]⟩,
  ⟨240, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨241, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨246, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨249, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨250, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨253, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨254, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 172 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨1, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨2, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨3, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨4, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨5, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨8, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨9, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨10, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨11, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨12, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨13, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨14, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨15, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨16, [(174,176),(176,178),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨18, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨20, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨21, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨22, [(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨23, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨27, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨29, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(208,224),(224,240),(240,244)]⟩,
  ⟨31, [(208,212),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨32, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨33, [(216,224),(224,232)]⟩,
  ⟨36, [(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨37, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨38, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨39, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨40, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨41, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨42, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨43, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨44, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨45, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨46, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨47, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨48, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨49, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨50, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨57, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨58, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨59, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨67, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨69, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨70, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨71, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨72, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨73, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨74, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨75, [(168,170),(170,172),(172,174),(174,176),(176,178),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨76, [(174,176),(176,178),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨79, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨81, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨82, [(208,216),(216,224),(224,240),(240,248),(248,256)]⟩,
  ⟨83, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨84, [(158,160),(160,162),(162,164),(164,166),(166,168),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨85, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨86, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨87, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨88, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨89, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨90, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨91, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨92, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨93, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(158,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨118, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨120, [(174,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨121, [(176,178),(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨124, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨126, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨132, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨134, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨135, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨138, [(216,220),(220,224),(224,228)]⟩,
  ⟨139, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨140, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨141, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨143, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨144, [(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨145, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨146, [(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨147, [(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨148, [(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨149, [(184,188),(188,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨150, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨151, [(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨152, [(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨153, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨189, [(212,216),(216,224),(224,232)]⟩,
  ⟨190, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨194, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨198, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨199, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨200, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨201, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨204, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨206, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨207, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨210, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨213, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨214, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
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
  ⟨225, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨227, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨228, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨230, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨240, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(220,224),(224,228)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨247, [(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨250, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨251, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨252, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨253, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨254, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 164 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨3, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨4, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨5, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨6, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨9, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨10, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨11, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨13, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨14, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨15, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨16, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨17, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,264)]⟩,
  ⟨21, [(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨22, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨28, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(208,216),(216,224),(224,232),(232,240)]⟩,
  ⟨31, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(216,224),(224,232)]⟩,
  ⟨35, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨36, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨37, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨38, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨39, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨40, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨41, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨42, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨43, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨44, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨45, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨46, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨47, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨48, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨49, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨58, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨59, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨62, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨66, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨71, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨72, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨73, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨75, [(170,172),(172,174),(174,176),(176,178),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨77, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨78, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨79, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨80, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨81, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨82, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨83, [(156,158),(158,160),(160,162),(162,164),(164,166),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨84, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(220,224),(224,228)]⟩,
  ⟨85, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨86, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,178)]⟩,
  ⟨87, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨88, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨89, [(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨90, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨119, [(174,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨120, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨129, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨133, [(216,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨134, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨137, [(220,224)]⟩,
  ⟨138, [(212,216),(216,224),(224,232)]⟩,
  ⟨139, [(208,216),(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨140, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨141, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨143, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨144, [(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨145, [(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨146, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨147, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨148, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨149, [(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨150, [(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨151, [(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨188, [(216,220),(220,224),(224,228)]⟩,
  ⟨189, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨192, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨193, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨195, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨197, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨200, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨203, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨204, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨205, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨206, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨208, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨209, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨210, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨212, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨213, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨214, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨215, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨216, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨221, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨222, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨223, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨224, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨225, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨238, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(224,228)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,240),(240,244)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨247, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨249, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨251, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨253, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨254, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 172 216 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((208:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((73728:ℝ)/65536)
    · have hL1 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((69632:ℝ)/65536)
      · have hL2 : f ∈ Icc ((65536:ℝ)/65536) ((69632:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨65536,69632⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 200 8 8 65536 69632 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : α ≤ ((168:ℝ)*(Real.pi/512))
        · have hL3 : α ∈ Icc ((160:ℝ)*(Real.pi/512)) ((168:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut3⟩
          have A : |α-angle 164| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have B : |β-angle 200| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 164 200 4 8 69632 73728 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
        · have hR3 : α ∈ Icc ((168:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,ha.2⟩
          have A : |α-angle 172| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have B : |β-angle 200| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 172 200 4 8 69632 73728 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
    · have hR1 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : α ≤ ((168:ℝ)*(Real.pi/512))
      · have hL2 : α ∈ Icc ((160:ℝ)*(Real.pi/512)) ((168:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut2⟩
        have A : |α-angle 164| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 164 200 4 8 73728 77824 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : α ∈ Icc ((168:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,ha.2⟩
        have A : |α-angle 172| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have B : |β-angle 200| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 172 200 4 8 73728 77824 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : β ∈ Icc ((208:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((73728:ℝ)/65536)
    · have hL1 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((69632:ℝ)/65536)
      · have hL2 : f ∈ Icc ((65536:ℝ)/65536) ((69632:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨65536,69632⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 168 216 8 8 65536 69632 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : α ≤ ((168:ℝ)*(Real.pi/512))
        · have hL3 : α ∈ Icc ((160:ℝ)*(Real.pi/512)) ((168:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut3⟩
          have A : |α-angle 164| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have B : |β-angle 216| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 164 216 4 8 69632 73728 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
        · have hR3 : α ∈ Icc ((168:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,ha.2⟩
          have A : |α-angle 172| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have B : |β-angle 216| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 172 216 4 8 69632 73728 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
    · have hR1 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : α ≤ ((168:ℝ)*(Real.pi/512))
      · have hL2 : α ∈ Icc ((160:ℝ)*(Real.pi/512)) ((168:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut2⟩
        have A : |α-angle 164| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 164 216 4 8 73728 77824 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
      · have hR2 : α ∈ Icc ((168:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,ha.2⟩
        have A : |α-angle 172| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have B : |β-angle 216| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 172 216 4 8 73728 77824 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
