import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
  ⟨0, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨1, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨2, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨3, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨4, [(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨5, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨6, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨7, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨8, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨9, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨10, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344)]⟩,
  ⟨11, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨12, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨13, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨14, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨15, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨16, [(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨17, [(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨18, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨19, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨20, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨21, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨22, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨23, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨24, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨25, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨26, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨27, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨28, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨29, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨30, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨31, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨32, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨33, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨34, [(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨35, [(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨36, [(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨37, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨38, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨39, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨40, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨41, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨42, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨43, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨44, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨45, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨46, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(216,224),(224,232),(232,236)]⟩,
  ⟨47, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(224,228)]⟩,
  ⟨48, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨49, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨50, [(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨51, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨52, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨53, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨54, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨55, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨56, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨57, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨58, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨59, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨60, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨61, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨62, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨63, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨64, [(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨65, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨66, [(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨67, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨68, [(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨69, [(148,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨70, [(148,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨71, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨72, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨73, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨74, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨75, [(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨76, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨77, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨78, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨79, [(192,196),(196,200),(200,208),(208,216),(216,220)]⟩,
  ⟨92, [(220,224),(224,228)]⟩,
  ⟨93, [(220,224),(224,228),(228,232)]⟩,
  ⟨94, [(220,224),(224,228),(228,232)]⟩,
  ⟨95, [(220,224),(224,228),(228,232)]⟩,
  ⟨96, [(220,224),(224,228),(228,232)]⟩,
  ⟨97, [(224,228)]⟩,
  ⟨105, [(208,212),(212,216),(216,220)]⟩,
  ⟨106, [(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨107, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨108, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨113, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨114, [(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨125, [(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨126, [(160,192),(192,256),(256,288)]⟩,
  ⟨127, [(164,168),(168,176),(176,192),(192,256),(256,288)]⟩,
  ⟨128, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨129, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨130, [(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨131, [(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨132, [(172,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨133, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨134, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨135, [(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨136, [(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨137, [(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨138, [(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨139, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨140, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨141, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨142, [(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨143, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨144, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨145, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨146, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨147, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨148, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨149, [(224,228),(228,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨150, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨151, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨152, [(220,224),(224,228),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨153, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨154, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨155, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308)]⟩,
  ⟨156, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨157, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨158, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨159, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨160, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨161, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨162, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨163, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨164, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨165, [(160,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨166, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨167, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨168, [(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨169, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨170, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨171, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨172, [(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨173, [(140,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨174, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨175, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨176, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨177, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨178, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨179, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨180, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨181, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨182, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨183, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨184, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨185, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨186, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨187, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨188, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨189, [(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨190, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨191, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨192, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨193, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨194, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨195, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨196, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨197, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨204, [(220,224),(224,228)]⟩,
  ⟨205, [(216,224),(224,232)]⟩,
  ⟨206, [(216,224),(224,232)]⟩,
  ⟨207, [(216,224),(224,232),(232,236)]⟩,
  ⟨208, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨209, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨210, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨211, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨212, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨213, [(208,224),(224,240)]⟩,
  ⟨214, [(208,224),(224,240)]⟩,
  ⟨215, [(208,224),(224,240)]⟩,
  ⟨216, [(208,224),(224,240)]⟩,
  ⟨217, [(208,224),(224,240)]⟩,
  ⟨218, [(208,224),(224,240)]⟩,
  ⟨219, [(208,224),(224,240)]⟩,
  ⟨220, [(204,208),(208,224),(224,240)]⟩,
  ⟨221, [(204,208),(208,224),(224,240)]⟩,
  ⟨222, [(200,208),(208,224),(224,240)]⟩,
  ⟨223, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨224, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨225, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨226, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨227, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨228, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨229, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨231, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨232, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨233, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨234, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨235, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨236, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨237, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨238, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨239, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨240, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨242, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨243, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨244, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨247, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨248, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨249, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨250, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨251, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨252, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨253, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨254, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨255, [(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 24 144 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨1, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨2, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨3, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨4, [(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨5, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨6, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨7, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨8, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨9, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨10, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨11, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨12, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨13, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨14, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨15, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨16, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨17, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨18, [(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨20, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨21, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨22, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨23, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨24, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨25, [(132,134),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨26, [(132,134),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨27, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨28, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨29, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨30, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨31, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨32, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨33, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨34, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨35, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨36, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨37, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨38, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨39, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨40, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨41, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨42, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨43, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨44, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(208,216),(216,224),(224,240),(240,248)]⟩,
  ⟨45, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨46, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(216,224),(224,232),(232,236)]⟩,
  ⟨47, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(220,224),(224,228)]⟩,
  ⟨48, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184)]⟩,
  ⟨49, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨50, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨51, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨52, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨53, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨54, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨55, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨56, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨57, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨58, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨59, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨60, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨61, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨62, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨63, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨64, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨65, [(132,134),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨66, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨67, [(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨68, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨69, [(144,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨70, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨71, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨72, [(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨73, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨74, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨75, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨76, [(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨77, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨78, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨79, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨80, [(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨89, [(220,224),(224,228)]⟩,
  ⟨90, [(220,224),(224,228)]⟩,
  ⟨91, [(220,224),(224,228)]⟩,
  ⟨92, [(220,224),(224,228),(228,232)]⟩,
  ⟨93, [(220,224),(224,228),(228,232)]⟩,
  ⟨94, [(220,224),(224,228),(228,232)]⟩,
  ⟨95, [(220,224),(224,228),(228,232)]⟩,
  ⟨96, [(220,224),(224,228),(228,232)]⟩,
  ⟨97, [(220,224),(224,228)]⟩,
  ⟨107, [(208,212),(212,216),(216,220)]⟩,
  ⟨108, [(196,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨109, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨110, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨111, [(184,188),(188,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨112, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(168,172),(172,176),(176,192),(192,256)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨126, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨127, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨128, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨129, [(168,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨130, [(172,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨131, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨132, [(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨133, [(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨134, [(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨135, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨136, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨137, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨138, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨139, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨140, [(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨141, [(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨142, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨143, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨144, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨145, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨146, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨147, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨148, [(220,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨149, [(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨150, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨151, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨152, [(220,224),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨153, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨154, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨155, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨156, [(192,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨157, [(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨158, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨159, [(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨160, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨161, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨162, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨163, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨164, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨165, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨166, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨167, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨168, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨169, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨170, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨171, [(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨172, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨173, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨174, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨175, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨176, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨177, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨178, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨179, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨180, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨181, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨182, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨183, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨184, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨185, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨186, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨187, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨188, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨189, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨190, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨191, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨192, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨193, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨194, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨195, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨196, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨204, [(220,224),(224,228),(228,232)]⟩,
  ⟨205, [(216,224),(224,232)]⟩,
  ⟨206, [(216,224),(224,232),(232,236)]⟩,
  ⟨207, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨208, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨209, [(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨210, [(208,224),(224,240)]⟩,
  ⟨211, [(208,224),(224,240)]⟩,
  ⟨212, [(208,224),(224,240)]⟩,
  ⟨213, [(208,224),(224,240)]⟩,
  ⟨214, [(208,224),(224,240)]⟩,
  ⟨215, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨217, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨220, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨221, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨222, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨223, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨224, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨225, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨226, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨227, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨228, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨229, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(130,132),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨232, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨233, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨234, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨235, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨236, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨237, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨238, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨239, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨240, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨241, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨242, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨243, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨244, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨248, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨249, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨250, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨251, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨252, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨253, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨254, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨255, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 24 144 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨1, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨2, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨3, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨4, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨5, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨6, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨7, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨8, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨9, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨10, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨11, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨12, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨13, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨16, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨18, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨19, [(148,150),(150,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨20, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨21, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨22, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨23, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨24, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨25, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨26, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨27, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨28, [(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨29, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨30, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨31, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨32, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨33, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨34, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨35, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨36, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨37, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨38, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨39, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨40, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨41, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨42, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨43, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨44, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨45, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨46, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨47, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(220,224),(224,228),(228,230)]⟩,
  ⟨48, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨49, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨50, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨51, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨52, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨53, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨54, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨55, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨56, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨57, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨58, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨59, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨60, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨61, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨62, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨63, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨64, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨65, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨66, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨67, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨68, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨69, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨70, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨71, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨72, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨73, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨74, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨75, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨76, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨77, [(164,166),(166,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨78, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨79, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨80, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨81, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨88, [(220,224),(224,228)]⟩,
  ⟨89, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨90, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨91, [(216,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨92, [(216,224),(224,228),(228,232),(232,234),(234,236),(236,238),(238,240)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨94, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨95, [(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨96, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨97, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨98, [(222,224),(224,226),(226,228)]⟩,
  ⟨110, [(198,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨111, [(192,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨112, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨113, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨114, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨115, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨116, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨121, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨126, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(174,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨130, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨134, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨135, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨136, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨137, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨138, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨139, [(190,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨140, [(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨142, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨143, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨144, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨145, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨146, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨147, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨148, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨149, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨150, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨151, [(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨152, [(216,218),(218,220),(220,224),(224,226),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨153, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨154, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨155, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨156, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨157, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨158, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨159, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨160, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨161, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨163, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨164, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨165, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨166, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨167, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨169, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨170, [(142,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨171, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨172, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨173, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨174, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨175, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨176, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨177, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨178, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨179, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨180, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨181, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨182, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨183, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨184, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨185, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨186, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨187, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨188, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨189, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨190, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨191, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨192, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨193, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨194, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨195, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨196, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨203, [(220,224),(224,228)]⟩,
  ⟨204, [(216,224),(224,232),(232,234)]⟩,
  ⟨205, [(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨206, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨207, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨208, [(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨209, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨210, [(206,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨211, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨212, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨213, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨214, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨215, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨216, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨217, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨218, [(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨219, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨220, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨221, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨222, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨223, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨224, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨225, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨226, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨227, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨228, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨229, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨230, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨232, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨233, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨234, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨235, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨236, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨237, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨238, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨239, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨240, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨241, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨242, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨243, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨247, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨248, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨249, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨250, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨251, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨252, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨253, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 24 144 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374)]⟩,
  ⟨1, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374)]⟩,
  ⟨2, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374)]⟩,
  ⟨3, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374)]⟩,
  ⟨4, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨5, [(188,190),(190,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨6, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨7, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨8, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨9, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨10, [(172,173),(173,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨11, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨12, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨13, [(164,165),(165,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨15, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨16, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨17, [(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨18, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨19, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨20, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,344),(344,348),(348,350)]⟩,
  ⟨21, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨22, [(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨23, [(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨24, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨25, [(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨26, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨27, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨28, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨29, [(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨30, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨31, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨32, [(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨33, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨34, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨35, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨36, [(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨37, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨38, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨39, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨40, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨41, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,173),(173,174),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨42, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,171),(171,172),(172,173),(173,174),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨43, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(172,173),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨44, [(112,113),(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(170,171),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨45, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨46, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,169),(169,170),(170,171),(171,172),(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨47, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,173),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨48, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨49, [(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨50, [(111,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨51, [(111,112),(112,113),(113,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨52, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨53, [(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨54, [(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨55, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨56, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨57, [(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨58, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨59, [(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨60, [(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨61, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨62, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨63, [(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨64, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨65, [(126,127),(127,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨66, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨67, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨68, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨69, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨70, [(136,137),(137,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨71, [(138,139),(139,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨72, [(141,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨73, [(143,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨74, [(146,147),(147,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨75, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨76, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨77, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨78, [(161,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨79, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨80, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨81, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨82, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨87, [(220,224),(224,228)]⟩,
  ⟨88, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨89, [(216,224),(224,228),(228,230)]⟩,
  ⟨90, [(216,224),(224,232)]⟩,
  ⟨91, [(216,224),(224,232),(232,234),(234,236),(236,238),(238,240)]⟩,
  ⟨92, [(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨93, [(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨94, [(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨95, [(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨96, [(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨97, [(218,220),(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨98, [(220,224),(224,228),(228,230)]⟩,
  ⟨113, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,220),(220,222),(222,224)]⟩,
  ⟨114, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨115, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,234)]⟩,
  ⟨116, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨117, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨118, [(182,184),(184,188),(188,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨119, [(180,182),(182,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨120, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,256)]⟩,
  ⟨122, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨123, [(176,184),(184,192),(192,256),(256,260),(260,262)]⟩,
  ⟨124, [(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨125, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨127, [(178,180),(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨131, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨133, [(184,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨134, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨135, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨136, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨137, [(190,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨138, [(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨139, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨141, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨142, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨143, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨144, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨145, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨146, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨147, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨148, [(224,226),(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨149, [(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨150, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨151, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨152, [(216,218),(218,220),(220,224),(224,226),(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨153, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,294)]⟩,
  ⟨154, [(198,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨155, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨156, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨157, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨158, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨159, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨160, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨161, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨162, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨163, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨164, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨165, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨166, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨167, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨168, [(143,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨169, [(140,141),(141,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨170, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨171, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨172, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨173, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨174, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨175, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨176, [(127,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨177, [(125,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨178, [(124,125),(125,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨179, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨180, [(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨181, [(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨182, [(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨183, [(123,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨184, [(123,124),(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨185, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨186, [(124,125),(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨187, [(125,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨188, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨189, [(128,129),(129,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨190, [(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨191, [(131,132),(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨192, [(134,135),(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨193, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨194, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨195, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨196, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173)]⟩,
  ⟨203, [(220,224),(224,228)]⟩,
  ⟨204, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨205, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨206, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨207, [(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨208, [(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨209, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨210, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨211, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨212, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨213, [(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨214, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨215, [(198,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨216, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨217, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨218, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨219, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨220, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨221, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨222, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨225, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨226, [(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨227, [(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨228, [(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨229, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨230, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨232, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨233, [(107,108),(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨234, [(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨235, [(101,102),(102,103),(103,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨236, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨237, [(96,97),(97,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨238, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨239, [(91,92),(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨240, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨241, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨242, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨243, [(83,84),(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨244, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨247, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨248, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨249, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨250, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨251, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨252, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨253, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 24 144 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨1, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨2, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨3, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨4, [(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨5, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨6, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨7, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨8, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨9, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨10, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨11, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨12, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨13, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨14, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨15, [(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨16, [(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨17, [(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨18, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨19, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨20, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨22, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨23, [(136,138),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨24, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨25, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨26, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨27, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨28, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨29, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨30, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨31, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨32, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨33, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨34, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨35, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨36, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨37, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨38, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨39, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨40, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,256),(256,264)]⟩,
  ⟨41, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨42, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨43, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨44, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(208,212),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨45, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(216,224),(224,232),(232,240)]⟩,
  ⟨46, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(220,224),(224,232),(232,236)]⟩,
  ⟨47, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(224,228)]⟩,
  ⟨48, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨49, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨50, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨51, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨52, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨53, [(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨54, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨55, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨56, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨57, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨58, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨59, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨60, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨61, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨62, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨63, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨64, [(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨65, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨66, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨67, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨68, [(164,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨69, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,220)]⟩,
  ⟨70, [(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨71, [(180,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨72, [(192,196)]⟩,
  ⟨84, [(228,232),(232,236),(236,240),(240,244)]⟩,
  ⟨85, [(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨86, [(220,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨87, [(216,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨88, [(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨89, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨90, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨91, [(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨92, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨93, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨94, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨95, [(216,224),(224,232),(232,240)]⟩,
  ⟨96, [(216,224),(224,232),(232,236)]⟩,
  ⟨97, [(220,224),(224,232)]⟩,
  ⟨103, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨104, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨106, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨108, [(164,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(152,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(152,156),(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨119, [(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨122, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨123, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨124, [(152,156),(156,160),(160,192),(192,256),(256,288)]⟩,
  ⟨125, [(156,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨126, [(156,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨127, [(156,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨128, [(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨129, [(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨130, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨131, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨132, [(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨133, [(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨134, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨135, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨136, [(176,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨137, [(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨138, [(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨139, [(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨140, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨141, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨142, [(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨143, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨144, [(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨145, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨146, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨147, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨148, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨149, [(224,228),(228,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨150, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨151, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨152, [(220,224),(224,228),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨153, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨154, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨155, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨156, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨157, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨158, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨159, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨160, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨161, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨162, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨163, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨164, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨165, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨166, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨167, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨168, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨169, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨170, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨171, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨172, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨173, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨174, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨175, [(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨176, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨177, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨178, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨179, [(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨180, [(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨181, [(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨182, [(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨183, [(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨184, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨185, [(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨186, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨187, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨188, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨189, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨190, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224)]⟩,
  ⟨191, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨192, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨193, [(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨204, [(220,224),(224,228)]⟩,
  ⟨205, [(216,224),(224,232)]⟩,
  ⟨206, [(216,224),(224,232)]⟩,
  ⟨207, [(216,224),(224,232)]⟩,
  ⟨208, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨209, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨210, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨211, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨212, [(208,212),(212,216),(216,224),(224,240)]⟩,
  ⟨213, [(208,216),(216,224),(224,240)]⟩,
  ⟨214, [(204,208),(208,224),(224,240)]⟩,
  ⟨215, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨216, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨217, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨218, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨220, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨221, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨222, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(164,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨224, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨225, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨226, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨227, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨228, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨229, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨230, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨231, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨232, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨233, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨234, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨235, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨236, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨237, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨238, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨243, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨246, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨247, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨252, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨253, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨254, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨255, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 24 176 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨1, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨2, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨3, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨4, [(190,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨5, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨6, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨8, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨9, [(172,174),(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨11, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨12, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨13, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨14, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨15, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨16, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨17, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨18, [(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨20, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨21, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨22, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨23, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨24, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨25, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨26, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨27, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨28, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨29, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨30, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨31, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨32, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨33, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨34, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨35, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨36, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨37, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨38, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨39, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨40, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨41, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨42, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨43, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨44, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨45, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(214,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨46, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(216,218),(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨47, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(220,224),(224,228),(228,230)]⟩,
  ⟨48, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨49, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨50, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨51, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨52, [(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨53, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨54, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨55, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨56, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨57, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨58, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨59, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨60, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨61, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨62, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨63, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨64, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨65, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨66, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨67, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨68, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨69, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨70, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨71, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨72, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨73, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨83, [(232,234),(234,236),(236,238),(238,240),(240,244),(244,246),(246,248),(248,250),(250,252)]⟩,
  ⟨84, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256)]⟩,
  ⟨85, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨86, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨87, [(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨88, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨89, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨90, [(212,214),(214,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨91, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨92, [(212,216),(216,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨93, [(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250)]⟩,
  ⟨94, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨95, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨96, [(216,218),(218,220),(220,224),(224,232),(232,236),(236,240)]⟩,
  ⟨97, [(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨98, [(222,224),(224,226),(226,228),(228,230)]⟩,
  ⟨103, [(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206)]⟩,
  ⟨104, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222),(222,224)]⟩,
  ⟨105, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨106, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨107, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨109, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨110, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨114, [(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨115, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(156,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(156,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨123, [(158,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(158,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨125, [(158,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨126, [(160,192),(192,256),(256,288)]⟩,
  ⟨127, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288)]⟩,
  ⟨128, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨129, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨130, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨131, [(168,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨132, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨133, [(172,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨134, [(174,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨135, [(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨136, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨137, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨138, [(182,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨139, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨140, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨141, [(190,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨142, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨143, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨144, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨145, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨146, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨147, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨148, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨149, [(230,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨150, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨151, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨152, [(216,218),(218,220),(220,224),(224,226),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨153, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨154, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨155, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨156, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨157, [(186,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨158, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨159, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨160, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨161, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨162, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨163, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨164, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨165, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨166, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨167, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨168, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨169, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨170, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨171, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨172, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨173, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨174, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨175, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨176, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨177, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨178, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨179, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨180, [(136,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨181, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨182, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨183, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨184, [(138,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨185, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨186, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨187, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨188, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨189, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨190, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218),(218,220)]⟩,
  ⟨191, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨192, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨203, [(222,224),(224,226)]⟩,
  ⟨204, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨205, [(216,224),(224,232)]⟩,
  ⟨206, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨207, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨208, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨209, [(208,210),(210,212),(212,216),(216,224),(224,240)]⟩,
  ⟨210, [(208,224),(224,240)]⟩,
  ⟨211, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨212, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨213, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨214, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨215, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨217, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨218, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨219, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨220, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨221, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨222, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨224, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨225, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨226, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨227, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨230, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨231, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨232, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨233, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨234, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨235, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨236, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨237, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨241, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨245, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨246, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨247, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨248, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨252, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨253, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 24 176 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨1, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨2, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨3, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨4, [(190,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨5, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨6, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨7, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨8, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨9, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨11, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨12, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,362)]⟩,
  ⟨13, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨14, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,358),(358,360)]⟩,
  ⟨15, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨16, [(154,155),(155,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨17, [(152,153),(153,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352),(352,354)]⟩,
  ⟨18, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨19, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨20, [(146,147),(147,148),(148,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨21, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨22, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨23, [(139,140),(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨24, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨25, [(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨26, [(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨27, [(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨28, [(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨29, [(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨30, [(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨31, [(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨32, [(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨33, [(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨34, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨35, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨36, [(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨37, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨38, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨39, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨40, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨41, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨42, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨43, [(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨44, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨45, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨46, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨47, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(220,224),(224,228),(228,230)]⟩,
  ⟨48, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨49, [(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨50, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190)]⟩,
  ⟨51, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨52, [(123,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨53, [(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨54, [(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨55, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨56, [(127,128),(128,129),(129,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨57, [(129,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,218),(218,220)]⟩,
  ⟨58, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨59, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨60, [(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨61, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨62, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨63, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨64, [(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨65, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨66, [(146,147),(147,148),(148,150),(150,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨67, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨68, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨69, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨70, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨71, [(161,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨72, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨73, [(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨74, [(184,186),(186,188)]⟩,
  ⟨82, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨83, [(230,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨84, [(226,228),(228,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨85, [(222,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨86, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨87, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨88, [(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨89, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨90, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨91, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨92, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨93, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨94, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨95, [(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨96, [(216,218),(218,220),(220,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨97, [(218,220),(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨98, [(222,224),(224,228),(228,230)]⟩,
  ⟨105, [(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,218)]⟩,
  ⟨106, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,224)]⟩,
  ⟨107, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨108, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨109, [(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨112, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨113, [(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨116, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨117, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨118, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨119, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨120, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨123, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨125, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨126, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨127, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨128, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨129, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨130, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨131, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨132, [(174,176),(176,192),(192,256),(256,272),(272,288),(288,290),(290,292)]⟩,
  ⟨133, [(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨134, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨135, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨136, [(182,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨137, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨138, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨139, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨140, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨142, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨143, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨144, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨145, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨146, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨147, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨148, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨149, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨150, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨151, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨152, [(216,218),(218,220),(220,224),(224,226),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨153, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨154, [(200,204),(204,208),(208,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨155, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨156, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨157, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨158, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨159, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨160, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨161, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨162, [(165,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨163, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨164, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨165, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨166, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨167, [(151,152),(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨168, [(149,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨169, [(146,147),(147,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨170, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨171, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨172, [(140,141),(141,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨173, [(139,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨174, [(137,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨175, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨176, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨177, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨178, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨179, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨180, [(132,133),(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨181, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨182, [(133,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨183, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨184, [(135,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨185, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨186, [(137,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨187, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨188, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨189, [(144,145),(145,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨190, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨191, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨192, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨203, [(222,224),(224,226),(226,228)]⟩,
  ⟨204, [(216,224),(224,232)]⟩,
  ⟨205, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨206, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨207, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨208, [(208,224),(224,240)]⟩,
  ⟨209, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨210, [(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨211, [(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨212, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨213, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨214, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨215, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨216, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨217, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨218, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨219, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨220, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨221, [(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨222, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨224, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨225, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨226, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨227, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨228, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨229, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨230, [(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨231, [(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨232, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨233, [(105,106),(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨234, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨235, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨236, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨237, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨239, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨240, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨241, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨243, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨245, [(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨246, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨247, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨248, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨249, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨252, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨253, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨254, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨255, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 24 176 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨1, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨2, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨3, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨4, [(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨5, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨6, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨7, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨13, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨15, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨16, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨17, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨18, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨19, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨20, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨21, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨22, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨23, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨24, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨25, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨26, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨27, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨28, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨29, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨30, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨31, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨32, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨33, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨34, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨35, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨36, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨37, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨38, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280)]⟩,
  ⟨39, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨40, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨41, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨42, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨43, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨44, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(208,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨45, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨46, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(216,224),(224,232),(232,236)]⟩,
  ⟨47, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(220,224),(224,228)]⟩,
  ⟨48, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168)]⟩,
  ⟨49, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨50, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180)]⟩,
  ⟨51, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨52, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196)]⟩,
  ⟨53, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨54, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨55, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨56, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨57, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨58, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨59, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨60, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨61, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨62, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨63, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨64, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨65, [(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨66, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨67, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨68, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨69, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨70, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨71, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨72, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨73, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨74, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,216)]⟩,
  ⟨75, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨76, [(162,164),(164,166),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨77, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨78, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨81, [(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨82, [(236,240),(240,244),(244,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨83, [(232,236),(236,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨84, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨85, [(224,232),(232,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨86, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨87, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨88, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨89, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨90, [(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨91, [(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨92, [(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨93, [(216,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨94, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨95, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨96, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨97, [(220,224),(224,232),(232,236)]⟩,
  ⟨98, [(220,224),(224,228)]⟩,
  ⟨108, [(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨109, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨110, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨111, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨112, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨114, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨115, [(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(172,176),(176,192),(192,256)]⟩,
  ⟨118, [(172,176),(176,192),(192,256)]⟩,
  ⟨119, [(168,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨127, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨132, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨133, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨134, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨135, [(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨136, [(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨137, [(188,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨138, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨139, [(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨142, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨143, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨144, [(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨145, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨146, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨147, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨148, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨149, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨150, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨151, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨152, [(220,224),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨153, [(208,216),(216,224),(224,232),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨154, [(200,208),(208,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨155, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨156, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨157, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨158, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨159, [(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨160, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨161, [(164,166),(168,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨163, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨164, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨165, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨166, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨167, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨168, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨169, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨170, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨171, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨172, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨173, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨174, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨175, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨176, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨177, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨178, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨179, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨180, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨181, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨182, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨183, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨184, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨185, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨186, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨187, [(132,134),(134,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨188, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224)]⟩,
  ⟨189, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨190, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨191, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨192, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨193, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨203, [(220,224),(224,228)]⟩,
  ⟨204, [(216,224),(224,232)]⟩,
  ⟨205, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨206, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨207, [(208,224),(224,240)]⟩,
  ⟨208, [(208,224),(224,240)]⟩,
  ⟨209, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨210, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨211, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨212, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨213, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨214, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨215, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨216, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨217, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨218, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨219, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨220, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨221, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨222, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨225, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨226, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨227, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨228, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨230, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨231, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨232, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨233, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨234, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨235, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨236, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨237, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨238, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨239, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨240, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨241, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨245, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨246, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨247, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨248, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨252, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224)]⟩,
  ⟨253, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨255, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 24 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨1, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨2, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨3, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨4, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨6, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨13, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨15, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨16, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨17, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨18, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨19, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨20, [(148,150),(150,152),(152,156),(156,160),(160,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨21, [(146,148),(148,150),(150,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨22, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨23, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨24, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨25, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨26, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨27, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨28, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨29, [(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨30, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨31, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨32, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨33, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨34, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨35, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨36, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨37, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨38, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(182,184),(184,186),(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨39, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨40, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨41, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨42, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨43, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨44, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(208,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨45, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨46, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(216,224),(224,232),(232,236)]⟩,
  ⟨47, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(220,224),(224,228)]⟩,
  ⟨48, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨49, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨50, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨51, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨52, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨53, [(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨54, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨55, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨56, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨57, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨58, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨59, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨60, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨61, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨62, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨63, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨64, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨65, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨66, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨67, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨68, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨69, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,210),(210,212)]⟩,
  ⟨70, [(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨71, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨72, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,206)]⟩,
  ⟨73, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨74, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨75, [(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨77, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨78, [(236,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨79, [(232,240),(240,248),(248,256),(256,264),(264,272),(272,276)]⟩,
  ⟨80, [(228,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨81, [(224,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨82, [(220,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨83, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨84, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨85, [(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨86, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨87, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨88, [(210,212),(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨89, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨90, [(212,216),(216,224),(224,240),(240,256),(256,264)]⟩,
  ⟨91, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨92, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨93, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨94, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨96, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨97, [(220,224),(224,232),(232,236)]⟩,
  ⟨98, [(220,224),(224,228)]⟩,
  ⟨105, [(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨106, [(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨107, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨108, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨109, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨110, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨111, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(166,168),(168,172),(172,176),(176,192),(192,256)]⟩,
  ⟨117, [(164,166),(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨126, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨127, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨129, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨131, [(174,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨132, [(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨133, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨134, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨135, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨136, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨137, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨138, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨139, [(190,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨141, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨142, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨143, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨144, [(206,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨145, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨146, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨147, [(220,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨148, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨149, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨150, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨151, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨152, [(220,224),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨153, [(206,208),(208,212),(212,216),(216,224),(224,232),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨154, [(198,200),(200,208),(208,224),(224,232),(232,236),(236,240),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨155, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨156, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨157, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨158, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨159, [(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨160, [(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨161, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨163, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨164, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨165, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨166, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨167, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨168, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨169, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨170, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨171, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨172, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨173, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨174, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨175, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨176, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨177, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨178, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨179, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨180, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨181, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨182, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨183, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨184, [(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨185, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨186, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨187, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨188, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨189, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨190, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨191, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨203, [(220,224),(224,228)]⟩,
  ⟨204, [(216,224),(224,232)]⟩,
  ⟨205, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨206, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨207, [(204,206),(206,208),(208,224),(224,240)]⟩,
  ⟨208, [(202,204),(204,208),(208,224),(224,240)]⟩,
  ⟨209, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨210, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨211, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨212, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨213, [(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨214, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨215, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨216, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨217, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨218, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨219, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨220, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨221, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨222, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨223, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256)]⟩,
  ⟨224, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨225, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨226, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨229, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨230, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨231, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨232, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨233, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨234, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨235, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨236, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨237, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨238, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨239, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨243, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨245, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨246, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨247, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨248, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨249, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨250, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨251, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨252, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224)]⟩,
  ⟨253, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216)]⟩,
  ⟨254, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216)]⟩,
  ⟨255, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 24 184 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((160:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((128:ℝ)*(Real.pi/512)) ((160:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 144| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 24 144 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 144| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 24 144 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((57344:ℝ)/65536)
      · have hL2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 144| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 24 144 8 16 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 144| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 24 144 8 16 57344 65536 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
  · have hR0 : β ∈ Icc ((160:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 176| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 24 176 8 16 32768 40960 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 176| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 24 176 8 16 40960 49152 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((57344:ℝ)/65536)
      · have hL2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 24| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 176| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 24 176 8 16 49152 57344 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : β ≤ ((176:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((160:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut3⟩
          have A : |α-angle 24| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 168| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 24 168 8 8 57344 65536 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : β ∈ Icc ((176:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have A : |α-angle 24| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 24 184 8 8 57344 65536 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
