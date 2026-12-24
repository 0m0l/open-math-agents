import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
  ⟨0, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨1, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨2, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨3, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨4, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨5, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨6, [(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨7, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨8, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨9, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨10, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨11, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨12, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨13, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨14, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨15, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨16, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨17, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨18, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨19, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨20, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨21, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨22, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨23, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨24, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨25, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨26, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨27, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨28, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨29, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨30, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨31, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨32, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨33, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨34, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨35, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨36, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨37, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(220,224),(224,232)]⟩,
  ⟨38, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨39, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨40, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨41, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨42, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨43, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨44, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨45, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨46, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨47, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨48, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨49, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨50, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨51, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨52, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨53, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨54, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨55, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨56, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨57, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨58, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨59, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨60, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨61, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨62, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨63, [(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨64, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨65, [(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨66, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨67, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨68, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨69, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨70, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨71, [(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨72, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨73, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨74, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨75, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨76, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨77, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨78, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨79, [(212,216),(216,224),(224,232)]⟩,
  ⟨80, [(216,224),(224,232)]⟩,
  ⟨81, [(216,224),(224,232)]⟩,
  ⟨82, [(216,224),(224,232)]⟩,
  ⟨83, [(216,224),(224,232)]⟩,
  ⟨84, [(216,224),(224,232)]⟩,
  ⟨85, [(220,224),(224,228)]⟩,
  ⟨86, [(220,224),(224,228)]⟩,
  ⟨87, [(220,224),(224,228)]⟩,
  ⟨103, [(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨105, [(184,188),(188,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨107, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(168,172),(172,176),(176,192),(192,256)]⟩,
  ⟨111, [(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨121, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨122, [(172,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨125, [(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272),(272,288)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,288)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨133, [(192,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨136, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨137, [(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨138, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨139, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨140, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨141, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨142, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨143, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨144, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨145, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨146, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨147, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨148, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨149, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨150, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨151, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨152, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨153, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨154, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨155, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨156, [(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨157, [(156,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨158, [(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨159, [(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨160, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨161, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨162, [(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨163, [(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨164, [(140,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨165, [(140,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨166, [(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨167, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨168, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨169, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨171, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨172, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨173, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨174, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨175, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨176, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨177, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨178, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨179, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨180, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨181, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨182, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨183, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨184, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨185, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨186, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨187, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨188, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨189, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨190, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨191, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨192, [(160,164),(164,168),(168,172)]⟩,
  ⟨194, [(220,224),(224,228)]⟩,
  ⟨195, [(220,224),(224,232),(232,236)]⟩,
  ⟨196, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨197, [(216,224),(224,232),(232,240)]⟩,
  ⟨198, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨200, [(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨201, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨203, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨204, [(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(208,224),(224,240),(240,244)]⟩,
  ⟨206, [(208,224),(224,232),(232,240),(240,244)]⟩,
  ⟨207, [(208,224),(224,232),(232,240)]⟩,
  ⟨208, [(208,224),(224,232),(232,240)]⟩,
  ⟨209, [(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨210, [(208,224),(224,240)]⟩,
  ⟨211, [(208,224),(224,240)]⟩,
  ⟨212, [(208,224),(224,240)]⟩,
  ⟨213, [(208,224),(224,240)]⟩,
  ⟨214, [(208,224),(224,240)]⟩,
  ⟨215, [(212,216),(216,224),(224,240)]⟩,
  ⟨216, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨217, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨218, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨219, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨220, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨221, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨222, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨223, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨224, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨225, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨226, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨227, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨231, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨233, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨234, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨236, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨237, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨238, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨239, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨240, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨241, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨242, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨243, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212)]⟩,
  ⟨244, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨245, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(220,224),(224,228)]⟩,
  ⟨246, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨247, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨248, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨249, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨250, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨251, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨252, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨253, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨254, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨255, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 120 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344)]⟩,
  ⟨1, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨2, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨3, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨4, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨5, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨6, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨7, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨8, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨9, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨10, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨11, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨12, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨13, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨14, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨15, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨16, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨17, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨18, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨19, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨20, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨21, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨22, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨23, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨24, [(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨25, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨26, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨27, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨28, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨29, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨30, [(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨31, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨32, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨33, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨34, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨35, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(208,212),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨36, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(216,224),(224,232),(232,240)]⟩,
  ⟨37, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(220,224),(224,228),(228,232)]⟩,
  ⟨38, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨39, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196)]⟩,
  ⟨40, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨41, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨42, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨43, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨44, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨45, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨46, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨47, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨48, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨49, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨50, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨51, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨52, [(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨53, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨54, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨55, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨56, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨57, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨58, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨59, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨60, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨61, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨62, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨63, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨64, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨65, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨66, [(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨67, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨68, [(148,152),(152,160),(160,192),(192,224),(224,256)]⟩,
  ⟨69, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨70, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨71, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨72, [(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨73, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨74, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨75, [(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨76, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨77, [(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨78, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨79, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨80, [(212,216),(216,224),(224,232)]⟩,
  ⟨81, [(216,224),(224,232)]⟩,
  ⟨82, [(216,224),(224,232)]⟩,
  ⟨83, [(216,224),(224,232)]⟩,
  ⟨84, [(216,224),(224,232)]⟩,
  ⟨85, [(216,224),(224,232)]⟩,
  ⟨86, [(216,224),(224,232)]⟩,
  ⟨87, [(220,224),(224,228)]⟩,
  ⟨88, [(220,224),(224,228)]⟩,
  ⟨105, [(200,204),(204,208),(208,216),(216,224)]⟩,
  ⟨106, [(192,196),(196,200),(200,208),(208,224),(224,228)]⟩,
  ⟨107, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨109, [(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(172,176),(176,192),(192,256)]⟩,
  ⟨114, [(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨123, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨124, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨125, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨128, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨130, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨131, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨132, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨136, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨137, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨138, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨139, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨140, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨141, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨142, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨143, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨144, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨145, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨146, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨147, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨148, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨149, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨150, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨151, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨152, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨153, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨154, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨155, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨156, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨157, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨158, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨159, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨160, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨161, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨162, [(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨163, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨164, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨165, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨166, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨167, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨168, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨169, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨171, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨172, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨173, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨174, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨175, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨176, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨177, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨178, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨179, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨180, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨181, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨182, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨183, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨184, [(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨185, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨186, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨187, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨188, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨189, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨190, [(160,164),(164,168),(168,172),(172,176)]⟩,
  ⟨194, [(220,224),(224,228),(228,232)]⟩,
  ⟨195, [(216,224),(224,232),(232,236)]⟩,
  ⟨196, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨197, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨198, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨199, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨200, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨201, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨202, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨203, [(208,224),(224,240),(240,248)]⟩,
  ⟨204, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨205, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨206, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨207, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨208, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨209, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨210, [(204,208),(208,224),(224,240)]⟩,
  ⟨211, [(208,224),(224,240)]⟩,
  ⟨212, [(208,224),(224,240)]⟩,
  ⟨213, [(208,224),(224,240)]⟩,
  ⟨214, [(208,224),(224,240)]⟩,
  ⟨215, [(208,224),(224,240)]⟩,
  ⟨216, [(208,224),(224,240)]⟩,
  ⟨217, [(208,224),(224,240)]⟩,
  ⟨218, [(208,224),(224,240)]⟩,
  ⟨219, [(164,168),(168,172),(172,176),(176,180),(180,184),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨220, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨221, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨222, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨223, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨224, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨225, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨226, [(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨227, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨228, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨236, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨237, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨238, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨239, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨240, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨241, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨242, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨243, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨244, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨245, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(220,224),(224,228)]⟩,
  ⟨246, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨247, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨248, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨249, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨250, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨251, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨252, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨253, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨254, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨255, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 120 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨1, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨2, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨3, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨4, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨5, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨6, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨7, [(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨8, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨9, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨10, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨11, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨12, [(140,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨13, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨14, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨15, [(128,130),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨16, [(126,128),(128,130),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨17, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨18, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨19, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨20, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨21, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨22, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨23, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨24, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨25, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨26, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨27, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨28, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨29, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨30, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨31, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨32, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨33, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨34, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨35, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨36, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(216,224),(224,232),(232,240)]⟩,
  ⟨37, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(220,224),(224,232)]⟩,
  ⟨38, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨39, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨40, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨41, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨42, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨43, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨44, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨45, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨46, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨47, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨48, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨49, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨50, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨51, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨52, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨53, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨54, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨55, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨56, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨57, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨58, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨59, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨60, [(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨61, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨62, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨63, [(124,126),(126,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨64, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨65, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨66, [(136,144),(144,160),(160,192),(192,224),(224,256),(256,260)]⟩,
  ⟨67, [(140,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨68, [(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨69, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨70, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨71, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨72, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨73, [(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨74, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨75, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨76, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨77, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨78, [(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨79, [(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨80, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨82, [(216,224),(224,232),(232,236)]⟩,
  ⟨83, [(216,224),(224,232)]⟩,
  ⟨84, [(216,224),(224,232)]⟩,
  ⟨85, [(216,224),(224,232)]⟩,
  ⟨86, [(216,224),(224,232)]⟩,
  ⟨87, [(216,224),(224,232)]⟩,
  ⟨88, [(220,224),(224,228)]⟩,
  ⟨107, [(208,212)]⟩,
  ⟨108, [(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨109, [(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨110, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨111, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(176,180),(180,184),(184,192),(192,256)]⟩,
  ⟨116, [(176,184),(184,192),(192,256)]⟩,
  ⟨117, [(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨118, [(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨119, [(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨120, [(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨126, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨127, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨128, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨129, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨130, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨131, [(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨132, [(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨134, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨136, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨137, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨138, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨139, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨140, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨141, [(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨142, [(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨143, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨144, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨145, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨146, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨147, [(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨148, [(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨149, [(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨150, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨151, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨152, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨153, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨154, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨155, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨156, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨157, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨158, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨159, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨160, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨161, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨162, [(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨163, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨164, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨165, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨166, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨167, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨168, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨169, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨170, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨171, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨172, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨173, [(128,130),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨174, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨175, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨176, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨177, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨178, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨179, [(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨180, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨181, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨182, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨183, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨184, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨185, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨186, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨187, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨188, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨194, [(220,224),(224,228),(228,232)]⟩,
  ⟨195, [(216,224),(224,232),(232,236)]⟩,
  ⟨196, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨197, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨198, [(208,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨199, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨200, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨201, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨202, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨203, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨204, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨205, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨208, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨209, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨210, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨211, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨212, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨213, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨214, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨215, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨217, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨220, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨221, [(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨222, [(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨223, [(126,128),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨224, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨225, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨226, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨227, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨228, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨229, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨236, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨237, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨238, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨239, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨240, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨241, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨242, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨243, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨244, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨245, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(220,224),(224,228)]⟩,
  ⟨246, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨247, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨248, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨249, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨250, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨251, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨252, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨253, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨254, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨255, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 120 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨1, [(172,174),(174,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨2, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨3, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨4, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨5, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨6, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨7, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨8, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨9, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨10, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨11, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨12, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨13, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨14, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨15, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨16, [(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨17, [(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨18, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨19, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨20, [(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨21, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨22, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨23, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨24, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨25, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨26, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨27, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨28, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨29, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨30, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨31, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨32, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨33, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨34, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,182),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨35, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨36, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(216,224),(224,232),(232,240)]⟩,
  ⟨37, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(220,224),(224,232)]⟩,
  ⟨38, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨39, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨40, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198)]⟩,
  ⟨41, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨42, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨43, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨44, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨45, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨46, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨47, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨48, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨49, [(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨50, [(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨51, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨52, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨53, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨54, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨55, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨56, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨57, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨58, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨59, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨60, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨61, [(116,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨62, [(118,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨63, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨64, [(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨65, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨66, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨67, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨68, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨69, [(142,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨70, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨71, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨72, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨73, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨74, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨75, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨76, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨77, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨78, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨79, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨80, [(200,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨81, [(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨82, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨83, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨84, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨85, [(216,224),(224,232)]⟩,
  ⟨86, [(216,224),(224,232)]⟩,
  ⟨87, [(216,224),(224,232)]⟩,
  ⟨88, [(220,224),(224,228)]⟩,
  ⟨110, [(202,204),(204,206),(206,208),(208,212),(212,216)]⟩,
  ⟨111, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨112, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨113, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨114, [(186,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨115, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨116, [(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(182,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨119, [(182,184),(184,192),(192,256)]⟩,
  ⟨120, [(182,184),(184,192),(192,256),(256,260)]⟩,
  ⟨121, [(182,184),(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨122, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨123, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨126, [(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨127, [(186,188),(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨130, [(190,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨131, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨132, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨133, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨134, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨135, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨136, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨137, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨138, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨139, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨140, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨141, [(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨142, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨143, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨144, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨145, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨146, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨147, [(186,188),(188,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨148, [(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨149, [(178,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨150, [(174,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨151, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨152, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨153, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨154, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨155, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨156, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨157, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨158, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨159, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨160, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨161, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨162, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨163, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨164, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨165, [(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨166, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨167, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨168, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨169, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨170, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨171, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨172, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨173, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨174, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨175, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨176, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨177, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨178, [(132,134),(134,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨179, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨180, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨181, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨182, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨183, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨184, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨185, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨186, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨187, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨188, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨194, [(216,224),(224,228),(228,232)]⟩,
  ⟨195, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨196, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨197, [(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨198, [(206,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨199, [(206,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨200, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨201, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨202, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨203, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨204, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨205, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨206, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨207, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨211, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨212, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨213, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨214, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨215, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨216, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨217, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨218, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨219, [(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨220, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨221, [(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨222, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨223, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨224, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨225, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨226, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨227, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨228, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨229, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨230, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨237, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨238, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨239, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨240, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨241, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨242, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨243, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,210)]⟩,
  ⟨244, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨245, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(220,224),(224,228)]⟩,
  ⟨246, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨247, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,224),(224,232),(232,240)]⟩,
  ⟨248, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨249, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨250, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨253, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨254, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨255, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨57344,65536⟩ (sq ⟨57344,65536⟩) (cube ⟨57344,65536⟩) 120 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨1, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨2, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨4, [(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨5, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨6, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨7, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨8, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨9, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨10, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨11, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨12, [(146,148),(148,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨13, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨14, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨15, [(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨16, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨17, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨18, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨19, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨20, [(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨21, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨22, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304),(304,308),(308,310)]⟩,
  ⟨23, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨24, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨25, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298)]⟩,
  ⟨26, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨27, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨28, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨29, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨30, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨31, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨32, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨33, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨34, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨35, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨36, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(214,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨37, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(218,220),(220,224),(224,232),(232,234),(234,236)]⟩,
  ⟨38, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182)]⟩,
  ⟨39, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188)]⟩,
  ⟨40, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨41, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨42, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨43, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨44, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨45, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨46, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨47, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨48, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨49, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨50, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨51, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨52, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨53, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨54, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨55, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨56, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨57, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨58, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨59, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨60, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨61, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨62, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨63, [(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨64, [(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨65, [(122,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨66, [(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨67, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨68, [(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨69, [(138,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨70, [(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨71, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨72, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨73, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨74, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨75, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨76, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨77, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨78, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨79, [(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨80, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨81, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨82, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨83, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨84, [(210,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨85, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨86, [(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨87, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨88, [(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨113, [(208,210),(210,212),(212,214),(214,216),(216,218)]⟩,
  ⟨114, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,226)]⟩,
  ⟨115, [(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨116, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨117, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨118, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨119, [(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨120, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(188,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨122, [(188,192),(192,224),(224,256),(256,258)]⟩,
  ⟨123, [(188,192),(192,256),(256,260)]⟩,
  ⟨124, [(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨126, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(190,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨128, [(190,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨129, [(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨130, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨131, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨132, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨133, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨136, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨137, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨138, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨139, [(222,224),(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨140, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨141, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨142, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨143, [(210,212),(212,216),(216,224),(224,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨144, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨145, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨146, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨147, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨148, [(180,182),(182,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨149, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨150, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨151, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨152, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨153, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨154, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨155, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨156, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨157, [(150,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨158, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨159, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨160, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨161, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨162, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨163, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨164, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨165, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨166, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨167, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨168, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨169, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨170, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨171, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨172, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨173, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨174, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨175, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨176, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨177, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨178, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨179, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨180, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨181, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨182, [(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨183, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨184, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨185, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨186, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨194, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨195, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨196, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨197, [(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨198, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨199, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨200, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨201, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨202, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨203, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨204, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨205, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨206, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨207, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨208, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨209, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨210, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨211, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨212, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨213, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨214, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨215, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨216, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨217, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨218, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨219, [(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨220, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨221, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨222, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨223, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨224, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨225, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨226, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨227, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨228, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨229, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨230, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨231, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨232, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨234, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨235, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨236, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨237, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨238, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨239, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨240, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨241, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨242, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨243, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨244, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨245, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(220,224),(224,228),(228,230)]⟩,
  ⟨246, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨247, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨248, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨249, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨250, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨251, [(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨252, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨253, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨254, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨255, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨65536,73728⟩ (sq ⟨65536,73728⟩) (cube ⟨65536,73728⟩) 120 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370),(370,372)]⟩,
  ⟨1, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨2, [(171,172),(172,174),(174,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨3, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨4, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨5, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨6, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨7, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨8, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨9, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨10, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨11, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨12, [(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨13, [(145,146),(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨14, [(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨15, [(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨16, [(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨17, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨18, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨19, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨20, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨21, [(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨22, [(108,109),(109,110),(110,111),(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨23, [(105,106),(106,107),(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨24, [(102,103),(103,104),(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨25, [(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨26, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨27, [(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨28, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨29, [(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨30, [(95,96),(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨31, [(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(163,164),(164,165),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨32, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨33, [(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,163),(163,164),(164,165),(165,166),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨34, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(166,167),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨35, [(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,167),(167,168),(168,169),(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨36, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,171),(171,172),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨37, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨38, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨39, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨40, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨41, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨42, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨43, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨44, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨45, [(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨46, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨47, [(88,89),(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨48, [(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨49, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨50, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨51, [(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨52, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨53, [(94,95),(95,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨54, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨55, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨56, [(98,99),(99,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨57, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨58, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨59, [(103,104),(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨60, [(105,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨61, [(107,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨62, [(109,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨63, [(111,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨64, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨65, [(117,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨66, [(121,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨67, [(124,125),(125,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨68, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨69, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨70, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨71, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨72, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨73, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨74, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨75, [(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨76, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨77, [(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨78, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,240)]⟩,
  ⟨79, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,240)]⟩,
  ⟨80, [(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,240)]⟩,
  ⟨81, [(198,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,240)]⟩,
  ⟨82, [(202,204),(204,206),(206,208),(208,216),(216,224),(224,240)]⟩,
  ⟨83, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨84, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨85, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨86, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨87, [(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨88, [(216,218),(218,220),(220,224),(224,228),(228,232)]⟩,
  ⟨89, [(222,224),(224,226)]⟩,
  ⟨117, [(212,214),(214,216),(216,218)]⟩,
  ⟨118, [(204,208),(208,216),(216,224),(224,228)]⟩,
  ⟨119, [(200,204),(204,208),(208,224),(224,232),(232,234)]⟩,
  ⟨120, [(198,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨121, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨122, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨123, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨124, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨125, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨127, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨128, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,264)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨130, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨131, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨132, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨133, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨134, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨135, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨136, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨137, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨138, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨139, [(228,230),(230,232),(232,234),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨140, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨141, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨142, [(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨143, [(210,212),(212,216),(216,224),(224,232),(232,234),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨144, [(202,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨145, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨146, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨147, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨148, [(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨149, [(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨150, [(170,171),(171,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨151, [(167,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨152, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨153, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨154, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨155, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨156, [(151,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨157, [(149,150),(150,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨158, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨159, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨160, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨161, [(140,142),(142,144),(144,160),(160,192),(192,256),(256,272),(272,274)]⟩,
  ⟨162, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨163, [(136,137),(137,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨164, [(135,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨165, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨166, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨167, [(131,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨168, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨169, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨170, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨171, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨172, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨173, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨174, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨175, [(130,131),(131,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨176, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨177, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨178, [(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨179, [(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨180, [(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨181, [(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨182, [(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨183, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨184, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182)]⟩,
  ⟨185, [(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173)]⟩,
  ⟨194, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨195, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨196, [(208,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨197, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨198, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨199, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨200, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨201, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨202, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨203, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨204, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨205, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨206, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨207, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨208, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨209, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨210, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨211, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨212, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨213, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨214, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨215, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨216, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨217, [(131,132),(132,133),(133,134),(134,135),(135,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨218, [(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨219, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨220, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨221, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨222, [(106,107),(107,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨223, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨224, [(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨225, [(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨226, [(95,96),(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨227, [(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨228, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨229, [(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨230, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(84,85),(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨232, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨234, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨235, [(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨236, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨237, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨238, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨239, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨240, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨241, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨242, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨243, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨244, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨245, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(220,224),(224,228),(228,230)]⟩,
  ⟨246, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨247, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨248, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨249, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨250, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨251, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨252, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨253, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨254, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨255, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨73728,81920⟩ (sq ⟨73728,81920⟩) (cube ⟨73728,81920⟩) 120 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374),(374,376)]⟩,
  ⟨1, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨2, [(172,173),(173,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨3, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨4, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨5, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨6, [(163,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨7, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨8, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨9, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨10, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨11, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨12, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,349),(349,350)]⟩,
  ⟨13, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,345),(345,346),(346,347)]⟩,
  ⟨14, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,341),(341,342),(342,343),(343,344)]⟩,
  ⟨15, [(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,339),(339,340),(340,341)]⟩,
  ⟨16, [(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,335),(335,336),(336,337)]⟩,
  ⟨17, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,333),(333,334)]⟩,
  ⟨18, [(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,329),(329,330),(330,331)]⟩,
  ⟨19, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,325),(325,326),(326,327)]⟩,
  ⟨20, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,321),(321,322),(322,323)]⟩,
  ⟨21, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,317),(317,318),(318,319)]⟩,
  ⟨22, [(109,110),(110,111),(111,112),(112,113),(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312),(312,313),(313,314),(314,315)]⟩,
  ⟨23, [(105,106),(106,107),(107,108),(108,109),(109,110),(110,111),(111,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,309),(309,310),(310,311)]⟩,
  ⟨24, [(103,104),(104,105),(105,106),(106,107),(107,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304),(304,305),(305,306),(306,307)]⟩,
  ⟨25, [(101,102),(102,103),(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,301),(301,302),(302,303)]⟩,
  ⟨26, [(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,297),(297,298)]⟩,
  ⟨27, [(98,99),(99,100),(100,101),(101,102),(102,103),(103,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(171,172),(172,173),(173,174),(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,293),(293,294)]⟩,
  ⟨28, [(97,98),(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(156,157),(178,179),(179,180),(180,181),(181,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289)]⟩,
  ⟨29, [(96,97),(97,98),(98,99),(99,100),(100,101),(101,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(184,185),(185,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨30, [(95,96),(96,97),(97,98),(98,99),(99,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,151),(151,152),(152,153),(153,154),(154,155),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨31, [(94,95),(95,96),(96,97),(97,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,151),(151,152),(152,153),(153,154),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274)]⟩,
  ⟨32, [(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,153),(153,154),(154,155),(155,156),(197,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨33, [(91,92),(92,93),(93,94),(94,95),(95,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,155),(155,156),(156,157),(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨34, [(90,91),(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,157),(157,158),(158,159),(159,160),(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨35, [(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,161),(161,162),(162,163),(207,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,250),(250,252),(252,253),(253,254)]⟩,
  ⟨36, [(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,165),(165,166),(211,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247)]⟩,
  ⟨37, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,169),(169,170),(170,171),(216,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨38, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177)]⟩,
  ⟨39, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(180,181),(181,182),(182,183)]⟩,
  ⟨40, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,189),(189,190)]⟩,
  ⟨41, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,195),(195,196),(196,197)]⟩,
  ⟨42, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,203),(203,204),(204,205)]⟩,
  ⟨43, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,211),(211,212)]⟩,
  ⟨44, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,217)]⟩,
  ⟨45, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨46, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨47, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨48, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨49, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨50, [(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨51, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨52, [(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨53, [(90,91),(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨54, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242),(242,243)]⟩,
  ⟨55, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨56, [(94,95),(95,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨57, [(96,97),(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨58, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨59, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨60, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨61, [(103,104),(104,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨62, [(105,106),(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨63, [(107,108),(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨64, [(110,112),(112,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨65, [(113,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨66, [(117,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨67, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨68, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨69, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨70, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨71, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨72, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨73, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨74, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨75, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨76, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨77, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,241)]⟩,
  ⟨78, [(170,171),(171,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,241)]⟩,
  ⟨79, [(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨80, [(183,184),(184,185),(185,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨81, [(190,191),(191,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨82, [(196,197),(197,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,241)]⟩,
  ⟨83, [(200,201),(201,202),(202,204),(204,206),(206,208),(208,224),(224,240),(240,241)]⟩,
  ⟨84, [(204,205),(205,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,241)]⟩,
  ⟨85, [(206,207),(207,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨86, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨87, [(212,214),(214,216),(216,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨88, [(215,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨89, [(222,224),(224,226)]⟩,
  ⟨121, [(212,213),(213,214),(214,216),(216,218),(218,220),(220,222),(222,223),(223,224)]⟩,
  ⟨122, [(206,208),(208,216),(216,224),(224,232),(232,233)]⟩,
  ⟨123, [(202,203),(203,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨124, [(201,202),(202,204),(204,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨125, [(199,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨126, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨127, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨128, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨129, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,259),(259,260)]⟩,
  ⟨130, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,261),(261,262)]⟩,
  ⟨131, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨132, [(203,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨133, [(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,267)]⟩,
  ⟨134, [(207,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨135, [(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨136, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨137, [(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,269),(269,270),(270,271),(271,272),(272,273)]⟩,
  ⟨138, [(221,222),(222,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274)]⟩,
  ⟨139, [(233,234),(234,235),(235,236),(236,237),(237,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,271),(271,272),(272,273),(273,274),(274,275)]⟩,
  ⟨140, [(244,245),(245,246),(246,247),(247,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277)]⟩,
  ⟨141, [(246,247),(247,248),(248,249),(249,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276),(276,277),(277,278)]⟩,
  ⟨142, [(240,241),(241,242),(242,243),(243,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,275),(275,276),(276,277),(277,278),(278,279),(279,280)]⟩,
  ⟨143, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(232,233),(233,234),(234,235),(235,236),(236,237),(237,238),(238,239),(239,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281)]⟩,
  ⟨144, [(200,202),(202,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨145, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨146, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨147, [(183,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨148, [(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨149, [(173,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287)]⟩,
  ⟨150, [(169,170),(170,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨151, [(166,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285)]⟩,
  ⟨152, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨153, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,283)]⟩,
  ⟨154, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282)]⟩,
  ⟨155, [(153,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨156, [(150,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,279)]⟩,
  ⟨157, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,277),(277,278)]⟩,
  ⟨158, [(145,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨159, [(143,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨160, [(141,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,273)]⟩,
  ⟨161, [(139,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨162, [(137,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨163, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨164, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,265)]⟩,
  ⟨165, [(133,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨166, [(131,132),(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨167, [(130,131),(131,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,257)]⟩,
  ⟨168, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨169, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨170, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨171, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨172, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨173, [(129,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨174, [(130,131),(131,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨175, [(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨176, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨177, [(133,134),(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨178, [(135,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,218),(218,219),(219,220)]⟩,
  ⟨179, [(137,138),(138,139),(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,215)]⟩,
  ⟨180, [(140,141),(141,142),(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,209)]⟩,
  ⟨181, [(144,145),(145,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,201),(201,202)]⟩,
  ⟨182, [(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,193),(193,194)]⟩,
  ⟨183, [(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183)]⟩,
  ⟨194, [(214,215),(215,216),(216,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨195, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244),(244,246),(246,247)]⟩,
  ⟨196, [(207,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251),(251,252)]⟩,
  ⟨197, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨198, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨199, [(200,201),(201,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨200, [(199,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264)]⟩,
  ⟨201, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266)]⟩,
  ⟨202, [(197,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,267)]⟩,
  ⟨203, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,267),(267,268),(268,269)]⟩,
  ⟨204, [(195,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨205, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨206, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271)]⟩,
  ⟨207, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272)]⟩,
  ⟨208, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨209, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨210, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,267),(267,268)]⟩,
  ⟨211, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264),(264,265)]⟩,
  ⟨212, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨213, [(190,191),(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259),(259,260)]⟩,
  ⟨214, [(188,189),(189,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257)]⟩,
  ⟨215, [(183,184),(184,185),(185,186),(186,187),(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨216, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨217, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨218, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨219, [(111,112),(112,113),(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨220, [(107,108),(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,249),(249,250)]⟩,
  ⟨221, [(103,104),(104,105),(105,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨222, [(100,101),(101,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨223, [(97,98),(98,99),(99,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,245)]⟩,
  ⟨224, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨225, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨226, [(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨227, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨228, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨229, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨230, [(80,81),(81,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨232, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,241),(241,242)]⟩,
  ⟨233, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨234, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨235, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,241)]⟩,
  ⟨236, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨237, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨238, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,237)]⟩,
  ⟨239, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨240, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230),(230,231)]⟩,
  ⟨241, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226),(226,227)]⟩,
  ⟨242, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216),(216,217),(217,218)]⟩,
  ⟨243, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208),(208,209)]⟩,
  ⟨244, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,207)]⟩,
  ⟨245, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,205),(205,206),(220,224),(224,228),(228,230),(230,231)]⟩,
  ⟨246, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,203),(203,204),(204,205),(205,206),(213,214),(214,216),(216,224),(224,232),(232,236),(236,237),(237,238)]⟩,
  ⟨247, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,243)]⟩,
  ⟨248, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨249, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨250, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,253),(253,254)]⟩,
  ⟨251, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,257)]⟩,
  ⟨252, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨253, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,262),(262,263)]⟩,
  ⟨254, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,265),(265,266)]⟩,
  ⟨255, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨81920,90112⟩ (sq ⟨81920,90112⟩) (cube ⟨81920,90112⟩) 120 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376)]⟩,
  ⟨1, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨2, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨3, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨4, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨5, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨6, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨7, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨8, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨9, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨10, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨11, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨12, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨13, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨14, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨15, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨16, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨17, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨18, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨19, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨20, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨21, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨22, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨23, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨24, [(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨25, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨26, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨27, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨28, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨29, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨30, [(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨31, [(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨32, [(92,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨33, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨34, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨35, [(86,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨36, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨37, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨38, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172)]⟩,
  ⟨39, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨40, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186)]⟩,
  ⟨41, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194)]⟩,
  ⟨42, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨43, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨44, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨45, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨46, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨47, [(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨48, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨49, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨50, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨51, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨52, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨53, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨54, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨55, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨56, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨57, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨58, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨59, [(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨60, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨61, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨62, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨63, [(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨64, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨65, [(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨66, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨67, [(114,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨68, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨69, [(120,122),(122,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨70, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨71, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨72, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨73, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236),(236,240)]⟩,
  ⟨74, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨75, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨76, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨77, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨78, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨79, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨80, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨81, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨82, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨83, [(190,192),(192,194),(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨84, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨85, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨86, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨87, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨88, [(214,216),(216,224),(224,232),(232,234)]⟩,
  ⟨89, [(222,224),(224,226)]⟩,
  ⟨124, [(212,214),(214,216),(216,224),(224,228)]⟩,
  ⟨125, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨126, [(206,208),(208,224),(224,240),(240,242)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨131, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨132, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨133, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨134, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨135, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨136, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨137, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨138, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨139, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨140, [(256,258),(258,260),(260,262)]⟩,
  ⟨141, [(258,260),(260,262),(262,264)]⟩,
  ⟨142, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨143, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨144, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨146, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨147, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨148, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨149, [(172,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨150, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨151, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨152, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨153, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨154, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨155, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨156, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨157, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨158, [(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨159, [(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨160, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨161, [(136,138),(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨162, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨163, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨164, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨165, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨166, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,258)]⟩,
  ⟨167, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨168, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨169, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨170, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨171, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨172, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨173, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨174, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨175, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨176, [(130,132),(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨177, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨178, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨179, [(136,138),(138,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨180, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨181, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨182, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨183, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨194, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨195, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨196, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,254)]⟩,
  ⟨197, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨198, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨199, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨200, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨201, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨203, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨204, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨205, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨206, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨207, [(192,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨208, [(190,192),(192,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨209, [(190,192),(192,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨210, [(190,192),(192,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨211, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨212, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨213, [(186,188),(188,190),(190,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨214, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨215, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨216, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨217, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(276,278)]⟩,
  ⟨218, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258),(300,304),(304,308)]⟩,
  ⟨219, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(300,304),(304,308),(308,312)]⟩,
  ⟨220, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨223, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(304,308),(308,312),(312,316)]⟩,
  ⟨224, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(304,308),(308,312),(312,316)]⟩,
  ⟨225, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242),(304,308),(308,312),(312,316)]⟩,
  ⟨226, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240),(304,308),(308,312),(312,316)]⟩,
  ⟨227, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨229, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨235, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨236, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨241, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨243, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨244, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨245, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(220,224),(224,228),(228,230)]⟩,
  ⟨246, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨247, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨248, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨249, [(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨250, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨251, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨252, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨253, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨254, [(64,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨255, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨90112,98304⟩ (sq ⟨90112,98304⟩) (cube ⟨90112,98304⟩) 120 40 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨1, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨2, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨4, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨5, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨6, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨7, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366),(366,368)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨9, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨10, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨11, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨12, [(154,156),(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨13, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨14, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨15, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨16, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨17, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨18, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332)]⟩,
  ⟨19, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨20, [(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨21, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨22, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨23, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312)]⟩,
  ⟨24, [(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308)]⟩,
  ⟨25, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨26, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨27, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨28, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨29, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨30, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨31, [(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨32, [(94,96),(96,98),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨33, [(92,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨34, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨35, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨36, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨37, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨38, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨39, [(81,82),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178)]⟩,
  ⟨40, [(81,82),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184)]⟩,
  ⟨41, [(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192)]⟩,
  ⟨42, [(80,81),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨43, [(80,81),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨44, [(80,81),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨45, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨46, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨47, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨48, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨49, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨50, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨51, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨52, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨53, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨54, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨55, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨56, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨57, [(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨58, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨59, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨60, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨61, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨62, [(102,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨63, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨64, [(106,108),(108,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨65, [(110,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨66, [(112,114),(114,116),(116,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨67, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨68, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨69, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨70, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨71, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨72, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨73, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨74, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨75, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨76, [(154,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨77, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨78, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨79, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨80, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨81, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨82, [(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨83, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨84, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨85, [(206,208),(208,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨86, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨87, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨88, [(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨89, [(222,224),(224,226)]⟩,
  ⟨122, [(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨123, [(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨124, [(202,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨125, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨128, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨129, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨130, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨131, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨132, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨133, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨134, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨135, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨136, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨137, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨138, [(222,224),(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨139, [(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨140, [(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨141, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨142, [(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨143, [(208,210),(210,212),(212,216),(216,224),(224,228),(228,230),(230,232),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨144, [(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨145, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨146, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨147, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨148, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨149, [(172,176),(176,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨150, [(168,172),(172,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨151, [(164,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨152, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨153, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨154, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨155, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨156, [(148,150),(150,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨157, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨158, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨159, [(142,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨160, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨161, [(138,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨162, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨163, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨164, [(134,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨165, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨166, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨167, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨168, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨169, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨170, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨171, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨172, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨173, [(130,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,234)]⟩,
  ⟨174, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨175, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨176, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨177, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨178, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨179, [(142,144),(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨180, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨181, [(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨194, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨195, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨196, [(206,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨197, [(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨198, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨199, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨200, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨201, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨202, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨203, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨204, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨205, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨206, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨207, [(190,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨208, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨209, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨210, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨211, [(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨212, [(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨213, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨214, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨215, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨216, [(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨217, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨218, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨219, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨220, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨221, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨222, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨223, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨224, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨225, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨226, [(80,81),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨227, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨228, [(75,76),(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨229, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨234, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨235, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨236, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨237, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨238, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨239, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨240, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨241, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨242, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨243, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨244, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨245, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨246, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨247, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨248, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨249, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨250, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨251, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨252, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨253, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨254, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨255, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨90112,98304⟩ (sq ⟨90112,98304⟩) (cube ⟨90112,98304⟩) 120 56 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : f ≤ ((65536:ℝ)/65536)
  · have hL0 : f ∈ Icc ((32768:ℝ)/65536) ((65536:ℝ)/65536) := ⟨hf.1,hcut0⟩
    by_cases hcut1 : f ≤ ((49152:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 120| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 120 48 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 120| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 120 48 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : f ∈ Icc ((49152:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : f ≤ ((57344:ℝ)/65536)
      · have hL2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 120| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 120 48 8 16 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((57344:ℝ)/65536) ((65536:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 120| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨57344,65536⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 120 48 8 16 57344 65536 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
  · have hR0 : f ∈ Icc ((65536:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut0).le,hf.2⟩
    by_cases hcut1 : f ≤ ((81920:ℝ)/65536)
    · have hL1 : f ∈ Icc ((65536:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((65536:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 120| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨65536,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 120 48 8 16 65536 73728 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 120| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨73728,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 120 48 8 16 73728 81920 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : f ∈ Icc ((81920:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : f ≤ ((90112:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((90112:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 120| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hb.1,hb.2]
        have F : (⟨81920,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 120 48 8 16 81920 90112 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((90112:ℝ)/65536) ((98304:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : β ≤ ((48:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((32:ℝ)*(Real.pi/512)) ((48:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut3⟩
          have A : |α-angle 120| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 40| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨90112,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 120 40 8 8 90112 98304 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : β ∈ Icc ((48:ℝ)*(Real.pi/512)) ((64:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hb.2⟩
          have A : |α-angle 120| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 56| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨90112,98304⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 120 56 8 8 90112 98304 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
