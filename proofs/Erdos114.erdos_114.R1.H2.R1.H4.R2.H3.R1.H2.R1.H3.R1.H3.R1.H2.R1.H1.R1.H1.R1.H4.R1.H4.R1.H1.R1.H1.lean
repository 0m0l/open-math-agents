import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
  ⟨0, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388)]⟩,
  ⟨1, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨2, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨3, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨5, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨6, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨7, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨8, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨10, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨12, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨13, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨16, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨17, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨18, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨19, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨20, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨21, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨22, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨23, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨24, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨25, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨26, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨28, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨29, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨31, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨32, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨33, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨34, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨35, [(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276),(276,278)]⟩,
  ⟨36, [(190,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨37, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨38, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266)]⟩,
  ⟨39, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨40, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨41, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨42, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨43, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨44, [(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨45, [(222,224),(224,226),(226,228)]⟩,
  ⟨54, [(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨55, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨56, [(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨57, [(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨58, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨59, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨60, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨61, [(228,230),(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨62, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨63, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨64, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨65, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨66, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨67, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨68, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨69, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨70, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨71, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨72, [(190,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨73, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨74, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨75, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨76, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨77, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨78, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨79, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨80, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨82, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨83, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨84, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨85, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨86, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨87, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨89, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨90, [(192,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨91, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨92, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨93, [(206,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨94, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨95, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨96, [(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨98, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨99, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨100, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨101, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨102, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨103, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨105, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨108, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨116, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨117, [(166,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨118, [(166,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨120, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨121, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨122, [(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨123, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(176,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨128, [(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨129, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨131, [(190,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨132, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨137, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268),(268,270)]⟩,
  ⟨138, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨143, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨144, [(228,230),(230,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258)]⟩,
  ⟨145, [(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨149, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨152, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨153, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨154, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨155, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨156, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨157, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨158, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨159, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨160, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨161, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨162, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨163, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨164, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨165, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨166, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨167, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨168, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨169, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨170, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨171, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨172, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨173, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨174, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨200, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨201, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨202, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨203, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨204, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨205, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨206, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨207, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨209, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨210, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨211, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨212, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨213, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨214, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨215, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨216, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨217, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨218, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨219, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨220, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨223, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨224, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨225, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨226, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨228, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨229, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨231, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨232, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨233, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨238, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨241, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨242, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨249, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨251, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218),(220,224),(224,228)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨253, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨255, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 52 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨2, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨5, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨15, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨17, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨18, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨19, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨20, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨23, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨25, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨28, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(182,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨32, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨36, [(190,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨37, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨38, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨39, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨40, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨41, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨42, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨43, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨44, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨45, [(222,224),(224,226)]⟩,
  ⟨53, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨54, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨55, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨56, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨57, [(240,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨58, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨59, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨60, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨61, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨62, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨66, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨67, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨68, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨69, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨70, [(190,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨71, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨72, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨73, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨74, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨75, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨76, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨77, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨78, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨79, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨80, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨82, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨83, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨84, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨85, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨86, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨87, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨89, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨90, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨91, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨92, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266)]⟩,
  ⟨93, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨94, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨95, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨96, [(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨97, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184)]⟩,
  ⟨98, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨99, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨100, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214)]⟩,
  ⟨101, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨102, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨103, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨105, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨108, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨109, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨111, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨113, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨114, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨116, [(166,168),(168,176),(176,192),(192,256)]⟩,
  ⟨117, [(166,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨118, [(168,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨119, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨120, [(170,172),(172,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨122, [(174,176),(176,192),(192,256),(256,264)]⟩,
  ⟨123, [(176,184),(184,192),(192,256),(256,264)]⟩,
  ⟨124, [(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨125, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨126, [(184,192),(192,256),(256,264),(264,266)]⟩,
  ⟨127, [(186,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨128, [(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨129, [(190,192),(192,256),(256,264),(264,266)]⟩,
  ⟨130, [(192,256),(256,264),(264,266)]⟩,
  ⟨131, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨132, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨133, [(200,208),(208,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨134, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨136, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨137, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨138, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨139, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨140, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨141, [(222,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254),(254,256)]⟩,
  ⟨142, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254)]⟩,
  ⟨143, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248)]⟩,
  ⟨149, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨152, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨154, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨155, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨156, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,240),(240,242)]⟩,
  ⟨157, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨158, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨159, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨160, [(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨161, [(164,166),(166,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨162, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨163, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨164, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨165, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨166, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨167, [(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨168, [(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨169, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨170, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨171, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨177, [(262,264),(264,266)]⟩,
  ⟨178, [(260,262),(262,264),(264,266)]⟩,
  ⟨179, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276)]⟩,
  ⟨180, [(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨181, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨182, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨183, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨184, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨185, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨186, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨187, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨188, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨189, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨190, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨191, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨192, [(260,262),(262,264),(264,266),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨193, [(262,264),(264,266),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨194, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨195, [(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨200, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨201, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨202, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨203, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨204, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨207, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨208, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨209, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨210, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨211, [(142,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨212, [(138,140),(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨215, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨216, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨217, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨218, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨219, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨224, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨225, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨226, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨242, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨250, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨251, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218),(220,224),(224,228)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨253, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(54,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 52 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨17, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨19, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨21, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨25, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨26, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨27, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨28, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨29, [(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨30, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨31, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨32, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨33, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨34, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨35, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨36, [(192,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨37, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨41, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨42, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨43, [(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨51, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨52, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨53, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨54, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨55, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨56, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨57, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨58, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨59, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨60, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨61, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨62, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨64, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨65, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨66, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨68, [(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨70, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨71, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨72, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨74, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨75, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨76, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨77, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨78, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨79, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨80, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨82, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨83, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨84, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨85, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨86, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨87, [(164,166),(166,168),(168,170),(170,172),(172,174),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(164,166),(166,168),(168,170),(170,172),(172,174),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨89, [(168,170),(170,172),(172,174),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(172,174),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨91, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨93, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨94, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨96, [(170,172),(172,174),(220,224),(224,228)]⟩,
  ⟨97, [(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨98, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨99, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(180,184),(184,188)]⟩,
  ⟨100, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨101, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨102, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨103, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨105, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨106, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨109, [(162,164),(164,168),(168,176),(176,184),(184,192),(192,224),(224,240)]⟩,
  ⟨110, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨113, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨115, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(168,172),(172,176),(176,192),(192,256)]⟩,
  ⟨117, [(168,170),(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨118, [(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨119, [(172,176),(176,192),(192,256)]⟩,
  ⟨120, [(172,174),(176,192),(192,256),(256,260)]⟩,
  ⟨121, [(176,192),(192,256),(256,260)]⟩,
  ⟨122, [(176,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨124, [(184,192),(192,256),(256,260)]⟩,
  ⟨125, [(184,192),(192,256),(256,260)]⟩,
  ⟨126, [(188,192),(192,256),(256,260)]⟩,
  ⟨127, [(192,256),(256,260)]⟩,
  ⟨128, [(192,256),(256,260)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨130, [(196,200),(200,208),(208,224),(224,256),(256,260)]⟩,
  ⟨131, [(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨132, [(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨133, [(204,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨134, [(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨135, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨136, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨137, [(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨138, [(220,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨139, [(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨140, [(228,232),(232,236)]⟩,
  ⟨149, [(220,224),(224,228)]⟩,
  ⟨150, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(192,196),(196,200),(200,208),(208,224),(224,232)]⟩,
  ⟨154, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨155, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨156, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨157, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨158, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨159, [(172,174),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨160, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨161, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨162, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨163, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨164, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨165, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨166, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨167, [(170,172),(172,174),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨168, [(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨170, [(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨171, [(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨172, [(248,252),(252,256),(256,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨173, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨174, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨175, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨176, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨177, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨178, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨179, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨180, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨181, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨182, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨183, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨184, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨185, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨186, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308)]⟩,
  ⟨187, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨188, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨189, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨190, [(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨191, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨192, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨193, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨194, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨195, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨196, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨197, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨198, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨199, [(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨200, [(216,220),(220,224),(224,228)]⟩,
  ⟨201, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨203, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(172,174),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨209, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨211, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨212, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨215, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨216, [(118,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨217, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨218, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨222, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨223, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨224, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨225, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨226, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨250, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨251, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨252, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨255, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 52 296 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨3, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨11, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨14, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨16, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨18, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨19, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨20, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨21, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨22, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨25, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨26, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨27, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨28, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨29, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨30, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨31, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨32, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨33, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨34, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨35, [(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨36, [(188,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨37, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨38, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨41, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨42, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨43, [(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(212,216),(216,224),(224,232)]⟩,
  ⟨49, [(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨50, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨51, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨52, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨53, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨54, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨55, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨56, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨57, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨58, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨59, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨60, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨61, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨64, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨65, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨66, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨67, [(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨68, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨69, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨70, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨71, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨72, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨73, [(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨74, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨75, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨77, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨78, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨79, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨80, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨81, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨83, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨84, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨85, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300)]⟩,
  ⟨86, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨87, [(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨88, [(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨89, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨91, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨93, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨94, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(216,224),(224,232),(232,236),(236,240),(240,244)]⟩,
  ⟨96, [(220,224),(224,228)]⟩,
  ⟨99, [(176,180),(180,184),(184,188)]⟩,
  ⟨100, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨101, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨102, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨103, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨105, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨106, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨107, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨109, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240)]⟩,
  ⟨110, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨111, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(176,184),(184,192),(192,256)]⟩,
  ⟨120, [(176,180),(180,184),(184,192),(192,256)]⟩,
  ⟨121, [(180,184),(184,192),(192,256)]⟩,
  ⟨122, [(180,184),(184,192),(192,256)]⟩,
  ⟨123, [(184,192),(192,256)]⟩,
  ⟨124, [(188,192),(192,256)]⟩,
  ⟨125, [(192,224),(224,256)]⟩,
  ⟨126, [(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨128, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨129, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨131, [(208,224),(224,240),(240,248)]⟩,
  ⟨132, [(208,224),(224,240),(240,248)]⟩,
  ⟨133, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨134, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨135, [(220,224),(224,232),(232,236),(236,240)]⟩,
  ⟨136, [(224,228),(228,232),(232,236)]⟩,
  ⟨149, [(220,224),(224,228)]⟩,
  ⟨150, [(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨154, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨155, [(188,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨156, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨157, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨158, [(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨159, [(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨160, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨161, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨162, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨163, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨164, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨165, [(184,188),(188,192),(192,196),(196,200),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨166, [(240,244),(244,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨167, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,276)]⟩,
  ⟨168, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨169, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨170, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨171, [(232,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨172, [(232,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨173, [(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨174, [(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨175, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨176, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨177, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨178, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨179, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨180, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨181, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨182, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨183, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨184, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨185, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨186, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨187, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨188, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨189, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨190, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨191, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨192, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨193, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨194, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨195, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨196, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨197, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨198, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨199, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨200, [(216,220),(220,224),(224,228),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨201, [(204,208),(208,216),(216,224),(224,232),(232,236),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨203, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨209, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨211, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨212, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨213, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨215, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨216, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨217, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨221, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨222, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨223, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨224, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨225, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨226, [(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨235, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(58,60),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨244, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨248, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨250, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨251, [(54,56),(56,58),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨252, [(56,58),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(56,58),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨254, [(56,58),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨255, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 52 312 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376)]⟩,
  ⟨1, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368)]⟩,
  ⟨2, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368)]⟩,
  ⟨3, [(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368)]⟩,
  ⟨4, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368)]⟩,
  ⟨5, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360)]⟩,
  ⟨6, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360)]⟩,
  ⟨7, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360)]⟩,
  ⟨8, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360)]⟩,
  ⟨9, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352)]⟩,
  ⟨10, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352)]⟩,
  ⟨11, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨12, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨13, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨14, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨15, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨16, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨17, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨18, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨19, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨20, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨21, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨22, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨25, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨26, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨27, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨28, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨29, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨30, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨31, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨32, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨33, [(184,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨34, [(184,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨35, [(184,188),(188,192),(192,256),(256,260)]⟩,
  ⟨36, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,256)]⟩,
  ⟨37, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨39, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨42, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨43, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(212,216),(216,224),(224,232)]⟩,
  ⟨48, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨49, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨50, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨51, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨52, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨53, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨54, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨55, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨56, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨57, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨58, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨59, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨61, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨64, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨65, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨66, [(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨67, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨68, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨69, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨70, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,340),(340,344)]⟩,
  ⟨71, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨72, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨73, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨74, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨75, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨77, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨78, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨79, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨80, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨81, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨83, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨84, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨85, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨86, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨87, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨88, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨89, [(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨91, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨93, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨94, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨96, [(220,224),(224,228)]⟩,
  ⟨99, [(176,180),(180,184),(184,188)]⟩,
  ⟨100, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨101, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨102, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨103, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨104, [(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨105, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨106, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨107, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨110, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨118, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨123, [(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨124, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨127, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨128, [(208,224),(224,240),(240,244)]⟩,
  ⟨129, [(212,216),(216,224),(224,240)]⟩,
  ⟨130, [(216,224),(224,232),(232,236)]⟩,
  ⟨131, [(220,224),(224,232)]⟩,
  ⟨149, [(220,224),(224,228)]⟩,
  ⟨150, [(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨152, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨154, [(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨155, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨156, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨157, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224),(224,228)]⟩,
  ⟨158, [(188,192),(192,196),(196,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨159, [(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨160, [(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(244,248),(248,252),(252,256)]⟩,
  ⟨161, [(188,192),(192,196),(196,200),(200,204),(204,208),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨162, [(232,236),(236,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨163, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨164, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276)]⟩,
  ⟨165, [(228,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨166, [(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨167, [(224,232),(232,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨168, [(224,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨169, [(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨170, [(220,224),(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨171, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296)]⟩,
  ⟨172, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨173, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨174, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨175, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨176, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨177, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨178, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,308),(308,312)]⟩,
  ⟨179, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨180, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨181, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨182, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨183, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨184, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨185, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨186, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨187, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨188, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨189, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨190, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨191, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨192, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨193, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨194, [(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨195, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨196, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨197, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨198, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨199, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨200, [(216,220),(220,224),(224,228),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨201, [(204,208),(208,216),(216,224),(224,232),(232,236),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨203, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(308,312)]⟩,
  ⟨204, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨209, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨210, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨211, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨212, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨213, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨214, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨215, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨216, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨220, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨221, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨222, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨223, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨224, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨225, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨226, [(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨230, [(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨235, [(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨238, [(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨239, [(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨241, [(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨244, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨246, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨248, [(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨250, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨251, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨252, [(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨254, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨255, [(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 52 328 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394),(394,396)]⟩,
  ⟨1, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392),(392,394)]⟩,
  ⟨2, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392),(392,394)]⟩,
  ⟨3, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390),(390,392)]⟩,
  ⟨4, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388),(388,390)]⟩,
  ⟨5, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388),(388,390)]⟩,
  ⟨6, [(172,173),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,386),(386,388)]⟩,
  ⟨7, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384),(384,386)]⟩,
  ⟨8, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382),(382,384)]⟩,
  ⟨9, [(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨10, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨11, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨12, [(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨13, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨14, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨15, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨16, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨17, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨18, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨19, [(165,166),(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨20, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨21, [(167,168),(168,169),(169,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346)]⟩,
  ⟨22, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨23, [(170,171),(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨24, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨25, [(172,173),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨26, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨27, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨28, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨29, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨30, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨31, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨32, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨33, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨34, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨35, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨36, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨37, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨38, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨39, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨40, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨41, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨42, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨43, [(206,208),(208,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨44, [(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨45, [(222,224),(224,226),(226,228)]⟩,
  ⟨54, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨55, [(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨56, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨57, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨58, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326)]⟩,
  ⟨59, [(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨60, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨61, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨62, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨63, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨64, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨65, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨66, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨67, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨68, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨69, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨70, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨71, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨72, [(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨73, [(188,190),(190,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨74, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨75, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨76, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨77, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨78, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨79, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨80, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨81, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨82, [(172,173),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨83, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨84, [(171,172),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨85, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨86, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨87, [(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨88, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨89, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨90, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨91, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨92, [(204,206),(206,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨93, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨94, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨95, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨96, [(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨97, [(170,171),(171,172)]⟩,
  ⟨98, [(168,169),(169,170),(170,171),(171,172)]⟩,
  ⟨99, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨100, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨101, [(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨102, [(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218),(218,220)]⟩,
  ⟨103, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨104, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨106, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨107, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨108, [(163,164),(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨109, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨110, [(164,165),(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨111, [(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(165,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨113, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨115, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(167,168),(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨117, [(168,170),(170,172),(172,176),(176,192),(192,256)]⟩,
  ⟨118, [(169,170),(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨119, [(170,172),(172,176),(176,192),(192,256),(256,258)]⟩,
  ⟨120, [(171,172),(172,176),(176,192),(192,256),(256,260)]⟩,
  ⟨121, [(174,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨122, [(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨123, [(178,180),(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨125, [(182,184),(184,192),(192,256),(256,264)]⟩,
  ⟨126, [(184,192),(192,256),(256,264)]⟩,
  ⟨127, [(186,188),(188,192),(192,256),(256,264)]⟩,
  ⟨128, [(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨129, [(190,192),(192,256),(256,264),(264,266)]⟩,
  ⟨130, [(192,256),(256,264),(264,266)]⟩,
  ⟨131, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨132, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨133, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,266)]⟩,
  ⟨134, [(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨136, [(206,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨137, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨138, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨139, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨140, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨142, [(222,224),(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨143, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256)]⟩,
  ⟨144, [(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250)]⟩,
  ⟨149, [(212,214),(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨152, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨153, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨154, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨155, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨156, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨157, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨158, [(166,167),(167,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨159, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨160, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨161, [(159,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨162, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨163, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨164, [(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨165, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨166, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨167, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨168, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨169, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨170, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,218)]⟩,
  ⟨171, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214)]⟩,
  ⟨172, [(157,158),(158,159),(159,160),(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,206),(206,208)]⟩,
  ⟨173, [(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨174, [(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨200, [(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨201, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨202, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨203, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨204, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨205, [(171,172),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨207, [(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨208, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨209, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨210, [(146,147),(147,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨211, [(141,142),(142,143),(143,144),(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨212, [(136,137),(137,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨213, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨214, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨215, [(122,123),(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨216, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨217, [(113,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨218, [(108,109),(109,110),(110,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨219, [(104,105),(105,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨220, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨221, [(96,97),(97,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨222, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨223, [(89,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨224, [(85,86),(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨225, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨226, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨227, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨228, [(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨229, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨230, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨231, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨232, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨233, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨234, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨235, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨236, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨237, [(55,56),(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨238, [(53,54),(54,55),(55,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨239, [(52,53),(53,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨241, [(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨242, [(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨243, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨249, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨250, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨251, [(46,47),(47,48),(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218),(220,224),(224,228)]⟩,
  ⟨252, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨253, [(47,48),(48,49),(49,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(48,49),(49,50),(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨255, [(49,50),(50,51),(51,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 52 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,368),(368,376),(376,384),(384,388),(388,392)]⟩,
  ⟨1, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨2, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨3, [(182,184),(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨4, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨5, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨6, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨8, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨10, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨11, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨12, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨13, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨15, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨16, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨17, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨18, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨19, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨20, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨23, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨28, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨29, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨31, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292)]⟩,
  ⟨32, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨33, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨34, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨35, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨36, [(188,190),(190,192),(192,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨37, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨38, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨39, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨40, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨41, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨42, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨43, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨44, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨45, [(222,224),(224,226)]⟩,
  ⟨52, [(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨53, [(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨54, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨55, [(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨56, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨57, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨58, [(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨59, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨60, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨61, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨64, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨66, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨67, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨68, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨69, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨70, [(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨71, [(190,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨72, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨73, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨74, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨75, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨76, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨77, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨78, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨79, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨80, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨83, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨84, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨85, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨86, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨87, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨88, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨89, [(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨91, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨92, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨93, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨94, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨95, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨96, [(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨98, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨99, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨100, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨101, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨102, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨103, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨104, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨106, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨107, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨109, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨110, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨111, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨112, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨113, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨114, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨115, [(168,170),(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨116, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨118, [(172,176),(176,192),(192,256)]⟩,
  ⟨119, [(172,174),(174,176),(176,192),(192,256),(256,258)]⟩,
  ⟨120, [(174,176),(176,192),(192,256),(256,258)]⟩,
  ⟨121, [(176,184),(184,192),(192,256),(256,260)]⟩,
  ⟨122, [(178,180),(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,260)]⟩,
  ⟨124, [(182,184),(184,192),(192,256),(256,260)]⟩,
  ⟨125, [(184,186),(186,188),(188,192),(192,256),(256,260)]⟩,
  ⟨126, [(188,192),(192,256),(256,260)]⟩,
  ⟨127, [(190,192),(192,256),(256,260)]⟩,
  ⟨128, [(192,256),(256,260),(260,262)]⟩,
  ⟨129, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨130, [(196,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨131, [(198,200),(200,208),(208,224),(224,256),(256,260),(260,262)]⟩,
  ⟨132, [(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨133, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨134, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨135, [(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨136, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨137, [(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨138, [(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨139, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254)]⟩,
  ⟨140, [(222,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨141, [(226,228),(228,232),(232,236),(236,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨142, [(232,234),(234,236),(236,238),(238,240),(240,242),(242,244)]⟩,
  ⟨149, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨152, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨154, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨155, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨156, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨157, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨158, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨159, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨160, [(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨161, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨163, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨164, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨165, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨166, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨167, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨168, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨169, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨170, [(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,196),(196,200),(200,204),(204,206)]⟩,
  ⟨171, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨176, [(270,272)]⟩,
  ⟨177, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278)]⟩,
  ⟨178, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282)]⟩,
  ⟨179, [(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286)]⟩,
  ⟨180, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨181, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨182, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨183, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨184, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨185, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨186, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨187, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨188, [(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨189, [(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨190, [(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨191, [(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨192, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304)]⟩,
  ⟨193, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨194, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨195, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨196, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨197, [(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨198, [(290,292),(292,294),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨199, [(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨200, [(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨201, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨202, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨203, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨204, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨205, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨207, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨208, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,258),(258,260)]⟩,
  ⟨209, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨210, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨211, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨212, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨213, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨214, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨215, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨216, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨217, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨218, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨219, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨220, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨221, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨222, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨223, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨224, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨225, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨226, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨227, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨228, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨229, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩,
  ⟨230, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨231, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨232, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨233, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨236, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨237, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨238, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨239, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨241, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨242, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨243, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨245, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨249, [(48,50),(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨250, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨251, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218),(222,224),(224,228)]⟩,
  ⟨252, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨253, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨254, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 52 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(188,190),(190,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨2, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨3, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨5, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨7, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨11, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨15, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨21, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨24, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨25, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨28, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨29, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨31, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨32, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨33, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨34, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨36, [(186,188),(188,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨37, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨38, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨39, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨40, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨41, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨42, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨43, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨44, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨45, [(220,222),(222,224),(224,226)]⟩,
  ⟨51, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨52, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨53, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨54, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨55, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨56, [(238,240),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨57, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨58, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨59, [(224,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨60, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨61, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨62, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨63, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨65, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨66, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨68, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨69, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨70, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨71, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨72, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨74, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨75, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨77, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨78, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨79, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨80, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨81, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨83, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨84, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨85, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨86, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨87, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨88, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨89, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨91, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨92, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨93, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨94, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨96, [(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨98, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨99, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨100, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨101, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨102, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨103, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨104, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨106, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨107, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨108, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨109, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨110, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨111, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,242)]⟩,
  ⟨112, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨113, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨114, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨115, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨116, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨117, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨118, [(174,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨119, [(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(176,178),(178,180),(180,184),(184,192),(192,256)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,256)]⟩,
  ⟨122, [(180,184),(184,192),(192,256)]⟩,
  ⟨123, [(184,192),(192,256)]⟩,
  ⟨124, [(186,188),(188,192),(192,256)]⟩,
  ⟨125, [(188,192),(192,224),(224,256)]⟩,
  ⟨126, [(192,224),(224,256)]⟩,
  ⟨127, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨129, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨130, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨131, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨132, [(206,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨133, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨134, [(212,216),(216,224),(224,240),(240,248),(248,250)]⟩,
  ⟨135, [(214,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨136, [(218,220),(220,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨137, [(222,224),(224,232),(232,236),(236,240),(240,244),(244,246)]⟩,
  ⟨138, [(226,228),(228,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨149, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨152, [(194,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨153, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨154, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨155, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨156, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨157, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,236)]⟩,
  ⟨158, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨159, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨160, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨161, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨162, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨163, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,226)]⟩,
  ⟨164, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨165, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨166, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨167, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨168, [(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202)]⟩,
  ⟨169, [(256,260),(260,264),(264,268)]⟩,
  ⟨170, [(248,250),(252,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨171, [(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨172, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨173, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨174, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨175, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨176, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292)]⟩,
  ⟨177, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨178, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨179, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨180, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨181, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨182, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨183, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨184, [(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨185, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨186, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨187, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨188, [(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨189, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨190, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨191, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨192, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨193, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨194, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨195, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨196, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨197, [(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨200, [(212,214),(214,216),(216,224),(224,232)]⟩,
  ⟨201, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨202, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨203, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨204, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨209, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨211, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨212, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(130,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨215, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨216, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨217, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨218, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨219, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨224, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨225, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨226, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨229, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨244, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨247, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨248, [(50,52),(52,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨249, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨250, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨251, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(222,224),(224,226),(226,228)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨253, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨254, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨255, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 52 296 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨14, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨16, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨18, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨19, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨20, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨21, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨22, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨23, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨24, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨25, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨27, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨28, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨29, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨30, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨31, [(184,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨32, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨33, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨34, [(184,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨35, [(184,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨36, [(188,192),(192,256),(256,260)]⟩,
  ⟨37, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨42, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨43, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨49, [(292,296),(296,300),(300,304)]⟩,
  ⟨50, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨51, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨52, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨53, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨54, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332)]⟩,
  ⟨55, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨56, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨57, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨58, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨59, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨60, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨61, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨64, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨65, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨66, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨67, [(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨68, [(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨69, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨70, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨71, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨72, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨73, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨74, [(174,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨75, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨76, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨77, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨78, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨79, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨80, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨81, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨83, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨84, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨85, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300)]⟩,
  ⟨86, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨87, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨88, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨89, [(170,172),(172,174),(174,176),(176,178),(178,180),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(176,178),(178,180),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨91, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨93, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨94, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨96, [(220,224),(224,228)]⟩,
  ⟨97, [(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨98, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨99, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨100, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨101, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨102, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220)]⟩,
  ⟨103, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨104, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨106, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨107, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨108, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨111, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨114, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨115, [(172,174),(174,176),(176,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨116, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨117, [(176,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨118, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248)]⟩,
  ⟨119, [(180,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨120, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨121, [(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨122, [(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨123, [(188,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨124, [(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨125, [(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨126, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨127, [(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨128, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨129, [(208,224),(224,240),(240,244)]⟩,
  ⟨130, [(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨131, [(212,216),(216,224),(224,240)]⟩,
  ⟨132, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨133, [(220,224),(224,232),(232,236)]⟩,
  ⟨149, [(220,224),(224,228)]⟩,
  ⟨150, [(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨154, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨155, [(188,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨156, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨157, [(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨158, [(176,178),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨159, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨160, [(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨161, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨162, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨163, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,216),(248,252),(252,256),(256,260)]⟩,
  ⟨164, [(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,204),(204,208),(244,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨165, [(176,178),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(240,244),(244,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨166, [(240,244),(244,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨167, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨168, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨169, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨170, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288)]⟩,
  ⟨171, [(232,236),(236,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨172, [(232,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨173, [(232,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨174, [(232,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨175, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨176, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨177, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨178, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨179, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨180, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨181, [(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨182, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨183, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨184, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨185, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨186, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨187, [(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨188, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨189, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨190, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨191, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨192, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨193, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨194, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨195, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨196, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨197, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨198, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨199, [(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨200, [(216,224),(224,232),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨201, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨203, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(176,178),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨207, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨209, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨211, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨212, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨215, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨216, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨217, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨218, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨223, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨224, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨225, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨226, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨229, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨232, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨238, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨239, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨246, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨248, [(50,52),(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨250, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,212),(212,216)]⟩,
  ⟨251, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨252, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨254, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨255, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 52 312 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨11, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨13, [(184,188),(188,192),(192,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨14, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨15, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨16, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨17, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨18, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨19, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨20, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨21, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨22, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨25, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨26, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨27, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨28, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨29, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨30, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨31, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨32, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨33, [(180,184),(184,192),(192,256),(256,264)]⟩,
  ⟨34, [(184,192),(192,256),(256,260),(260,264)]⟩,
  ⟨35, [(184,188),(188,192),(192,256),(256,260)]⟩,
  ⟨36, [(184,188),(188,192),(192,208),(208,224),(224,256),(256,260)]⟩,
  ⟨37, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨38, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨42, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨43, [(204,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(212,216),(216,224),(224,232)]⟩,
  ⟨48, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨49, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨50, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨51, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨52, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨53, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨54, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨55, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨56, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨57, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨58, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨59, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨63, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨64, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨65, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨66, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨67, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨68, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨69, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨70, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨71, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨72, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨73, [(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨74, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨75, [(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨76, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨77, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨78, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨79, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨80, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨81, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨82, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨83, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨84, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨85, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨86, [(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨87, [(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨88, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨89, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨90, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨91, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨93, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨94, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨96, [(220,224),(224,228)]⟩,
  ⟨100, [(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨101, [(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨102, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨103, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨104, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨105, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨106, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨107, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨108, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨109, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨110, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨111, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨112, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨113, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨114, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨115, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨116, [(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨117, [(180,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨118, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨119, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨120, [(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨121, [(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨122, [(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨123, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨124, [(200,208),(208,224),(224,240)]⟩,
  ⟨125, [(204,208),(208,224),(224,240)]⟩,
  ⟨126, [(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨127, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨128, [(220,224),(224,228),(228,232)]⟩,
  ⟨149, [(220,224),(224,228)]⟩,
  ⟨150, [(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨152, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨153, [(196,200),(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨154, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨155, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨156, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨157, [(188,192),(192,200),(200,208),(208,216),(216,220),(220,224),(224,228)]⟩,
  ⟨158, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨159, [(184,188),(188,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨160, [(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨161, [(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(236,240),(240,244),(244,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨162, [(188,192),(192,196),(196,200),(232,236),(236,240),(240,248),(248,256),(256,264),(264,268),(268,272)]⟩,
  ⟨163, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨164, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,276)]⟩,
  ⟨165, [(228,232),(232,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨166, [(224,232),(232,240),(240,256),(256,264),(264,272),(272,280),(280,284)]⟩,
  ⟨167, [(224,232),(232,240),(240,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨168, [(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨169, [(224,240),(240,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨170, [(224,240),(240,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨171, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨172, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨173, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨174, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨175, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨176, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨177, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨178, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,312)]⟩,
  ⟨179, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨180, [(224,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨181, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨182, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨183, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨184, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨185, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨186, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨187, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨188, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨189, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨190, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨191, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨192, [(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨193, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨194, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨195, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨196, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨197, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨198, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨199, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨200, [(216,224),(224,232),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨201, [(204,208),(208,216),(216,224),(224,232),(232,236),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨202, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨203, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨207, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨209, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨210, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨211, [(140,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨212, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨213, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨215, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨216, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨217, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨222, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨223, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨224, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨225, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨226, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨229, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨232, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨234, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨236, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨238, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨239, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨241, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨242, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨244, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨246, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨248, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(52,54),(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,228)]⟩,
  ⟨250, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨251, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨255, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 52 328 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : f ≤ ((86016:ℝ)/65536)
  · have hL0 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hf.1,hcut0⟩
    by_cases hcut1 : β ≤ ((288:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((288:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : β ≤ ((272:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((272:ℝ)*(Real.pi/512)) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 52| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 264| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL0.1,hL0.2]
        exact witness_of_grouped_bands 52 264 4 8 81920 86016 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : β ∈ Icc ((272:ℝ)*(Real.pi/512)) ((288:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 52| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL0.1,hL0.2]
        exact witness_of_grouped_bands 52 280 4 8 81920 86016 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : β ∈ Icc ((288:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : β ≤ ((304:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((288:ℝ)*(Real.pi/512)) ((304:ℝ)*(Real.pi/512)) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 52| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 296| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL0.1,hL0.2]
        exact witness_of_grouped_bands 52 296 4 8 81920 86016 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : β ∈ Icc ((304:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : β ≤ ((320:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((304:ℝ)*(Real.pi/512)) ((320:ℝ)*(Real.pi/512)) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 52| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 312| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL0.1,hL0.2]
          exact witness_of_grouped_bands 52 312 4 8 81920 86016 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
        · have hR3 : β ∈ Icc ((320:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 52| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 328| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL0.1,hL0.2]
          exact witness_of_grouped_bands 52 328 4 8 81920 86016 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
  · have hR0 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut0).le,hf.2⟩
    by_cases hcut1 : β ≤ ((288:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((288:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : β ≤ ((272:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((272:ℝ)*(Real.pi/512)) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 52| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 264| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR0.1,hR0.2]
        exact witness_of_grouped_bands 52 264 4 8 86016 90112 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
      · have hR2 : β ∈ Icc ((272:ℝ)*(Real.pi/512)) ((288:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have A : |α-angle 52| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR0.1,hR0.2]
        exact witness_of_grouped_bands 52 280 4 8 86016 90112 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
    · have hR1 : β ∈ Icc ((288:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : β ≤ ((304:ℝ)*(Real.pi/512))
      · have hL2 : β ∈ Icc ((288:ℝ)*(Real.pi/512)) ((304:ℝ)*(Real.pi/512)) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 52| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 296| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR0.1,hR0.2]
        exact witness_of_grouped_bands 52 296 4 8 86016 90112 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
      · have hR2 : β ∈ Icc ((304:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : β ≤ ((320:ℝ)*(Real.pi/512))
        · have hL3 : β ∈ Icc ((304:ℝ)*(Real.pi/512)) ((320:ℝ)*(Real.pi/512)) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 52| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 312| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR0.1,hR0.2]
          exact witness_of_grouped_bands 52 312 4 8 86016 90112 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
        · have hR3 : β ∈ Icc ((320:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 52| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 328| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR0.1,hR0.2]
          exact witness_of_grouped_bands 52 328 4 8 86016 90112 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
