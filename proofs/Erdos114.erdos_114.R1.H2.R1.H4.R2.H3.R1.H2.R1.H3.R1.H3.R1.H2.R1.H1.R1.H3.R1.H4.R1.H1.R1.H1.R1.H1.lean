import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
  ⟨0, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨1, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨2, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨3, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨4, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨5, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨6, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨7, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨8, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨9, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨10, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨11, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨12, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨13, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨14, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨15, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨16, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨17, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨18, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨19, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨20, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨21, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨22, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨23, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨24, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨25, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨26, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨27, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨28, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨29, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(224,228)]⟩,
  ⟨32, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨33, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨34, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨35, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨36, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨37, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨38, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨39, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨40, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨41, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨42, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨43, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨44, [(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨45, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨46, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨47, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨48, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨49, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨50, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨51, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨52, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨53, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨54, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨55, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨56, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨57, [(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨58, [(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨59, [(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨60, [(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨61, [(152,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨62, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨63, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨64, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨65, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨66, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨67, [(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨68, [(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨69, [(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨70, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨71, [(212,216),(216,224),(224,232)]⟩,
  ⟨72, [(216,224),(224,232)]⟩,
  ⟨73, [(216,224),(224,232)]⟩,
  ⟨74, [(216,224),(224,232)]⟩,
  ⟨75, [(216,224),(224,232)]⟩,
  ⟨76, [(216,224),(224,232)]⟩,
  ⟨77, [(216,224),(224,232)]⟩,
  ⟨78, [(216,224),(224,232)]⟩,
  ⟨79, [(216,224),(224,232)]⟩,
  ⟨80, [(220,224),(224,228)]⟩,
  ⟨81, [(220,224),(224,228)]⟩,
  ⟨95, [(192,196),(196,200),(200,204),(204,208),(208,216),(216,220),(220,224)]⟩,
  ⟨96, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨97, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨98, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨99, [(172,176),(176,184),(184,192),(192,224),(224,240)]⟩,
  ⟨100, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨105, [(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨106, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨107, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨108, [(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨109, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨110, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨111, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨121, [(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨122, [(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨124, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨126, [(188,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨127, [(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨128, [(192,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨131, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨134, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨136, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨137, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨140, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨141, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨142, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨143, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨144, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨145, [(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨146, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨147, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨148, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨149, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨150, [(160,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨151, [(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨152, [(156,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨153, [(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨154, [(152,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨155, [(148,152),(152,160),(160,192),(192,256),(256,288)]⟩,
  ⟨156, [(148,152),(152,160),(160,192),(192,256),(256,288)]⟩,
  ⟨157, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288)]⟩,
  ⟨158, [(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨159, [(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨160, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨161, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨162, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨163, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨164, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨165, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨166, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨167, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨168, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨169, [(136,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨170, [(136,140),(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨171, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨172, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨173, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨174, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨175, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨176, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨177, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨178, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨179, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨180, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨181, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨182, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨183, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨188, [(220,224),(224,228),(228,232)]⟩,
  ⟨189, [(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨191, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨192, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨193, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨194, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨195, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨196, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨197, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨198, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨200, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨203, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨206, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨207, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨208, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨209, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨210, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨211, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨212, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨213, [(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨214, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨215, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨216, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨217, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨218, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨219, [(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨220, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨221, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨222, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨223, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨224, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨225, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨226, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨227, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨232, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨233, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨236, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨238, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨239, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(216,224),(224,232)]⟩,
  ⟨240, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨241, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256)]⟩,
  ⟨246, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256)]⟩,
  ⟨247, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨248, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨249, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨250, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨251, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨252, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨253, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨254, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨255, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 184 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨1, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨2, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨3, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨4, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨5, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨6, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨7, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨8, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨9, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨10, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨11, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨12, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨13, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨14, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨15, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨16, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨17, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨18, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨19, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨20, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨21, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨22, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨23, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨24, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨25, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨26, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨27, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨28, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨29, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨30, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(224,228)]⟩,
  ⟨32, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨33, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨34, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212)]⟩,
  ⟨35, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨36, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨37, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨38, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨39, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨40, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨41, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨42, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨43, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨44, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨45, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨46, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨47, [(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨48, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨49, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨50, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨51, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨52, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨53, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨54, [(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨55, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨56, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨57, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨58, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨59, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨60, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,256)]⟩,
  ⟨61, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨62, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨63, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨64, [(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨65, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨66, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨67, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨68, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨69, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨70, [(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨71, [(204,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨72, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨73, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨74, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨75, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨76, [(216,224),(224,232),(232,236)]⟩,
  ⟨77, [(216,224),(224,232)]⟩,
  ⟨78, [(216,224),(224,232)]⟩,
  ⟨79, [(216,224),(224,232)]⟩,
  ⟨80, [(216,224),(224,232)]⟩,
  ⟨81, [(220,224),(224,228)]⟩,
  ⟨82, [(220,224),(224,228)]⟩,
  ⟨97, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨98, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨99, [(180,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨100, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨101, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨102, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨103, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨104, [(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨105, [(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨107, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨110, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨112, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨114, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨115, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨120, [(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨121, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨124, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨126, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨127, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨130, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨131, [(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨134, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨136, [(220,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨137, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨140, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨141, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨142, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨143, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨144, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨145, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨146, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨147, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨148, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨149, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨150, [(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨151, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨152, [(156,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨153, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨154, [(152,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨155, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨156, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨157, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨158, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨159, [(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨160, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨161, [(140,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨162, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨163, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨164, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨165, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨166, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨167, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨168, [(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨169, [(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨170, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨171, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨172, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨173, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨174, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨175, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨176, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨177, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨178, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨179, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨180, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨181, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨188, [(220,224),(224,228),(228,232)]⟩,
  ⟨189, [(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨191, [(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨192, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨193, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨194, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨195, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨196, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨197, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨198, [(208,224),(224,240),(240,244)]⟩,
  ⟨199, [(208,224),(224,240),(240,244)]⟩,
  ⟨200, [(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(208,224),(224,240)]⟩,
  ⟨202, [(208,224),(224,240)]⟩,
  ⟨203, [(208,224),(224,240)]⟩,
  ⟨204, [(208,224),(224,240)]⟩,
  ⟨205, [(208,224),(224,240)]⟩,
  ⟨206, [(208,224),(224,240)]⟩,
  ⟨207, [(208,224),(224,240)]⟩,
  ⟨208, [(208,224),(224,240)]⟩,
  ⟨209, [(212,216),(216,224),(224,240)]⟩,
  ⟨210, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨211, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨212, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨213, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨214, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨215, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨216, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨217, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨218, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨219, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨220, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨221, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨222, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨223, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨224, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨225, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨226, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨232, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨233, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨234, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨236, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨238, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(220,224),(224,232)]⟩,
  ⟨240, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨241, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨246, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨247, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨250, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨251, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨252, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨255, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 184 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨1, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨2, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨3, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨4, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨5, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨6, [(132,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨8, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨9, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨10, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨11, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨12, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨13, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨14, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨15, [(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨16, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨17, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨18, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨19, [(100,102),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨20, [(100,102),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨21, [(98,100),(100,102),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨22, [(96,98),(98,100),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨23, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,272)]⟩,
  ⟨24, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨25, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,256),(256,264)]⟩,
  ⟨26, [(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨27, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨28, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨29, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨30, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(220,224),(224,228)]⟩,
  ⟨32, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192)]⟩,
  ⟨33, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨34, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨35, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨36, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨37, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨38, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨39, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨40, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨41, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨42, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨43, [(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨44, [(98,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨45, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨46, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨47, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨48, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨49, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨50, [(112,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨51, [(112,116),(116,120),(120,128),(128,160),(160,192),(192,256)]⟩,
  ⟨52, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨53, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨54, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨55, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨56, [(124,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨57, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨58, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨59, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨60, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨61, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨62, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨63, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨64, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨65, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨66, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨67, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨68, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨69, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨70, [(192,196),(196,200),(200,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨71, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨72, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨73, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨74, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨75, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨76, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨77, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨78, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨79, [(216,224),(224,232)]⟩,
  ⟨80, [(216,224),(224,232)]⟩,
  ⟨81, [(216,224),(224,228),(228,232)]⟩,
  ⟨82, [(220,224),(224,228)]⟩,
  ⟨99, [(200,204),(204,208),(208,212)]⟩,
  ⟨100, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨101, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨102, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨103, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨105, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨106, [(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨107, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨108, [(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(168,176),(176,192),(192,256)]⟩,
  ⟨110, [(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨115, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨116, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨118, [(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨119, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨120, [(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨123, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨124, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨125, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨126, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨127, [(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨130, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨131, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨133, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨134, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨136, [(220,224),(224,228),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨137, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨140, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨141, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨142, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨143, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨144, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨145, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨146, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨147, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨148, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨149, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨150, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨151, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨152, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨153, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨154, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨155, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨156, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨157, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨158, [(144,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨159, [(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨160, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨161, [(140,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨162, [(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨163, [(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨164, [(140,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨165, [(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨166, [(140,144),(144,160),(160,192),(192,256)]⟩,
  ⟨167, [(140,144),(144,152),(152,160),(160,192),(192,256)]⟩,
  ⟨168, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨169, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨170, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨171, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨172, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨173, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨174, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨175, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨176, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨177, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨178, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨179, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨180, [(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨187, [(220,224)]⟩,
  ⟨188, [(216,224),(224,232)]⟩,
  ⟨189, [(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨191, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨192, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨193, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨195, [(208,224),(224,240),(240,248)]⟩,
  ⟨196, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨198, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨199, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨200, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨201, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(204,208),(208,224),(224,240)]⟩,
  ⟨205, [(208,224),(224,240)]⟩,
  ⟨206, [(208,224),(224,240)]⟩,
  ⟨207, [(208,224),(224,240)]⟩,
  ⟨208, [(208,224),(224,240)]⟩,
  ⟨209, [(208,224),(224,240)]⟩,
  ⟨210, [(172,176),(176,180),(180,184),(204,208),(208,224),(224,240)]⟩,
  ⟨211, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨212, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨213, [(140,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨214, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨215, [(132,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨216, [(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨217, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨218, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨219, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨220, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨221, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨222, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨223, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨224, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨225, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨226, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(98,100),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨229, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨230, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨231, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨232, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨233, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨234, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨235, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨236, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨237, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨238, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨239, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(220,224),(224,232)]⟩,
  ⟨240, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨241, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨244, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨246, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨247, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨248, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨249, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨250, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨251, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨252, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(98,100),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨254, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨255, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 184 16 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨1, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨2, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨3, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨4, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨5, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨6, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨7, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨8, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨9, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨10, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨11, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨12, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨13, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨14, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨15, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨16, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨17, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨18, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨19, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨20, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨21, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨22, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨23, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨24, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨25, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨26, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨27, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨29, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨30, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(224,228)]⟩,
  ⟨32, [(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨33, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨34, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨35, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨36, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨37, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨38, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨39, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨40, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨41, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨42, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨43, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨44, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨45, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨46, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨47, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨48, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨49, [(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨50, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨51, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨52, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨53, [(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨54, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨55, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨56, [(144,152),(152,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨57, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨58, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨59, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨60, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨61, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨62, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨63, [(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨64, [(220,224),(224,228)]⟩,
  ⟨65, [(216,224),(224,232)]⟩,
  ⟨66, [(216,224),(224,232)]⟩,
  ⟨67, [(216,224),(224,232)]⟩,
  ⟨68, [(216,224),(224,232)]⟩,
  ⟨69, [(216,224),(224,232)]⟩,
  ⟨70, [(216,224),(224,232)]⟩,
  ⟨71, [(216,224),(224,232)]⟩,
  ⟨72, [(216,224),(224,232)]⟩,
  ⟨73, [(216,224),(224,232)]⟩,
  ⟨74, [(216,224),(224,232)]⟩,
  ⟨75, [(216,224),(224,232)]⟩,
  ⟨76, [(216,224),(224,232)]⟩,
  ⟨77, [(216,224),(224,232),(232,236)]⟩,
  ⟨78, [(216,224),(224,232),(232,236)]⟩,
  ⟨79, [(216,224),(224,232)]⟩,
  ⟨80, [(220,224),(224,228),(228,232)]⟩,
  ⟨81, [(220,224),(224,228)]⟩,
  ⟨90, [(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨91, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨93, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨98, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨101, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨102, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨103, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨104, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨105, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨106, [(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨108, [(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨109, [(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨110, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨112, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨113, [(156,160),(160,192),(192,256),(256,288)]⟩,
  ⟨114, [(160,192),(192,256),(256,288)]⟩,
  ⟨115, [(160,176),(176,192),(192,256),(256,288)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,288)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,288)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨122, [(176,192),(192,256),(256,288),(288,296)]⟩,
  ⟨123, [(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨126, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨127, [(188,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨128, [(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨131, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨134, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨136, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨137, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨141, [(192,224),(224,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨142, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296)]⟩,
  ⟨143, [(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨144, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨145, [(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨146, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨147, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨148, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨149, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨150, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨151, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨152, [(160,176),(176,192),(192,256),(256,272),(272,288)]⟩,
  ⟨153, [(156,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨154, [(156,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨155, [(152,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨156, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨157, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨158, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨159, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨160, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨161, [(144,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨162, [(144,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨163, [(144,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨164, [(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨165, [(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨166, [(144,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨167, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨168, [(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨169, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨170, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨171, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨172, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨173, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨174, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨175, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨176, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨177, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨178, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨179, [(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨188, [(220,224),(224,228)]⟩,
  ⟨189, [(216,224),(224,228),(228,232)]⟩,
  ⟨190, [(216,224),(224,232)]⟩,
  ⟨191, [(216,224),(224,232)]⟩,
  ⟨192, [(216,224),(224,232)]⟩,
  ⟨193, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨194, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨195, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨196, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨197, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨198, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨200, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨203, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨204, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨205, [(196,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨206, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨207, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨208, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨209, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨210, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨211, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨212, [(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨213, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨214, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨215, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨216, [(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨217, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨218, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256)]⟩,
  ⟨219, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨220, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨221, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨222, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨223, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨224, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨225, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨226, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨228, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨229, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨230, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨231, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨235, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨236, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨237, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨238, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨239, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨240, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨241, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨243, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨245, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨246, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨247, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨248, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨249, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨250, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨251, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨252, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨253, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨254, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288)]⟩,
  ⟨255, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 184 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨1, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨2, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨3, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨4, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨5, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨6, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨7, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨8, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨9, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨10, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨11, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨12, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨13, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨14, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨15, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨16, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨17, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨18, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨19, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨20, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨21, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨22, [(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨23, [(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨24, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨25, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨26, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨27, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨29, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨30, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(224,228)]⟩,
  ⟨32, [(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196)]⟩,
  ⟨33, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨34, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨35, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨36, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨37, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨38, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨39, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨40, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨41, [(108,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨42, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨43, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨44, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨45, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨46, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨47, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨48, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨49, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨50, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨51, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨52, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨53, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨54, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨55, [(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨56, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨57, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨58, [(144,148),(148,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨59, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨60, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨61, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨62, [(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨63, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨64, [(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨65, [(216,224),(224,232)]⟩,
  ⟨66, [(216,224),(224,232)]⟩,
  ⟨67, [(216,224),(224,232),(232,236)]⟩,
  ⟨68, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨69, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨70, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨71, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨72, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨73, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨74, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨75, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨76, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨77, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨78, [(216,224),(224,232),(232,236)]⟩,
  ⟨79, [(216,224),(224,232),(232,236)]⟩,
  ⟨80, [(216,224),(224,232)]⟩,
  ⟨81, [(220,224),(224,228),(228,232)]⟩,
  ⟨82, [(220,224),(224,228)]⟩,
  ⟨92, [(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨93, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨94, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨95, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨103, [(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨105, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨106, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨107, [(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨108, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨109, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨110, [(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨112, [(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨113, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨114, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨118, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨122, [(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨126, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨127, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨128, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨131, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨134, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨136, [(220,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨137, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨140, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨141, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨142, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨143, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨144, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨145, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨146, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨147, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨148, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨149, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨150, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨151, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨152, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨153, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨154, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨155, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨156, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨157, [(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨158, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨159, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨160, [(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨161, [(144,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨162, [(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨163, [(144,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨164, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨165, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨166, [(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨167, [(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨168, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨169, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨170, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨171, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨172, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨173, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨174, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨175, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨176, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨177, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨188, [(220,224),(224,228),(228,232)]⟩,
  ⟨189, [(216,224),(224,232)]⟩,
  ⟨190, [(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨192, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨193, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨194, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨195, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨196, [(208,224),(224,240)]⟩,
  ⟨197, [(208,224),(224,240)]⟩,
  ⟨198, [(208,224),(224,240)]⟩,
  ⟨199, [(208,224),(224,240)]⟩,
  ⟨200, [(208,224),(224,240)]⟩,
  ⟨201, [(208,224),(224,240)]⟩,
  ⟨202, [(208,224),(224,240)]⟩,
  ⟨203, [(204,208),(208,224),(224,240)]⟩,
  ⟨204, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨205, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨206, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨207, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨208, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨209, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨210, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨211, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨212, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨213, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨214, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨215, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨216, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨217, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨218, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨219, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨220, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨221, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨222, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨223, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨224, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨225, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨228, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨229, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨230, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨236, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨238, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(216,224),(224,232)]⟩,
  ⟨240, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,224),(224,232),(232,240)]⟩,
  ⟨241, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨245, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨246, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨247, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272)]⟩,
  ⟨249, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨250, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨251, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨254, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨255, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 184 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨1, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨2, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨4, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨5, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨6, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨7, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨8, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨9, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨10, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨11, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨12, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨13, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨14, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨15, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨16, [(106,108),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨17, [(106,108),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨18, [(104,106),(106,108),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨19, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨20, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨21, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨22, [(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨23, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨24, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨25, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨26, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨27, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(208,224),(224,240),(240,248)]⟩,
  ⟨29, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨30, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(220,224),(224,228)]⟩,
  ⟨32, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨33, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196)]⟩,
  ⟨34, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨35, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨36, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨37, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨38, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨39, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨40, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨41, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨42, [(102,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨43, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨44, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨45, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨46, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨47, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨48, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨49, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨50, [(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨51, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨52, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨53, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨54, [(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨55, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨56, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨57, [(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨58, [(140,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨59, [(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨60, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨61, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨62, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,232)]⟩,
  ⟨63, [(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨64, [(176,180),(180,184),(184,188),(188,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨65, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨66, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨67, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨68, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨69, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨70, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨71, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨72, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨73, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨74, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨75, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨76, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨77, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨78, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨79, [(216,224),(224,232),(232,236)]⟩,
  ⟨80, [(216,224),(224,232),(232,236)]⟩,
  ⟨81, [(216,224),(224,232)]⟩,
  ⟨82, [(220,224),(224,228)]⟩,
  ⟨94, [(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨95, [(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨96, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨97, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨98, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨99, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨100, [(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨101, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨102, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨106, [(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨109, [(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨118, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨120, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨121, [(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨122, [(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨123, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨124, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨126, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨127, [(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨130, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨131, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨133, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨134, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨136, [(220,224),(224,228),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨137, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨140, [(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨141, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨142, [(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨143, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨144, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨145, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨146, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨147, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨148, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨149, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨150, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨151, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨152, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨153, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨154, [(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨155, [(152,156),(156,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨156, [(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨157, [(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨158, [(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨159, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨160, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨161, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨162, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨163, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨164, [(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨165, [(148,152),(152,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨166, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨167, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨168, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨169, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨171, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨172, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨173, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨174, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨175, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨187, [(220,224)]⟩,
  ⟨188, [(216,224),(224,232)]⟩,
  ⟨189, [(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨192, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨193, [(208,224),(224,232),(232,240)]⟩,
  ⟨194, [(208,224),(224,240)]⟩,
  ⟨195, [(208,224),(224,240)]⟩,
  ⟨196, [(208,224),(224,240)]⟩,
  ⟨197, [(208,224),(224,240)]⟩,
  ⟨198, [(208,224),(224,240)]⟩,
  ⟨199, [(208,224),(224,240)]⟩,
  ⟨200, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨206, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨207, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨208, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨209, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨210, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨211, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨212, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨213, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨214, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨215, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨216, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨217, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨218, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨219, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨220, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨221, [(104,106),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨222, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨225, [(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨226, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨227, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨228, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨229, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨230, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨231, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨232, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨236, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨238, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨239, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(220,224),(224,232)]⟩,
  ⟨240, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨241, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨243, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨244, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨245, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨246, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨247, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨248, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨249, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨250, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨251, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨254, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨255, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 184 48 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨1, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨2, [(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨3, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨4, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨5, [(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨6, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320)]⟩,
  ⟨7, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨8, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨9, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨10, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨11, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304)]⟩,
  ⟨12, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨13, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨14, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨15, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨16, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨17, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨18, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨19, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨20, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨21, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨22, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨23, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,264)]⟩,
  ⟨24, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,260)]⟩,
  ⟨25, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256)]⟩,
  ⟨26, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248)]⟩,
  ⟨28, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨30, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(220,224),(224,232),(232,236)]⟩,
  ⟨31, [(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200),(224,228)]⟩,
  ⟨32, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨33, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨34, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨35, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨36, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨37, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨38, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨39, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨40, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨41, [(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨42, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨43, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨44, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨45, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨46, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨47, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨48, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,240)]⟩,
  ⟨49, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨50, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨51, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨52, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨53, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨54, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,228)]⟩,
  ⟨55, [(156,160),(160,168),(168,176),(176,192),(192,208),(208,224)]⟩,
  ⟨56, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,216)]⟩,
  ⟨57, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208)]⟩,
  ⟨58, [(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨62, [(220,224),(224,228)]⟩,
  ⟨63, [(220,224),(224,228)]⟩,
  ⟨64, [(220,224),(224,228)]⟩,
  ⟨65, [(216,224),(224,232)]⟩,
  ⟨66, [(216,224),(224,232)]⟩,
  ⟨67, [(216,224),(224,232)]⟩,
  ⟨68, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨69, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨70, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨71, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252)]⟩,
  ⟨72, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨73, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨74, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨75, [(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨76, [(212,216),(216,224),(224,240),(240,244),(244,248)]⟩,
  ⟨77, [(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨78, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨79, [(216,224),(224,232),(232,240)]⟩,
  ⟨80, [(216,224),(224,232),(232,236)]⟩,
  ⟨81, [(220,224),(224,228),(228,232)]⟩,
  ⟨82, [(224,228)]⟩,
  ⟨87, [(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨88, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨89, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨90, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨91, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨92, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨93, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨94, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨95, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨96, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨97, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨98, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨99, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨100, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨102, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨103, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨104, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨105, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨106, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨107, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨108, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨109, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨110, [(148,152),(152,160),(160,192),(192,256),(256,288)]⟩,
  ⟨111, [(152,160),(160,192),(192,256),(256,288)]⟩,
  ⟨112, [(152,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨113, [(152,156),(156,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨114, [(156,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨115, [(156,160),(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨116, [(160,192),(192,256),(256,288),(288,296)]⟩,
  ⟨117, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨122, [(172,176),(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨123, [(176,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨126, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨127, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨128, [(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨131, [(204,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨134, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨136, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨137, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨141, [(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨142, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨143, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨144, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨145, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨146, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨147, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨148, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨149, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨150, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨151, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨152, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨153, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨154, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨155, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨156, [(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨157, [(156,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨158, [(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨159, [(152,156),(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨160, [(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨161, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨162, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨163, [(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨164, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨165, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨166, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨167, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨168, [(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨169, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨170, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨171, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨172, [(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨173, [(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨174, [(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨188, [(220,224),(224,228)]⟩,
  ⟨189, [(220,224),(224,228)]⟩,
  ⟨190, [(216,224),(224,232)]⟩,
  ⟨191, [(216,224),(224,232)]⟩,
  ⟨192, [(216,224),(224,232)]⟩,
  ⟨193, [(216,224),(224,232),(232,236)]⟩,
  ⟨194, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨195, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨196, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨197, [(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨198, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨199, [(200,204),(204,208),(208,224),(224,232),(232,236)]⟩,
  ⟨200, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨201, [(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨202, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨203, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244)]⟩,
  ⟨205, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨206, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨209, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨210, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨211, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨212, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨215, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨216, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨217, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨220, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨221, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨222, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨223, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨224, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨225, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨226, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨228, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨229, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨236, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨237, [(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨238, [(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨239, [(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨240, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨241, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨242, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,256)]⟩,
  ⟨244, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨245, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨246, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨247, [(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨248, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨249, [(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨251, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨253, [(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,292)]⟩,
  ⟨254, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨255, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨32768,40960⟩ (sq ⟨32768,40960⟩) (cube ⟨32768,40960⟩) 184 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨1, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨2, [(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨3, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨4, [(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨5, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨6, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨7, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨8, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨9, [(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨10, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨11, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨12, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨13, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨14, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨15, [(112,114),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨16, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨17, [(110,112),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨18, [(110,112),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨19, [(108,110),(110,112),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨20, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨21, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨22, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨23, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264)]⟩,
  ⟨24, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨25, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨26, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨27, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨29, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨30, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(220,224),(224,232),(232,236)]⟩,
  ⟨31, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192),(224,228)]⟩,
  ⟨32, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨33, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨34, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204)]⟩,
  ⟨35, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨36, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨37, [(110,112),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨38, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨39, [(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨40, [(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨41, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨42, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨43, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨44, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨45, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨46, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨47, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨48, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨49, [(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨50, [(136,140),(140,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨51, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,224),(224,232)]⟩,
  ⟨52, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,232)]⟩,
  ⟨53, [(144,152),(152,160),(160,176),(176,192),(192,224),(224,228)]⟩,
  ⟨54, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224)]⟩,
  ⟨55, [(148,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨56, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,216)]⟩,
  ⟨57, [(156,160),(160,168),(168,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨58, [(164,168),(168,176),(176,184),(184,192),(192,200),(200,204)]⟩,
  ⟨59, [(176,180),(180,184),(184,188)]⟩,
  ⟨61, [(220,224),(224,228)]⟩,
  ⟨62, [(220,224),(224,228)]⟩,
  ⟨63, [(216,224),(224,232)]⟩,
  ⟨64, [(216,224),(224,232)]⟩,
  ⟨65, [(216,224),(224,232)]⟩,
  ⟨66, [(216,224),(224,232)]⟩,
  ⟨67, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨68, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨69, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨70, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256)]⟩,
  ⟨71, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256)]⟩,
  ⟨72, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨73, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨74, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨75, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨76, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨77, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨78, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨79, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨80, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨81, [(220,224),(224,232)]⟩,
  ⟨82, [(220,224),(224,228)]⟩,
  ⟨89, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨90, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨91, [(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨92, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨93, [(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨94, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨95, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨98, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨99, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨101, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨102, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨103, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨104, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨107, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨108, [(148,152),(152,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨109, [(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨110, [(152,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨111, [(152,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨112, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨113, [(156,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨114, [(156,160),(160,192),(192,256),(256,272),(272,288)]⟩,
  ⟨115, [(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨116, [(160,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,292)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,272),(272,288),(288,296)]⟩,
  ⟨122, [(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨123, [(176,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨126, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨127, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨128, [(192,256),(256,272),(272,280),(280,288),(288,296),(296,300)]⟩,
  ⟨129, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨130, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨131, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨133, [(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨134, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨136, [(220,224),(224,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨137, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨139, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨141, [(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨142, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨143, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨144, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨145, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨146, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨147, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨148, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨149, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨150, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨151, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨152, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨153, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨154, [(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨155, [(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨156, [(156,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨157, [(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨158, [(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨159, [(152,156),(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨160, [(152,156),(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨161, [(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨162, [(152,156),(156,160),(160,192),(192,256)]⟩,
  ⟨163, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨164, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨165, [(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨166, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨167, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨168, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨169, [(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨170, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨171, [(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨172, [(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨188, [(220,224),(224,228)]⟩,
  ⟨189, [(216,224),(224,232)]⟩,
  ⟨190, [(216,224),(224,232)]⟩,
  ⟨191, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨192, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨193, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨194, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨195, [(208,212),(212,216),(216,224),(224,240)]⟩,
  ⟨196, [(208,216),(216,224),(224,240)]⟩,
  ⟨197, [(204,208),(208,224),(224,240)]⟩,
  ⟨198, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨199, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨200, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨201, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨202, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨203, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨206, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨207, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(140,144),(144,152),(152,160),(160,192),(192,224),(224,256)]⟩,
  ⟨210, [(136,140),(140,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨211, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨212, [(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨213, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨214, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨215, [(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨216, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨217, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨220, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨221, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨222, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨223, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨224, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨225, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨226, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨227, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,256)]⟩,
  ⟨228, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨229, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨236, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208)]⟩,
  ⟨238, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(216,224),(224,232),(232,236)]⟩,
  ⟨240, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨241, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨242, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨244, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨245, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨246, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨247, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨248, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨249, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨251, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨253, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨254, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩,
  ⟨255, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,296)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨40960,49152⟩ (sq ⟨40960,49152⟩) (cube ⟨40960,49152⟩) 184 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨1, [(144,146),(146,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨2, [(142,144),(144,148),(148,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(138,140),(140,142),(142,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨4, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨5, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨6, [(130,132),(132,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨8, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨9, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨10, [(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨11, [(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨12, [(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨13, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨14, [(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨15, [(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨16, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨17, [(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨18, [(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨19, [(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨20, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨21, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨22, [(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨23, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨24, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨25, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨26, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨27, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,184),(184,186),(186,188),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨29, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(216,224),(224,232),(232,240)]⟩,
  ⟨30, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(220,224),(224,232),(232,236)]⟩,
  ⟨31, [(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(220,224),(224,228)]⟩,
  ⟨32, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188)]⟩,
  ⟨33, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,184),(184,188),(188,192)]⟩,
  ⟨34, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,196),(196,200)]⟩,
  ⟨35, [(104,106),(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨36, [(106,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨37, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨38, [(106,108),(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨39, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨40, [(110,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨41, [(110,112),(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨42, [(112,114),(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨43, [(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨44, [(114,116),(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨45, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨46, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨47, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨48, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨49, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨50, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨51, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨52, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,232)]⟩,
  ⟨53, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,228)]⟩,
  ⟨54, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224)]⟩,
  ⟨55, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨56, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,216)]⟩,
  ⟨57, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,208),(208,212)]⟩,
  ⟨58, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨59, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,196)]⟩,
  ⟨60, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(220,224),(224,228)]⟩,
  ⟨61, [(220,224),(224,228)]⟩,
  ⟨62, [(216,224),(224,232)]⟩,
  ⟨63, [(216,224),(224,232)]⟩,
  ⟨64, [(216,224),(224,232)]⟩,
  ⟨65, [(212,216),(216,224),(224,232)]⟩,
  ⟨66, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨67, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨68, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨69, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨70, [(212,216),(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨71, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨72, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨73, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨74, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨75, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨76, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨77, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨78, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨79, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨80, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨81, [(216,224),(224,232),(232,236)]⟩,
  ⟨82, [(220,224),(224,228)]⟩,
  ⟨90, [(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨91, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨92, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨93, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨94, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨104, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨105, [(152,156),(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨106, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨108, [(152,160),(160,192),(192,256),(256,272)]⟩,
  ⟨109, [(152,154),(154,156),(156,160),(160,192),(192,256),(256,272)]⟩,
  ⟨110, [(154,156),(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨112, [(156,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨113, [(158,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨114, [(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨115, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨116, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨118, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨119, [(168,176),(176,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨120, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨121, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨122, [(176,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨123, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨124, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨125, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨126, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨127, [(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨130, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨131, [(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨133, [(220,224),(224,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨134, [(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨135, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨136, [(220,224),(224,228),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨137, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨139, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨141, [(192,208),(208,224),(224,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨142, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨143, [(182,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨144, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨145, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨146, [(174,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨147, [(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨148, [(170,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨149, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨150, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨151, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨152, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨153, [(160,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨154, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨155, [(156,158),(158,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨156, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨157, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨158, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨159, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨160, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨161, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨162, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨163, [(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨164, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨165, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨166, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨167, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨168, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨169, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨170, [(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,212)]⟩,
  ⟨171, [(182,184),(184,186),(186,188)]⟩,
  ⟨188, [(216,224),(224,232)]⟩,
  ⟨189, [(216,224),(224,232)]⟩,
  ⟨190, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨191, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨192, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨193, [(208,216),(216,224),(224,240)]⟩,
  ⟨194, [(208,224),(224,240)]⟩,
  ⟨195, [(204,208),(208,224),(224,240)]⟩,
  ⟨196, [(204,208),(208,224),(224,240)]⟩,
  ⟨197, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨198, [(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨199, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨200, [(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨201, [(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨202, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨206, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨207, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨208, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨209, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨210, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256)]⟩,
  ⟨211, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨212, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨213, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260)]⟩,
  ⟨214, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨215, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨216, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨217, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨218, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨219, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨220, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨221, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨223, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨224, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨225, [(90,92),(92,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨226, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨227, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨228, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨229, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨230, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨236, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨238, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨239, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(216,224),(224,232),(232,236)]⟩,
  ⟨240, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,240)]⟩,
  ⟨241, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨242, [(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨243, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨244, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨245, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨246, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨247, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨248, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨249, [(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨251, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨254, [(96,98),(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨255, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,288),(288,292),(292,296)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨49152,57344⟩ (sq ⟨49152,57344⟩) (cube ⟨49152,57344⟩) 184 80 8 16) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((32:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((0:ℝ)*(Real.pi/512)) ((32:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((40960:ℝ)/65536)
    · have hL1 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hf.1,hcut1⟩
      have A : |α-angle 184| ≤ angle 8 := by
        rw [abs_le]
        unfold angle
        constructor <;> linarith only [ha.1,ha.2]
      have B : |β-angle 16| ≤ angle 16 := by
        rw [abs_le]
        unfold angle
        constructor <;> linarith only [hL0.1,hL0.2]
      have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
        constructor <;> norm_num [S] <;> linarith only [hL1.1,hL1.2]
      exact witness_of_grouped_bands 184 16 8 16 32768 40960 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
    · have hR1 : f ∈ Icc ((40960:ℝ)/65536) ((57344:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((49152:ℝ)/65536)
      · have hL2 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 16| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 184 16 8 16 40960 49152 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
      · have hR2 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 16| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 184 16 8 16 49152 57344 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
  · have hR0 : β ∈ Icc ((32:ℝ)*(Real.pi/512)) ((96:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : β ≤ ((64:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((32:ℝ)*(Real.pi/512)) ((64:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 48| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 184 48 8 16 32768 40960 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((57344:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((49152:ℝ)/65536)
        · have hL3 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 48| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 184 48 8 16 40960 49152 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 48| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 184 48 8 16 49152 57344 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : β ∈ Icc ((64:ℝ)*(Real.pi/512)) ((96:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : f ≤ ((40960:ℝ)/65536)
      · have hL2 : f ∈ Icc ((32768:ℝ)/65536) ((40960:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 80| ≤ angle 16 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨32768,40960⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 184 80 8 16 32768 40960 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((40960:ℝ)/65536) ((57344:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((49152:ℝ)/65536)
        · have hL3 : f ∈ Icc ((40960:ℝ)/65536) ((49152:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 80| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have F : (⟨40960,49152⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 184 80 8 16 40960 49152 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : f ∈ Icc ((49152:ℝ)/65536) ((57344:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [ha.1,ha.2]
          have B : |β-angle 80| ≤ angle 16 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have F : (⟨49152,57344⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 184 80 8 16 49152 57344 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
