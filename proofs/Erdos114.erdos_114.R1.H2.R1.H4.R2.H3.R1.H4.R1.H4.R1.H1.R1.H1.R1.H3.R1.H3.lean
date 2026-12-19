import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

noncomputable section
open Polynomial Complex Finset Metric Set
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (z : ℂ) : Prop := p.derivative.eval z = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {z | IsCriticalPoint p z}
theorem root_radius_of_coefficient_sum (P : ℂ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (B : ℕ → ℝ) (hb : ∀ i<d, ‖P.coeff i‖ ≤ B i) (r : ℝ) (hr : 0<r)
    (hdom : (∑ i∈range d, B i*r^i)<‖P.coeff d‖*r^d)
    (z : ℂ) (hz : P.eval z=0) : ‖z‖<r := by
  by_contra! hout
  let t := ‖z‖/r
  have ht : 1 ≤ t := (one_le_div hr).mpr hout
  have hrt : r*t=‖z‖ := by dsimp [t]; field_simp
  have hsum := Polynomial.eval_eq_sum_range' (p:=P) (hdeg.trans_lt (Nat.lt_succ_self d)) z
  rw [hz,sum_range_succ] at hsum
  have htop : P.coeff d*z^d= -(∑ i∈range d, P.coeff i*z^i) := by
    linear_combination -hsum
  have he := congrArg norm htop
  simp only [norm_mul,norm_pow,norm_neg] at he
  have hh (i : ℕ) (hi : i∈range d) :
      ‖P.coeff i*z^i‖  ≤  B i*r^i*t^d := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow,←hrt,mul_pow,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb i hi') (pow_nonneg hr.le i))
      (pow_le_pow_right₀ ht hi'.le) (pow_nonneg (zero_le_one.trans ht) i)
      (mul_nonneg ((norm_nonneg _).trans (hb i hi')) (pow_nonneg hr.le i))
  have hle := (norm_sum_le (range d) (fun i => P.coeff i*z^i)).trans (sum_le_sum hh)
  rw [←sum_mul,←he,←hrt,mul_pow,←mul_assoc] at hle
  exact hdom.not_ge ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hle)


end EHP

noncomputable section

open Polynomial Finset Metric

namespace EHP

/-- The coefficients multiplying the derivative and the value difference
at a pair of critical points z and tz. Both auxiliary parameters are free. -/
def criticalPairDerivativeWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  1+b*(t^j-t^(n-1))

def criticalPairValueWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  n*(1-t^(j+1))-(j+1:ℕ)*(1-t^n+b*(t^j-t^(n-1)))

private def pairDerivative (p : ℂ[X]) (n : ℕ) (t b : ℂ) : ℂ[X] :=
  C (1-b*t^(n-1))*p.derivative + C b*p.derivative.comp (C t*X)

private theorem pairDerivative_coeff (p : ℂ[X]) (n j : ℕ) (t b : ℂ) :
    (pairDerivative p n t b).coeff j =
      (j+1:ℕ)*p.coeff (j+1)*criticalPairDerivativeWeight n j t b := by
  simp only [pairDerivative, criticalPairDerivativeWeight, coeff_add, coeff_C_mul,
    comp_C_mul_X_coeff, coeff_derivative, Nat.cast_succ]
  ring

private def pairDifference (p : ℂ[X]) (n : ℕ) (t b : ℂ) : ℂ[X] :=
  C (n:ℂ)*(p-p.comp (C t*X)) -
    X*(C (1-t^n-b*t^(n-1))*p.derivative + C b*p.derivative.comp (C t*X))

private theorem pairDifference_coeff (p : ℂ[X]) (n j : ℕ) (t b : ℂ) :
    (pairDifference p n t b).coeff (j+1) =
      p.coeff (j+1)*criticalPairValueWeight n j t b := by
  simp only [pairDifference, criticalPairValueWeight, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_add, comp_C_mul_X_coeff, coeff_derivative, Nat.cast_succ]
  ring

/-- Two critical equations bound the radius and the value difference
simultaneously. The derivative weight is normalized to one at the top
degree, whereas the top coefficient of the difference vanishes. -/
theorem critical_chord_le_of_weight_bounds (p : ℂ[X]) (hp : p.Monic)
    (n : ℕ) (hn : 0<n) (hd : p.natDegree=n) (M : ℕ→ℝ)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ M j)
    (z t b a : ℂ) (hz : IsCriticalPoint p z) (hw : IsCriticalPoint p (t*z))
    (R K : ℝ) (hR : 0<R)
    (radius : (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*M (j+1)*
      ‖criticalPairDerivativeWeight n j t b‖*R^j) < n*R^(n-1))
    (chord : (∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1))
       ≤  n*K) :
    ‖p.eval z-p.eval (t*z)‖  ≤  K := by
  change p.derivative.eval z=0 at hz
  change p.derivative.eval (t*z)=0 at hw
  have last : n-1+1=n := by omega
  have pn : p.coeff n=1 := hd ▸ hp.coeff_natDegree
  let P := pairDerivative p n t b
  have pdeg : P.natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [pairDerivative_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+1)]
    simp
  have ptop : P.coeff (n-1)=(n:ℂ) := by
    rw [pairDerivative_coeff,last,pn]
    simp [criticalPairDerivativeWeight]
  have pzero : P.eval z=0 := by
    simp only [P,pairDerivative,eval_add,eval_mul,eval_C,eval_comp,eval_X,hz,hw,mul_zero,add_zero]
  have rz : ‖z‖<R := by
    apply root_radius_of_coefficient_sum P (n-1) pdeg
      (fun j => ((j+1:ℕ):ℝ)*M (j+1)*‖criticalPairDerivativeWeight n j t b‖) _ R hR _ z pzero
    · intro j hj
      rw [pairDerivative_coeff,norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cap _ (by omega) (by omega)) (Nat.cast_nonneg _)) (norm_nonneg _)
    · simpa only [ptop,Complex.norm_natCast] using radius
  let G := pairDifference p n t a
  have gdeg : G.natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pairDifference_coeff]
    rcases eq_or_lt_of_le (by omega : n ≤ j+1) with h|h
    · have hj : j=n-1 := by omega
      simp only [criticalPairValueWeight,hj,last,sub_self,mul_zero,add_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ h),zero_mul]
  have gzero : G.coeff 0=0 := by
    simp [G,pairDifference,coeff_sub,coeff_C_mul,comp_C_mul_X_coeff]
  have gv : G.eval z=(n:ℂ)*(p.eval z-p.eval (t*z)) := by
    simp only [G,pairDifference,eval_sub,eval_mul,eval_C,eval_comp,eval_X,eval_add,
      hz,hw,mul_zero,add_zero,sub_zero]
  have es := Polynomial.eval_eq_sum_range' (p:=G) (gdeg.trans_lt (Nat.lt_succ_self _)) z
  rw [sum_range_succ',gzero,zero_mul,add_zero] at es
  have vals : (n:ℝ)*‖p.eval z-p.eval (t*z)‖  ≤ 
      ∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1) := by
    rw [←Complex.norm_natCast n,←norm_mul,←gv,es]
    apply (norm_sum_le ..).trans (sum_le_sum ?_)
    intro j hj
    have hj' := mem_range.mp hj
    rw [pairDifference_coeff,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (cap _ (by omega) (by omega)) (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) rz.le _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg ((norm_nonneg _).trans (cap _ (by omega) (by omega))) (norm_nonneg _))
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : 0<(n:ℝ))).mp (vals.trans chord)

/-- A cover of the closed unit disk of ratios gives a uniform bound on
the entire set of critical values. Coincident critical points are included. -/
theorem critical_diameter_le_of_ratio_cover (p : ℂ[X]) (hp : p.Monic)
    (n : ℕ) (hn : 0<n) (hd : p.natDegree=n) (M : ℕ→ℝ)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ M j) (K : ℝ) (hK : 0 ≤ K)
    (cover : ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ (R : ℝ) (b a : ℂ), 0<R ∧
      (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*M (j+1)*‖criticalPairDerivativeWeight n j t b‖*R^j)
        < n*R^(n-1) ∧
      (∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1))  ≤  n*K) :
    diam (criticalValues p)  ≤  K := by
  have ordered (z w : ℂ) (hz : IsCriticalPoint p z) (hw : IsCriticalPoint p w)
      (hle : ‖w‖ ≤ ‖z‖) : ‖p.eval z-p.eval w‖ ≤ K := by
    by_cases h : z=0
    · subst z
      have hw₀ : w=0 := norm_le_zero_iff.mp (by simpa only [norm_zero] using hle)
      simpa only [hw₀,sub_self,norm_zero] using hK
    let t := w/z
    have htz : t*z=w := div_mul_cancel₀ _ h
    have ht : ‖t‖ ≤ 1 := by
      rw [show ‖t‖=‖w‖/‖z‖ from norm_div ..]
      exact (div_le_one (norm_pos_iff.mpr h)).mpr hle
    obtain ⟨R,b,a,hR,r,c⟩ := cover t ht
    rw [←htz] at hw ⊢
    exact critical_chord_le_of_weight_bounds p hp n hn hd M cap z t b a hz hw R K hR r c
  apply diam_le_of_forall_dist_le hK
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [dist_eq_norm]
  rcases le_total ‖w‖ ‖z‖ with h|h
  · exact ordered z w hz hw h
  · rw [norm_sub_rev]; exact ordered w z hw hz h

end EHP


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

open Finset
namespace EHP.Certificates.CriticalPair

def base : ℕ := 4096

structure Witness where
  radius : ℕ
  bRe : ℤ
  bIm : ℤ
  aRe : ℤ
  aIm : ℤ

def point (x y : ℤ) : IntRectangle := ⟨.point x,.point y⟩

def boxPow (I : IntRectangle) : ℕ → IntRectangle
  | 0 => .realPoint 1
  | k+1 => (boxPow I k).mul I

/-- All powers are enclosed at the same integer scale, including the constant. -/
def commonPower (I : IntRectangle) (n j : ℕ) : IntRectangle :=
  (boxPow I j).scale (base^(n-j))

def upperNorm (I : IntRectangle) : ℕ := I.normSq.hi.toNat.sqrt+1

def derivativeBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  (IntRectangle.realPoint (base^(n+1):ℕ)).add ((point w.bRe w.bIm).mul
    ((commonPower I n j).sub (commonPower I n (n-1))))

def valueBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  let P := commonPower I n
  ((P 0).sub (P (j+1)) |>.scale (n*base)).sub
    ((((P 0).sub (P n)).scale base |>.add ((point w.aRe w.aIm).mul
      ((P j).sub (P (n-1))))).scale (j+1))

def normBound (n : ℕ) (I : IntRectangle) : ℚ := (upperNorm I:ℚ)/(base:ℚ)^(n+1)

def Valid (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) (w : Witness) : Prop :=
  let R := (w.radius:ℚ)/(base:ℚ)
  0<R ∧
  (∑ j ∈ range (n-1), ((j+1:ℕ):ℚ)*M (j+1)*normBound n (derivativeBox n j I w)*R^j)
    < n*R^(n-1) ∧
  (∑ j ∈ range (n-1), M (j+1)*normBound n (valueBox n j I w)*R^(j+1))  ≤  n*K

instance (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) (w : Witness) :
    Decidable (Valid n M K I w) := by unfold Valid; infer_instance

noncomputable section
private def decode (x y : ℤ) : ℂ := (⟨(x:ℝ),(y:ℝ)⟩ : ℂ)/(base:ℂ)

private theorem point_correct (x y : ℤ) : (point x y).Contains ((base:ℂ)*decode x y) := by
  have hb : (base:ℂ) ≠ 0 := by norm_num [base]
  rw [decode,mul_comm,div_mul_cancel₀ _ hb]
  exact ⟨IntSpan.point_mem _,IntSpan.point_mem _⟩

private theorem boxPow_correct (I : IntRectangle) (z : ℂ) (h : I.Contains z) (j : ℕ) :
    (boxPow I j).Contains (z^j) := by
  induction j with
  | zero => simpa only [boxPow,pow_zero,Int.cast_one] using IntRectangle.realPoint_mem 1
  | succ k ih => simpa only [boxPow,pow_succ] using IntRectangle.mul_mem ih h

private theorem commonPower_correct (I : IntRectangle) (n j : ℕ) (hj : j ≤ n)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    (commonPower I n j).Contains ((base:ℂ)^n*t^j) := by
  have e : ((base^(n-j):ℕ):ℂ)*((base:ℂ)*t)^j=(base:ℂ)^n*t^j := by
    rw [Nat.cast_pow,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
  rw [←e]
  exact IntRectangle.scale_mem _ (boxPow_correct I ((base:ℂ)*t) h j)

private theorem normBound_correct (n : ℕ) (I : IntRectangle) (z : ℂ)
    (h : I.Contains ((base:ℂ)^(n+1)*z)) : ‖z‖ ≤ (normBound n I:ℝ) := by
  have hsq := (IntRectangle.normSq_mem h).2
  have a : (I.normSq.hi:ℝ) ≤ (I.normSq.hi.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  have b : (I.normSq.hi.toNat:ℝ) ≤ (upperNorm I:ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' I.normSq.hi.toNat).le
  have hab := (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg (upperNorm I))).mp (hsq.trans (a.trans b))
  rw [norm_mul,norm_pow,Complex.norm_natCast] at hab
  simp only [normBound,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow]
  apply (le_div_iff₀ (by norm_num [base] : 0<(base:ℝ)^(n+1))).mpr
  simpa only [mul_comm ‖z‖] using hab

private theorem derivativeBox_correct (n j : ℕ) (hj : j ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairDerivativeWeight n j t (decode w.bRe w.bIm)‖ ≤ (normBound n (derivativeBox n j I w):ℝ) := by
  apply normBound_correct
  have u := IntRectangle.add_mem (IntRectangle.realPoint_mem ((base^(n+1):ℕ):ℤ))
    (IntRectangle.mul_mem (point_correct w.bRe w.bIm)
      (IntRectangle.sub_mem (commonPower_correct I n j hj t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))
  convert u using 1
  · rfl
  unfold criticalPairDerivativeWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

private theorem valueBox_correct (n j : ℕ) (hj : j+1 ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairValueWeight n j t (decode w.aRe w.aIm)‖ ≤ (normBound n (valueBox n j I w):ℝ) := by
  apply normBound_correct
  have u := IntRectangle.sub_mem
    (IntRectangle.scale_mem (n*base) (IntRectangle.sub_mem (commonPower_correct I n 0 (by omega) t h)
      (commonPower_correct I n (j+1) hj t h)))
    (IntRectangle.scale_mem (j+1) (IntRectangle.add_mem
      (IntRectangle.scale_mem base (IntRectangle.sub_mem (commonPower_correct I n 0 (by omega) t h)
        (commonPower_correct I n n le_rfl t h)))
      (IntRectangle.mul_mem (point_correct w.aRe w.aIm) (IntRectangle.sub_mem
        (commonPower_correct I n j (by omega) t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))))
  convert u using 1
  · rfl
  unfold criticalPairValueWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

def BoundsAt (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (t : ℂ) : Prop :=
  ∃ (R : ℝ) (b a : ℂ), 0<R ∧
    (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*(M (j+1):ℝ)*‖criticalPairDerivativeWeight n j t b‖*R^j)
      < n*R^(n-1) ∧
    (∑ j ∈ range (n-1), (M (j+1):ℝ)*‖criticalPairValueWeight n j t a‖*R^(j+1))  ≤  n*(K:ℝ)

theorem valid_sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle} {w : Witness}
    (positive : ∀ j, 0 ≤ M j) (ok : Valid n M K I w) (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    BoundsAt n M K t := by
  let R := (w.radius:ℚ)/(base:ℚ)
  obtain ⟨rp,rad,val⟩ := ok
  have hr : 0<(R:ℝ) := by exact_mod_cast rp
  refine ⟨(R:ℝ),decode w.bRe w.bIm,decode w.aRe w.aIm,hr,?_,?_⟩
  · refine lt_of_le_of_lt (sum_le_sum (g:=fun j => ((j+1:ℕ):ℝ)*(M (j+1):ℝ)*
        (normBound n (derivativeBox n j I w):ℝ)*(R:ℝ)^j) ?_) ?_
    · intro j hj
      have hM : 0 ≤ (M (j+1):ℝ) := by exact_mod_cast positive (j+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (derivativeBox_correct n j (by have := mem_range.mp hj; omega) I w t h)
        (mul_nonneg (Nat.cast_nonneg _) hM)) (pow_nonneg hr.le _)
    · exact_mod_cast rad
  · refine le_trans (sum_le_sum (g:=fun j => (M (j+1):ℝ)*(normBound n (valueBox n j I w):ℝ)*
        (R:ℝ)^(j+1)) ?_) ?_
    · intro j hj
      have hM : 0 ≤ (M (j+1):ℝ) := by exact_mod_cast positive (j+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (valueBox_correct n j (by have := mem_range.mp hj; omega) I w t h) hM) (pow_nonneg hr.le _)
    · exact_mod_cast val

end
end EHP.Certificates.CriticalPair

open Polynomial Metric Finset

namespace EHP.Certificates.CriticalPair

def root : IntRectangle := ⟨⟨-(base:ℤ),base⟩,⟨0,base⟩⟩

def half (I : IntSpan) (right : Bool) : IntSpan :=
  let m := (I.lo+I.hi)/2
  if right then ⟨m,I.hi⟩ else ⟨I.lo,m⟩

def quadrant (I : IntRectangle) (right upper : Bool) : IntRectangle :=
  ⟨half I.re right,half I.im upper⟩

inductive Tree where
  | outside
  | leaf (w : Witness)
  | branch (sw se nw ne : Tree)

def Tree.check (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Tree → Bool
  | .outside => decide ((base:ℤ)^2<I.normSq.lo)
  | .leaf w => decide (Valid n M K I w)
  | .branch sw se nw ne => sw.check n M K (quadrant I false false) &&
      se.check n M K (quadrant I true false) && nw.check n M K (quadrant I false true) &&
      ne.check n M K (quadrant I true true)

def Covered (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Prop :=
  ∃ tree : Tree, tree.check n M K I = true

theorem covered_branch {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle}
    (sw : Covered n M K (quadrant I false false)) (se : Covered n M K (quadrant I true false))
    (nw : Covered n M K (quadrant I false true)) (ne : Covered n M K (quadrant I true true)) :
    Covered n M K I := by
  obtain ⟨a,ha⟩ := sw
  obtain ⟨b,hb⟩ := se
  obtain ⟨c,hc⟩ := nw
  obtain ⟨d,hd⟩ := ne
  exact ⟨.branch a b c d,by simp only [Tree.check,ha,hb,hc,hd,Bool.and_self]⟩

noncomputable section

private theorem half_contains {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  rcases le_total x (((I.lo+I.hi)/2:ℤ):ℝ) with hl|hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩

private theorem root_contains {t : ℂ} (ht : ‖t‖ ≤ 1) (hp : 0 ≤ t.im) :
    root.Contains ((base:ℂ)*t) := by
  have r := abs_le.mp ((Complex.abs_re_le_norm t).trans ht)
  have i := (le_abs_self t.im).trans ((Complex.abs_im_le_norm t).trans ht)
  change root.re.Contains (((base:ℂ)*t).re) ∧ root.im.Contains (((base:ℂ)*t).im)
  simp only [root,IntSpan.Contains,Int.cast_natCast,Int.cast_neg,Int.cast_zero,
    Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero]
  have hb : 0 ≤ (base:ℝ) := Nat.cast_nonneg _
  constructor <;> constructor
  · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left r.1 hb
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left r.2 hb
  · exact mul_nonneg hb hp
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left i hb

private theorem boundsAt_conj {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {t : ℂ} (h : BoundsAt n M K (star t)) :
    BoundsAt n M K t := by
  obtain ⟨R,b,a,hr,rad,diff⟩ := h
  have ew (j : ℕ) : criticalPairDerivativeWeight n j t (star b) =
      star (criticalPairDerivativeWeight n j (star t) b) := by
    simp [criticalPairDerivativeWeight]
  have ev (j : ℕ) : criticalPairValueWeight n j t (star a) =
      star (criticalPairValueWeight n j (star t) a) := by
    simp [criticalPairValueWeight]
  refine ⟨R,star b,star a,hr,?_,?_⟩
  · simpa only [ew,norm_star] using! rad
  · simpa only [ev,norm_star] using! diff

theorem Tree.sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (positive : ∀ j, 0 ≤ M j)
    (tree : Tree) {I : IntRectangle} (ok : tree.check n M K I=true)
    (t : ℂ) (ht : ‖t‖ ≤ 1) (h : I.Contains ((base:ℂ)*t)) : BoundsAt n M K t := by
  induction tree generalizing I with
  | outside =>
    have out : (base:ℤ)^2<I.normSq.lo := of_decide_eq_true ok
    have out' : (base:ℝ)^2<(I.normSq.lo:ℝ) := by exact_mod_cast out
    have hm := (IntRectangle.normSq_mem h).1
    rw [norm_mul,Complex.norm_natCast] at hm
    have small : (base:ℝ)*‖t‖  ≤  base := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg base : 0 ≤ (base:ℝ))
    exact (out'.not_ge (hm.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) small 2))).elim
  | leaf w => exact valid_sound positive (of_decide_eq_true ok) t h
  | branch a b c d ia ib ic id =>
    obtain ⟨ha,hb,hc,hd⟩ := (by simpa only [Tree.check,Bool.and_eq_true,and_assoc] using ok :
      a.check n M K (quadrant I false false)=true ∧ b.check n M K (quadrant I true false)=true ∧
      c.check n M K (quadrant I false true)=true ∧ d.check n M K (quadrant I true true)=true)
    rcases half_contains h.1 with hl|hr <;> rcases half_contains h.2 with hbot|htop
    · exact ia ha ⟨hl,hbot⟩
    · exact ic hc ⟨hl,htop⟩
    · exact ib hb ⟨hr,hbot⟩
    · exact id hd ⟨hr,htop⟩

theorem diameter_of_cover {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (pos : ∀ j,0 ≤ M j)
    (cert : Covered n M K root) (p : ℂ[X]) (hp : p.Monic) (hn : 0<n) (hd : p.natDegree=n)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ (M j:ℝ)) (hK : 0 ≤ K) :
    diam (criticalValues p) ≤ (K:ℝ) := by
  obtain ⟨tree,ok⟩ := cert
  apply critical_diameter_le_of_ratio_cover p hp n hn hd _ cap _ (by exact_mod_cast hK)
  intro t ht
  by_cases h : 0 ≤ t.im
  · exact tree.sound pos ok t ht (root_contains ht h)
  · apply boundsAt_conj
    have hc : ‖star t‖ ≤ 1 := by simpa only [norm_star] using ht
    exact tree.sound pos ok (star t) hc (root_contains hc (by
      simpa only [Complex.star_def,Complex.conj_im,neg_nonneg] using (le_of_not_ge h)))

end
end EHP.Certificates.CriticalPair

namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair





def caps : ℕ → ℚ
  | 1 => 470/1000
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 7 caps Limit box

end EHP.Certificates.SepticCriticalPairs.SmallTop

namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221010 : BoxCovered ⟨⟨-2816,-2688⟩,⟨3072,3136⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3807,2417,-1235,1744,-3674⟩) (.leaf ⟨3808,2463,-1206,1712,-3683⟩) (.outside) (.leaf ⟨3803,2448,-1184,1717,-3699⟩)) (.outside) (.branch (.outside) (.leaf ⟨3799,2434,-1161,1721,-3714⟩) (.outside) (.outside))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221011 : BoxCovered ⟨⟨-2688,-2560⟩,⟨3072,3136⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3808,2509,-1176,1680,-3692⟩) (.leaf ⟨3809,2555,-1145,1648,-3702⟩) (.leaf ⟨3804,2493,-1154,1685,-3708⟩) (.leaf ⟨3804,2539,-1122,1653,-3717⟩)) (.leaf ⟨3875,2615,-1085,1603,-3725⟩) (.branch (.leaf ⟨3799,2478,-1131,1690,-3724⟩) (.leaf ⟨3800,2523,-1100,1658,-3733⟩) (.leaf ⟨3795,2463,-1109,1694,-3739⟩) (.leaf ⟨3795,2507,-1078,1663,-3749⟩)) (.leaf ⟨3866,2581,-1040,1614,-3757⟩)) (.branch (.leaf ⟨3874,2705,-1015,1539,-3747⟩) (.leaf ⟨3874,2795,-940,1476,-3772⟩) (.leaf ⟨3865,2669,-970,1551,-3779⟩) (.leaf ⟨3864,2756,-896,1489,-3803⟩)) (.branch (.leaf ⟨3857,2462,-1061,1686,-3767⟩) (.leaf ⟨3856,2548,-997,1624,-3788⟩) (.outside) (.leaf ⟨3847,2514,-954,1635,-3818⟩)) (.branch (.leaf ⟨3856,2633,-927,1563,-3810⟩) (.leaf ⟨3854,2717,-853,1501,-3834⟩) (.leaf ⟨3846,2597,-885,1574,-3840⟩) (.leaf ⟨3845,2679,-812,1514,-3864⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221012 : BoxCovered ⟨⟨-2816,-2688⟩,⟨3136,3200⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221013 : BoxCovered ⟨⟨-2688,-2560⟩,⟨3136,3200⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3838,2481,-913,1646,-3848⟩) (.outside) (.outside)) (.branch (.leaf ⟨3837,2562,-845,1586,-3870⟩) (.leaf ⟨3835,2641,-772,1526,-3894⟩) (.leaf ⟨3827,2526,-805,1597,-3900⟩) (.leaf ⟨3826,2603,-733,1539,-3924⟩)) (.outside) (.branch (.leaf ⟨3818,2491,-767,1609,-3929⟩) (.leaf ⟨3817,2566,-695,1551,-3953⟩) (.outside) (.leaf ⟨3807,2529,-658,1563,-3981⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221100 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3072,3136⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3872,2883,-859,1413,-3798⟩) (.leaf ⟨3871,2971,-774,1350,-3827⟩) (.leaf ⟨3863,2842,-816,1426,-3829⟩) (.leaf ⟨3861,2927,-731,1364,-3858⟩)) (.branch (.leaf ⟨3870,3057,-682,1287,-3857⟩) (.leaf ⟨3868,3141,-585,1225,-3890⟩) (.leaf ⟨3860,3010,-640,1303,-3888⟩) (.leaf ⟨3858,3092,-544,1242,-3921⟩)) (.branch (.leaf ⟨3853,2801,-774,1440,-3860⟩) (.leaf ⟨3851,2883,-689,1379,-3888⟩) (.leaf ⟨3843,2760,-733,1453,-3890⟩) (.leaf ⟨3842,2840,-649,1394,-3918⟩)) (.branch (.leaf ⟨3850,2964,-600,1319,-3919⟩) (.leaf ⟨3848,3043,-505,1259,-3951⟩) (.leaf ⟨3840,2918,-561,1334,-3948⟩) (.leaf ⟨3838,2994,-467,1275,-3981⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221101 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3072,3136⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3866,3223,-483,1164,-3926⟩) (.leaf ⟨3864,3303,-375,1103,-3963⟩) (.leaf ⟨3856,3171,-443,1182,-3956⟩) (.leaf ⟨3853,3248,-336,1122,-3993⟩)) (.branch (.leaf ⟨3862,3381,-261,1043,-4003⟩) (.leaf ⟨3859,3455,-141,984,-4045⟩) (.leaf ⟨3851,3323,-224,1064,-4032⟩) (.leaf ⟨3849,3394,-106,1006,-4074⟩)) (.branch (.leaf ⟨3845,3119,-405,1199,-3986⟩) (.leaf ⟨3843,3194,-299,1141,-4022⟩) (.leaf ⟨3835,3068,-368,1217,-4015⟩) (.leaf ⟨3833,3140,-263,1160,-4051⟩)) (.branch (.leaf ⟨3841,3265,-188,1084,-4061⟩) (.leaf ⟨3838,3334,-72,1027,-4102⟩) (.leaf ⟨3830,3209,-154,1103,-4089⟩) (.leaf ⟨3828,3275,-39,1048,-4130⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221102 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3136,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3834,2720,-693,1467,-3920⟩) (.leaf ⟨3832,2797,-610,1408,-3948⟩) (.leaf ⟨3824,2680,-655,1480,-3950⟩) (.leaf ⟨3822,2754,-573,1422,-3977⟩)) (.branch (.leaf ⟨3830,2872,-523,1350,-3978⟩) (.leaf ⟨3828,2946,-430,1292,-4010⟩) (.leaf ⟨3820,2827,-486,1365,-4007⟩) (.leaf ⟨3818,2899,-394,1308,-4038⟩)) (.branch (.leaf ⟨3815,2640,-618,1494,-3978⟩) (.leaf ⟨3813,2712,-536,1437,-4006⟩) (.leaf ⟨3806,2601,-582,1507,-4007⟩) (.leaf ⟨3803,2671,-501,1451,-4034⟩)) (.branch (.leaf ⟨3811,2783,-450,1380,-4035⟩) (.leaf ⟨3808,2852,-359,1324,-4066⟩) (.leaf ⟨3801,2739,-416,1395,-4063⟩) (.leaf ⟨3798,2805,-326,1340,-4094⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221103 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3136,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3825,3018,-332,1235,-4043⟩) (.leaf ⟨3823,3087,-229,1178,-4079⟩) (.leaf ⟨3816,2968,-297,1252,-4071⟩) (.leaf ⟨3813,3034,-195,1197,-4107⟩)) (.branch (.leaf ⟨3820,3153,-120,1123,-4117⟩) (.leaf ⟨3817,3217,-7,1069,-4157⟩) (.leaf ⟨3810,3098,-89,1142,-4144⟩) (.leaf ⟨3808,3159,23,1089,-4183⟩)) (.branch (.leaf ⟨3805,2918,-264,1269,-4099⟩) (.leaf ⟨3803,2983,-163,1215,-4134⟩) (.leaf ⟨3796,2870,-232,1286,-4126⟩) (.leaf ⟨3793,2931,-133,1233,-4161⟩)) (.branch (.leaf ⟨3800,3044,-58,1161,-4171⟩) (.leaf ⟨3800,3102,52,1109,-4210⟩) (.leaf ⟨3790,2991,-29,1180,-4197⟩) (.leaf ⟨3792,3047,80,1129,-4235⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221110 : BoxCovered ⟨⟨-2304,-2176⟩,⟨3072,3136⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3857,3526,-16,927,-4090⟩) (.leaf ⟨3860,3593,115,871,-4136⟩) (.leaf ⟨3847,3462,18,950,-4118⟩) (.leaf ⟨3851,3526,147,895,-4164⟩)) (.branch (.leaf ⟨3865,3656,252,816,-4185⟩) (.leaf ⟨3869,3715,395,763,-4237⟩) (.leaf ⟨3856,3587,282,841,-4212⟩) (.leaf ⟨3859,3642,422,789,-4263⟩)) (.branch (.leaf ⟨3838,3399,50,972,-4145⟩) (.leaf ⟨3843,3461,178,918,-4191⟩) (.leaf ⟨3829,3337,81,994,-4172⟩) (.leaf ⟨3834,3396,207,941,-4217⟩)) (.branch (.leaf ⟨3846,3518,310,866,-4238⟩) (.leaf ⟨3850,3572,448,815,-4288⟩) (.leaf ⟨3837,3451,337,890,-4264⟩) (.leaf ⟨3841,3502,473,840,-4313⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221111 : BoxCovered ⟨⟨-2176,-2048⟩,⟨3072,3136⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3874,3768,543,712,-4291⟩) (.leaf ⟨3879,3817,697,662,-4347⟩) (.leaf ⟨3864,3693,568,739,-4315⟩) (.leaf ⟨3869,3739,719,691,-4370⟩)) (.leaf ⟨3988,3838,946,608,-4446⟩) (.branch (.leaf ⟨3855,3620,591,766,-4340⟩) (.leaf ⟨3860,3663,740,719,-4394⟩) (.leaf ⟨3846,3548,614,792,-4364⟩) (.leaf ⟨3850,3588,759,746,-4417⟩)) (.leaf ⟨3970,3678,979,666,-4489⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221112 : BoxCovered ⟨⟨-2304,-2176⟩,⟨3136,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3821,3277,111,1016,-4199⟩) (.leaf ⟨3825,3333,235,964,-4243⟩) (.leaf ⟨3812,3217,140,1037,-4225⟩) (.leaf ⟨3816,3270,261,986,-4268⟩)) (.branch (.leaf ⟨3828,3385,363,913,-4289⟩) (.leaf ⟨3832,3433,496,865,-4337⟩) (.leaf ⟨3820,3320,388,937,-4313⟩) (.leaf ⟨3823,3366,519,889,-4361⟩)) (.branch (.leaf ⟨3804,3157,167,1058,-4250⟩) (.leaf ⟨3807,3209,286,1008,-4293⟩) (.leaf ⟨3795,3099,193,1079,-4275⟩) (.leaf ⟨3799,3148,311,1030,-4317⟩)) (.branch (.leaf ⟨3811,3256,411,960,-4337⟩) (.leaf ⟨3814,3300,540,913,-4384⟩) (.leaf ⟨3802,3194,433,982,-4361⟩) (.leaf ⟨3805,3235,560,936,-4407⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221113 : BoxCovered ⟨⟨-2176,-2048⟩,⟨3136,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3836,3477,635,818,-4387⟩) (.leaf ⟨3841,3515,778,772,-4439⟩) (.leaf ⟨3827,3407,655,843,-4410⟩) (.leaf ⟨3832,3443,795,799,-4461⟩)) (.leaf ⟨3953,3524,1008,722,-4531⟩) (.branch (.leaf ⟨3818,3338,673,868,-4432⟩) (.leaf ⟨3822,3372,811,824,-4482⟩) (.leaf ⟨3809,3271,691,892,-4454⟩) (.leaf ⟨3813,3303,826,850,-4503⟩)) (.leaf ⟨3935,3377,1032,776,-4570⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3200,3264⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3796,2562,-547,1520,-4035⟩) (.leaf ⟨3794,2629,-467,1465,-4062⟩) (.leaf ⟨3787,2523,-513,1533,-4062⟩) (.leaf ⟨3784,2588,-434,1478,-4089⟩)) (.branch (.leaf ⟨3791,2695,-383,1410,-4090⟩) (.leaf ⟨3789,2760,-294,1356,-4121⟩) (.leaf ⟨3782,2652,-351,1425,-4117⟩) (.leaf ⟨3779,2714,-263,1371,-4147⟩)) (.branch (.outside) (.leaf ⟨3775,2548,-402,1492,-4116⟩) (.outside) (.outside)) (.branch (.leaf ⟨3772,2610,-320,1439,-4144⟩) (.leaf ⟨3770,2670,-233,1387,-4173⟩) (.leaf ⟨3763,2568,-290,1453,-4170⟩) (.leaf ⟨3760,2625,-204,1402,-4199⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3200,3264⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3786,2822,-201,1303,-4153⟩) (.leaf ⟨3783,2881,-103,1250,-4187⟩) (.leaf ⟨3776,2774,-171,1319,-4179⟩) (.leaf ⟨3773,2831,-74,1268,-4213⟩)) (.branch (.leaf ⟨3780,2938,0,1199,-4223⟩) (.leaf ⟨3783,2992,106,1148,-4260⟩) (.leaf ⟨3772,2886,27,1217,-4248⟩) (.leaf ⟨3775,2937,132,1167,-4285⟩)) (.branch (.leaf ⟨3766,2727,-142,1335,-4205⟩) (.leaf ⟨3763,2782,-47,1285,-4238⟩) (.leaf ⟨3757,2681,-115,1351,-4230⟩) (.leaf ⟨3753,2734,-21,1302,-4263⟩)) (.branch (.leaf ⟨3764,2835,53,1235,-4273⟩) (.leaf ⟨3767,2884,156,1186,-4309⟩) (.leaf ⟨3755,2784,78,1253,-4297⟩) (.leaf ⟨3759,2831,180,1205,-4333⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3264,3328⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3753,2526,-261,1468,-4195⟩) (.leaf ⟨3750,2582,-177,1417,-4224⟩) (.outside) (.leaf ⟨3741,2539,-150,1432,-4249⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3264,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3747,2635,-88,1367,-4255⟩) (.leaf ⟨3744,2686,5,1318,-4287⟩) (.leaf ⟨3738,2590,-62,1383,-4280⟩) (.leaf ⟨3736,2639,29,1335,-4311⟩)) (.branch (.leaf ⟨3747,2734,101,1270,-4321⟩) (.leaf ⟨3751,2780,202,1223,-4357⟩) (.leaf ⟨3739,2685,124,1287,-4345⟩) (.leaf ⟨3743,2729,224,1241,-4380⟩)) (.branch (.leaf ⟨3728,2546,-38,1398,-4304⟩) (.leaf ⟨3728,2593,52,1351,-4335⟩) (.leaf ⟨3719,2502,-14,1413,-4328⟩) (.leaf ⟨3721,2547,75,1367,-4358⟩)) (.branch (.leaf ⟨3732,2637,146,1304,-4368⟩) (.leaf ⟨3735,2679,244,1259,-4402⟩) (.leaf ⟨3724,2590,167,1321,-4391⟩) (.leaf ⟨3727,2629,263,1276,-4425⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221130 : BoxCovered ⟨⟨-2304,-2176⟩,⟨3200,3264⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3787,3042,218,1099,-4300⟩) (.leaf ⟨3790,3089,334,1051,-4341⟩) (.leaf ⟨3779,2986,242,1119,-4324⟩) (.leaf ⟨3782,3030,356,1072,-4365⟩)) (.branch (.leaf ⟨3793,3132,454,1004,-4384⟩) (.leaf ⟨3797,3171,579,959,-4429⟩) (.leaf ⟨3785,3071,474,1026,-4407⟩) (.leaf ⟨3787,3108,596,982,-4451⟩)) (.branch (.leaf ⟨3770,2930,264,1139,-4348⟩) (.leaf ⟨3773,2973,377,1092,-4388⟩) (.leaf ⟨3762,2876,286,1158,-4371⟩) (.leaf ⟨3765,2916,396,1113,-4410⟩)) (.branch (.leaf ⟨3776,3012,493,1048,-4429⟩) (.leaf ⟨3779,3046,613,1004,-4472⟩) (.leaf ⟨3768,2953,511,1069,-4451⟩) (.leaf ⟨3770,2986,629,1026,-4493⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221131 : BoxCovered ⟨⟨-2176,-2048⟩,⟨3200,3264⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3799,3205,707,916,-4475⟩) (.leaf ⟨3804,3235,840,874,-4524⟩) (.leaf ⟨3790,3140,723,939,-4497⟩) (.leaf ⟨3794,3168,853,899,-4544⟩)) (.leaf ⟨3917,3234,1052,828,-4608⟩) (.branch (.leaf ⟨3781,3077,737,962,-4517⟩) (.leaf ⟨3785,3102,866,922,-4564⟩) (.leaf ⟨3772,3014,751,985,-4537⟩) (.leaf ⟨3776,3038,877,946,-4583⟩)) (.leaf ⟨3900,3098,1068,878,-4645⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221132 : BoxCovered ⟨⟨-2304,-2176⟩,⟨3264,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3754,2822,307,1177,-4394⟩) (.leaf ⟨3756,2860,415,1132,-4432⟩) (.leaf ⟨3745,2769,326,1196,-4416⟩) (.leaf ⟨3748,2806,433,1152,-4454⟩)) (.branch (.leaf ⟨3759,2895,528,1089,-4472⟩) (.leaf ⟨3761,2926,644,1047,-4514⟩) (.leaf ⟨3751,2839,544,1110,-4494⟩) (.leaf ⟨3753,2868,658,1068,-4534⟩)) (.branch (.leaf ⟨3737,2717,345,1214,-4438⟩) (.leaf ⟨3740,2752,450,1171,-4476⟩) (.leaf ⟨3730,2666,363,1232,-4460⟩) (.leaf ⟨3732,2699,466,1190,-4497⟩)) (.branch (.leaf ⟨3742,2783,559,1129,-4514⟩) (.leaf ⟨3744,2810,671,1089,-4554⟩) (.leaf ⟨3734,2728,573,1149,-4535⟩) (.leaf ⟨3736,2754,683,1109,-4574⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221133 : BoxCovered ⟨⟨-2176,-2048⟩,⟨3264,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3764,2953,764,1007,-4557⟩) (.leaf ⟨3767,2975,887,969,-4602⟩) (.leaf ⟨3755,2893,775,1029,-4577⟩) (.leaf ⟨3758,2913,896,991,-4621⟩)) (.leaf ⟨3882,2966,1081,926,-4680⟩) (.branch (.leaf ⟨3746,2833,786,1050,-4596⟩) (.leaf ⟨3749,2852,905,1013,-4639⟩) (.leaf ⟨3737,2775,796,1071,-4615⟩) (.leaf ⟨3740,2793,913,1035,-4657⟩)) (.leaf ⟨3865,2840,1091,972,-4714⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221310 : BoxCovered ⟨⟨-2304,-2176⟩,⟨3328,3392⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3721,2615,380,1250,-4481⟩) (.leaf ⟨3724,2647,482,1209,-4517⟩) (.leaf ⟨3714,2566,396,1268,-4502⟩) (.leaf ⟨3716,2596,496,1227,-4538⟩)) (.branch (.leaf ⟨3726,2675,586,1168,-4555⟩) (.leaf ⟨3727,2699,694,1129,-4593⟩) (.leaf ⟨3718,2622,599,1187,-4574⟩) (.leaf ⟨3719,2644,705,1149,-4612⟩)) (.branch (.leaf ⟨3706,2517,411,1285,-4523⟩) (.leaf ⟨3708,2545,510,1245,-4558⟩) (.leaf ⟨3698,2469,426,1302,-4543⟩) (.leaf ⟨3700,2496,522,1262,-4577⟩)) (.branch (.leaf ⟨3710,2570,611,1206,-4594⟩) (.leaf ⟨3711,2591,715,1168,-4631⟩) (.leaf ⟨3701,2519,622,1224,-4613⟩) (.leaf ⟨3703,2539,724,1187,-4649⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221311 : BoxCovered ⟨⟨-2176,-2048⟩,⟨3328,3392⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3729,2719,806,1092,-4633⟩) (.leaf ⟨3731,2734,920,1056,-4675⟩) (.leaf ⟨3720,2663,814,1112,-4652⟩) (.leaf ⟨3722,2677,926,1076,-4692⟩)) (.leaf ⟨3847,2719,1098,1016,-4747⟩) (.branch (.leaf ⟨3712,2608,822,1131,-4670⟩) (.leaf ⟨3713,2621,932,1097,-4709⟩) (.leaf ⟨3704,2554,829,1151,-4687⟩) (.leaf ⟨3705,2566,937,1117,-4726⟩)) (.leaf ⟨3830,2603,1102,1058,-4778⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221312 : BoxCovered ⟨⟨-2304,-2176⟩,⟨3392,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3690,2422,440,1319,-4563⟩) (.leaf ⟨3692,2448,534,1279,-4597⟩) (.leaf ⟨3683,2376,453,1335,-4583⟩) (.leaf ⟨3684,2400,546,1296,-4616⟩)) (.branch (.leaf ⟨3693,2469,632,1242,-4632⟩) (.leaf ⟨3694,2487,732,1205,-4668⟩) (.leaf ⟨3686,2420,642,1259,-4650⟩) (.leaf ⟨3687,2437,740,1223,-4685⟩)) (.branch (.outside) (.leaf ⟨3677,2353,556,1313,-4635⟩) (.outside) (.outside)) (.branch (.leaf ⟨3678,2372,651,1276,-4668⟩) (.leaf ⟨3678,2387,747,1241,-4703⟩) (.leaf ⟨3670,2325,659,1293,-4686⟩) (.leaf ⟨3671,2339,754,1258,-4720⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221313 : BoxCovered ⟨⟨-2176,-2048⟩,⟨3392,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3695,2501,836,1170,-4705⟩) (.leaf ⟨3696,2512,941,1136,-4743⟩) (.leaf ⟨3687,2450,841,1188,-4722⟩) (.leaf ⟨3688,2459,945,1155,-4759⟩)) (.leaf ⟨3813,2491,1105,1098,-4809⟩) (.branch (.leaf ⟨3679,2399,847,1206,-4738⟩) (.leaf ⟨3679,2407,948,1174,-4775⟩) (.leaf ⟨3671,2349,851,1224,-4755⟩) (.leaf ⟨3671,2356,951,1192,-4791⟩)) (.leaf ⟨3796,2384,1104,1137,-4839⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨3072,3200⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22101 : BoxCovered ⟨⟨-2816,-2560⟩,⟨3072,3200⟩⟩ :=
  covered_branch box221010 box221011 box221012 box221013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨3200,3328⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22103 : BoxCovered ⟨⟨-2816,-2560⟩,⟨3200,3328⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3072,3200⟩⟩ :=
  covered_branch box221100 box221101 box221102 box221103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3072,3200⟩⟩ :=
  covered_branch box221110 box221111 box221112 box221113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3200,3328⟩⟩ :=
  covered_branch box221120 box221121 box221122 box221123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3200,3328⟩⟩ :=
  covered_branch box221130 box221131 box221132 box221133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22130 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.outside) (.leaf ⟨3713,2502,96,1382,-4381⟩) (.outside) (.outside)) (.branch (.leaf ⟨3716,2543,187,1337,-4413⟩) (.leaf ⟨3719,2581,282,1293,-4447⟩) (.leaf ⟨3709,2497,207,1353,-4435⟩) (.leaf ⟨3711,2533,300,1310,-4468⟩)) (.outside) (.branch (.leaf ⟨3701,2451,225,1369,-4457⟩) (.leaf ⟨3704,2486,317,1327,-4489⟩) (.outside) (.leaf ⟨3696,2440,333,1343,-4510⟩))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22131 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3328,3456⟩⟩ :=
  covered_branch box221310 box221311 box221312 box221313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22132 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3456,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22133 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.branch (.outside) (.leaf ⟨3663,2291,760,1275,-4737⟩) (.outside) (.outside)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3663,2301,855,1242,-4771⟩) (.leaf ⟨3663,2306,953,1210,-4806⟩) (.leaf ⟨3656,2253,859,1259,-4788⟩) (.leaf ⟨3655,2257,954,1228,-4822⟩)) (.leaf ⟨3779,2282,1102,1174,-4868⟩) (.branch (.leaf ⟨3648,2206,862,1276,-4804⟩) (.leaf ⟨3647,2209,955,1245,-4837⟩) (.outside) (.leaf ⟨3640,2163,956,1262,-4852⟩)) (.leaf ⟨3763,2183,1098,1210,-4896⟩)) (.outside) (.branch (.outside) (.leaf ⟨3748,2089,1093,1244,-4924⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2210 : BoxCovered ⟨⟨-3072,-2560⟩,⟨3072,3328⟩⟩ :=
  covered_branch box22100 box22101 box22102 box22103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2211 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3072,3328⟩⟩ :=
  covered_branch box22110 box22111 box22112 box22113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2212 : BoxCovered ⟨⟨-3072,-2560⟩,⟨3328,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2213 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3328,3584⟩⟩ :=
  covered_branch box22130 box22131 box22132 box22133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box220 : BoxCovered ⟨⟨-4096,-3072⟩,⟨3072,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2210 box2211 box2212 box2213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box222 : BoxCovered ⟨⟨-4096,-3072⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box223 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22 : BoxCovered ⟨⟨-4096,-2048⟩,⟨3072,4096⟩⟩ :=
  covered_branch box220 box221 box222 box223

end EHP.Certificates.SepticCriticalPairs.SmallTop
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.SmallTop.caps j := by unfold EHP.Certificates.SepticCriticalPairs.SmallTop.caps; split <;> norm_num
  have inside : (⟨⟨-4096,-2048⟩,⟨3072,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.SmallTop.box22
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.SmallTop.caps, Finset.sum_range_succ] at h ⊢
  exact h

