import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recovering the local Hecke identity from the cusp differential

The logarithm of an arc in the reduction kernel has integral coefficients.
Comparing the resulting congruences to the Hecke recurrence gives the
geometric operator equation. Its determinant detects a wrong eigenvalue
even at supersingular primes and when the differential scale is divisible
by p. The geometric lemmas adapt the local arguments by @drdedge.
-/

namespace LocalArc
open IsDedekindDomain NumberField Rat.HeightOneSpectrum
namespace ESGood



/-
# The Frobenius equation via translated fibers

Compare x(F(P)) and x(P+A) for A not equal to its inverse. The two
translated fibers of F−1 and F+1 have 2q+2 distinct points between them.
A polynomial graph through them meets the curve additionally at A twice.
The ideal class of this intersection gives a sum identity, including when
A itself occurs in one of the fibers. Applying it to A = F²(T)−T yields
the trace formula by surjectivity of doubling, also in characteristic two.
-/
noncomputable section
namespace TraceEq
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Polynomial
open scoped Classical nonZeroDivisors
section
variable {K : Type} [Field K] (W : Affine K)

open Ideal
lemma pairMul {R : Type} [CommRing R] (a b y r : R)
    (hc : IsCoprime a r) (h : r*y ∈ Ideal.span {a,y} * Ideal.span {b,y}) :
    Ideal.span {a,y} * Ideal.span {b,y} = Ideal.span {a*b,y} := by
  have ay : a*y ∈ Ideal.span {a,y} * Ideal.span {b,y} :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  obtain ⟨s,t,st⟩ := hc
  have hy : y ∈ Ideal.span {a,y} * Ideal.span {b,y} := by
    have e : y = s*(a*y)+t*(r*y) := by rw [← mul_assoc,← mul_assoc,← add_mul,st,one_mul]
    have m := Ideal.add_mem _ (Ideal.mul_mem_left _ s ay) (Ideal.mul_mem_left _ t h)
    rwa [← e] at m
  refine le_antisymm ?_ ?_
  · rw [span_pair_mul_span_pair]
    have hy' : y ∈ Ideal.span {a*b,y} := Ideal.subset_span (by simp)
    rw [span_le]
    rintro x (rfl|rfl|rfl|h)
    · exact subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ hy'
    · exact Ideal.mul_mem_right _ _ hy'
    · have : x = y*y := h
      rw [this]; exact Ideal.mul_mem_left _ _ hy'
  · rw [span_insert, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
    exact ⟨Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)),hy⟩

def ev : K[X] →+* W.CoordinateRing := (CoordinateRing.mk W).comp Polynomial.C

def sectionIdeal (f p : K[X]) := Ideal.span {ev W p, YClass W f}

lemma eqJoint (f : K[X]) (a : K) :
    XYIdeal W a (C (f.eval a)) = sectionIdeal W f (X-C a) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := a)
  have e : YClass W (C (f.eval a)) = YClass W f + ev W (X-C a) * ev W q := by
    rw [← map_mul,← hq]
    simp only [YClass,ev,RingHom.comp_apply,map_sub]
    ring
  rw [XYIdeal,e]
  exact Ideal.span_pair_add_left_mul _ _ _

def inter (f : K[X]) := f^2 + (C W.a₁ * X+C W.a₃)*f -
  (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆)

def tangent (f : K[X]) := 2*f+(C W.a₁ * X+C W.a₃)

lemma curveEq (f : K[X]) :
    ev W (inter W f) = -(YClass W f + ev W (tangent W f))*YClass W f := by
  have e : CoordinateRing.mk W W.polynomial = 0 := AdjoinRoot.mk_self
  simp only [Affine.polynomial,ev,inter,YClass,tangent,RingHom.comp_apply,map_sub,map_add,map_mul,map_pow,map_ofNat] at *
  linear_combination e

lemma copEv (p : K[X]) (a : K) (ha : p.eval a ≠ 0) :
    IsCoprime (ev W (X-C a)) (ev W p) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  apply IsCoprime.map _ (ev W)
  refine ⟨-q*C (p.eval a)⁻¹,C (p.eval a)⁻¹,?_⟩
  calc
    _ = C (p.eval a)⁻¹ * (p-(X-C a)*q) := by ring
    _ = 1 := by rw [← hq,sub_sub_cancel,← map_mul,inv_mul_cancel₀ ha,map_one]

lemma prodJoint (f p : K[X]) (a : K)
    (dv : (X-C a)*p ∣ inter W f)
    (n : p.eval a ≠ 0 ∨ (tangent W f).eval a ≠ 0) :
    sectionIdeal W f (X-C a) * sectionIdeal W f p = sectionIdeal W f ((X-C a)*p) := by
  unfold sectionIdeal
  rw [map_mul]
  rcases n with n|n
  · apply pairMul _ _ _ _ (copEv W p a n)
    rw [mul_comm]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  apply pairMul _ _ _ _ (copEv W _ _ n)
  obtain ⟨c,hc⟩ := dv
  have e := curveEq W f
  rw [hc,map_mul,map_mul] at e
  rw [show ev W (tangent W f) * YClass W f =
      -((ev W (X-C a)*ev W p)*ev W c) - YClass W f*YClass W f by linear_combination e]
  exact Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_right _ _
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))))
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

lemma principal (f p : K[X]) (c : K) (hc : c ≠ 0) (h : inter W f = C c * p) :
    sectionIdeal W f p = YIdeal W f := by
  have e := curveEq W f
  rw [h,map_mul] at e
  have u : IsUnit (ev W (C c)) := (isUnit_iff_ne_zero.mpr hc).map ((ev W).comp C)
  have d : YClass W f ∣ ev W (C c) * ev W p := ⟨_, e.trans (mul_comm ..)⟩
  rw [u.dvd_mul_left] at d
  rw [sectionIdeal,YIdeal,span_insert,sup_eq_right,span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  exact d

variable {ι : Type} [Fintype ι]
def fac (x : ι → K) (s : Finset ι) := ∏ i ∈ s, (X - C (x i))

lemma facDvd (x : ι → K) (hx : Function.Injective x) (p : K[X]) (h : ∀ i, p.eval (x i) = 0) :
    fac x Finset.univ ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hx.ne hij)))
  · intro i _
    exact dvd_iff_isRoot.mpr (h i)

lemma facEq (x : ι → K) (hx : Function.Injective x) (p : K[X])
    (h : ∀ i, p.eval (x i) = 0) (d : p.natDegree = Fintype.card ι) (hp : p ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ p = C c * fac x Finset.univ := by
  obtain ⟨r,e⟩ := facDvd x hx p h
  have a := (mul_ne_zero_iff.mp (e ▸ hp : fac x Finset.univ*r ≠ 0))
  rw [e,natDegree_mul a.1 a.2] at d
  have df : (fac x Finset.univ).natDegree = Fintype.card ι := by
    unfold fac
    rw [natDegree_prod _ _ (by intros; exact X_sub_C_ne_zero _)]
    simp
  have dr := eq_C_of_natDegree_eq_zero (p := r) (by omega)
  refine ⟨r.coeff 0,fun h => a.2 (by rw [dr,h,map_zero]),?_⟩
  rw [← dr,mul_comm,e]

lemma jointAll (x : ι → K) (hx : Function.Injective x) (f : K[X]) (a : K)
    (ha : (tangent W f).eval a ≠ 0)
    (dvd : fac x Finset.univ * (X-C a)^2 ∣ inter W f)
    (s : Finset ι) :
    (∏ i ∈ s, XYIdeal W (x i) (C (f.eval (x i)))) * (XYIdeal W a (C (f.eval a)))^2 =
      sectionIdeal W f (fac x s * (X-C a)^2) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,fac,one_mul,eqJoint,pow_two]
    apply prodJoint W f (X-C a) a _ (Or.inr ha)
    rw [← pow_two]
    exact dvd_trans (dvd_mul_left _ _) dvd
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_assoc,ih,eqJoint,show fac x (insert i s) =
      (X-C (x i))*fac x s by simp [fac,hi],mul_assoc]
    apply prodJoint
    · rw [← mul_assoc]
      have dh : fac x (insert i s) ∣ fac x Finset.univ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
      rw [show fac x (insert i s) = (X-C (x i))*fac x s by simp [fac,hi]] at dh
      exact dvd_trans (mul_dvd_mul dh (dvd_refl _)) dvd
    by_cases e : x i = a
    · right; rwa [e]
    left
    rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    apply mul_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr e))
    rw [fac,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => by
      rw [eval_sub,eval_X,eval_C]; exact sub_ne_zero.mpr (hx.ne (by rintro rfl; contradiction)))

open FractionalIdeal
lemma idealSum (P : ι → W.Point) (A : W.Point)
    (I : ι → Ideal W.CoordinateRing) (J : Ideal W.CoordinateRing)
    (U : ι → (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ)
    (V : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ)
    (u : ∀ i, (U i).val = I i) (v : V.val = J)
    (p : ∀ i, (Point.toClass (P i)).toMul = ClassGroup.mk W.FunctionField (U i))
    (a : (Point.toClass A).toMul = ClassGroup.mk W.FunctionField V)
    (y : W.CoordinateRing) (hy : y ≠ 0) (e : (∏ i, I i) * J^2 = Ideal.span {y}) :
    (∑ i, P i) + (A+A) = 0 := by
  have coe : ((∏ i, U i)*V^2).val = ((∏ i, I i)*J^2 : Ideal W.CoordinateRing) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,v,coeIdeal_mul,← coeIdeal_pow]
    congr 1
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Units.val_mul,ih,u,coeIdeal_mul]
  apply (Point.toClass_eq_zero _).mp
  rw [map_add,map_add,map_sum]
  apply Additive.toMul.injective
  rw [toMul_add,toMul_add,toMul_sum,toMul_zero]
  simp only [p,a,← map_prod,← map_pow,← map_mul,← pow_two]
  exact (ClassGroup.mk_eq_one_of_coe_ideal coe).mpr ⟨y,hy,e⟩

lemma abel (P : ι → W.Point) (A : W.Point)
    (f : K[X]) (a : K) (x : ι → K) (hx : Function.Injective x)
    (ha : (tangent W f).eval a ≠ 0)
    (aP : ∃ h, A = .some a (f.eval a) h)
    (pt : ∀ i, ∃ h, P i = .some (x i) (f.eval (x i)) h)
    (c : K) (hc : c ≠ 0) (e : inter W f = C c * (fac x Finset.univ * (X-C a)^2)) :
    (∑ i, P i) + (A+A) = 0 := by
  obtain ⟨g,rfl⟩ := aP
  choose h ph using pt
  have dv : fac x Finset.univ * (X-C a)^2 ∣ inter W f := by rw [e]; exact dvd_mul_left _ _
  refine idealSum W P _ _ _ (fun i => XYIdeal' (W := W) (h i)) (XYIdeal' (W := W) g)
    (fun i => XYIdeal'_eq (h i)) (XYIdeal'_eq g) ?_ rfl _ (YClass_ne_zero (W' := W) f) ?_
  · intro i
    rw [ph i]
    rfl
  · exact (jointAll W x hx f a ha dv Finset.univ).trans (principal W f _ c hc e)
end
section
variable {K : Type} [Field K] (W : Affine K)

def c (a b : K) := b - W.negY a b
def L (a b : K) := 3*a^2 + 2*W.a₂*a + W.a₄ - W.a₁*b
def M (a b : K) (q : ℕ) : K[X] :=
  C (c W a b)⁻¹ * (C (L W a b) - (X^q - C a)*(X-C a))
def Fline (a b : K) (q : ℕ) := C b + (X-C a)*M W a b q
def fiber (a b : K) (q : ℕ) := M W a b q ^ 2 + C W.a₁ * M W a b q -
  C W.a₂ - X - C a - X^q

lemma fiberDegree (a b : K) (hc : c W a b ≠ 0) (q : ℕ) (hq : 1 < q) :
    (fiber W a b q).natDegree = 2*q+2 := by
  have dm : (M W a b q).natDegree = q+1 := by
    rw [M,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)),
      ← natDegree_neg,neg_sub]
    have nx : (X^q - C a) ≠ 0 := by
      intro e
      have v := natDegree_X_pow_sub_C (n := q) (r := a)
      rw [e,natDegree_zero] at v
      omega
    have deg := natDegree_mul nx (X_sub_C_ne_zero a)
    rw [natDegree_X_pow_sub_C,natDegree_X_sub_C] at deg
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [deg,natDegree_C]; omega),deg]
  have d₁ := natDegree_C_mul_le W.a₁ (M W a b q)
  have d₂ := natDegree_pow (M W a b q) 2
  have d₃ := natDegree_add_eq_left_of_natDegree_lt (show
    (C W.a₁*M W a b q).natDegree < (M W a b q^2).natDegree by omega)
  rw [fiber,natDegree_sub_eq_left_of_natDegree_lt,natDegree_sub_eq_left_of_natDegree_lt,
    natDegree_sub_eq_left_of_natDegree_lt,natDegree_sub_eq_left_of_natDegree_lt,d₃,d₂,dm]
  all_goals repeat' rw [natDegree_sub_eq_left_of_natDegree_lt]
  all_goals first | omega | simp only [natDegree_X_pow,natDegree_X,natDegree_C,d₃,d₂,dm]; omega

lemma fiberInter (a b : K) (hab : W.Equation a b) (hc : c W a b ≠ 0) (q : ℕ) :
    inter W (Fline W a b q) = fiber W a b q * (X-C a)^2 := by
  have cm : C (c W a b) * M W a b q = C (L W a b) - (X^q-C a)*(X-C a) := by
    rw [M,← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have eb := congrArg C ((equation_iff ..).mp hab)
  simp only [c,L,negY,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at cm eb
  rw [inter,Fline,fiber]
  linear_combination eb + (X-C a)*cm

lemma lineSlope {a b x y : K} (hab : W.Equation a b) (hc : c W a b ≠ 0)
    (hxy : W.Equation x y) (ne : ¬ (x=a ∧ y = W.negY a b)) (q : ℕ)
    (e : W.addX x a (W.slope x a y b) = x^q) :
    (M W a b q).eval x = W.slope x a y b ∧ (Fline W a b q).eval x = y ∧
      (fiber W a b q).eval x = 0 := by
  have es : y = b+(x-a)*W.slope x a y b := by
    by_cases h : x = a
    · simpa [h] using Y_eq_of_Y_ne hxy hab h (fun g => ne ⟨h,g⟩)
    · rw [slope_of_X_ne h,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]; ring
  have em : (M W a b q).eval x = W.slope x a y b := by
    simp only [M,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
    by_cases h : x = a
    · have t := Y_eq_of_Y_ne hxy hab h (fun g => ne ⟨h,g⟩)
      subst x y
      rw [slope_of_Y_ne rfl (fun g => ne ⟨rfl,g⟩),sub_self,mul_zero,sub_zero]
      exact (div_eq_inv_mul ..).symm
    apply (inv_mul_eq_iff_eq_mul₀ hc).mpr
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [equation_iff] at hab hxy
    rw [es] at hxy
    rw [addX] at e
    unfold c negY L
    linear_combination hab - hxy + (x-a)^2*e
  refine ⟨em,?_,?_⟩
  · simpa only [Fline,eval_add,eval_mul,eval_sub,eval_C,eval_X,em] using es.symm
  · simp only [fiber,eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_pow,em]
    exact sub_eq_zero.mpr e
end
section
variable {K : Type} [Field K] (W : Affine K)

variable {W} {q : ℕ} {F : W.Point →+ W.Point}

def PowX (W : Affine K) (q : ℕ) (F : W.Point →+ W.Point) :=
  ∀ x y (h : W.Nonsingular x y), ∃ y' h', F (.some x y h) = .some (x^q) y' h'

lemma onFiber (powX : PowX W q F) {a b : K} (g : W.Nonsingular a b)
    (hc : c W a b ≠ 0) (P : W.Point)
    (hp : P + .some a b g = F P ∨ P + .some a b g = -F P) :
    ∃ x, (fiber W a b q).eval x = 0 ∧ ∃ h, P = .some x ((Fline W a b q).eval x) h := by
  cases P with
  | zero =>
    change (0:W.Point) + _ = F 0 ∨ (0:W.Point) + _ = -F 0 at hp
    simp [Point.some_ne_zero] at hp
  | some x y h =>
    obtain ⟨z,hz,ez⟩ := powX x y h
    rw [ez,Point.neg_some] at hp
    have ne : ¬(x=a ∧ y=W.negY a b) := by
      rintro ⟨e,t⟩
      rw [Point.add_of_Y_eq e t] at hp
      rcases hp with k|k <;> cases k
    rw [Point.add_some ne] at hp
    have e : W.addX x a (W.slope x a y b) = x^q := by
      rcases hp with k|k <;> exact (Point.some.inj k).1
    obtain ⟨_,ey,hf⟩ := lineSlope W g.1 hc h.1 ne q e
    refine ⟨x,hf,?_⟩
    rw [ey]
    exact ⟨h,rfl⟩

/-- Compare the x-coordinates of F(P) and P+A. Clearing the pole
contributes A twice. The computation allows A to be in a fiber too. -/
lemma intersection {ι : Type} [Fintype ι] (powX : PowX W q F)
    (hq : 1 < q) (P : ι → W.Point) (inj : Function.Injective P) (A : W.Point)
    (na : A ≠ -A) (count : Fintype.card ι = 2*q+2)
    (hp : ∀ i, P i + A = F (P i) ∨ P i + A = -F (P i)) :
    (∑ i, P i) + (A+A) = 0 := by
  cases A with
  | zero => exact (na (neg_zero.symm)).elim
  | some a b g =>
    have hc : c W a b ≠ 0 := by
      intro h
      have ne := sub_eq_zero.mp h
      apply na
      rw [Point.neg_some]
      congr 1
    choose x hx pt using fun i => onFiber powX g hc (P i) (hp i)
    have ix : Function.Injective x := by
      intro i j e
      apply inj
      obtain ⟨hi,pi⟩ := pt i
      obtain ⟨hj,pj⟩ := pt j
      rw [pi,pj]
      congr 1
      · rw [e]
    have deg := fiberDegree W a b hc q hq
    have hn : fiber W a b q ≠ 0 := by
      intro he
      rw [he,natDegree_zero] at deg
      omega
    obtain ⟨u,hu,he⟩ := facEq x ix _ hx (deg.trans count.symm) hn
    have ea : (Fline W a b q).eval a = b := by simp [Fline]
    refine abel W P _ (Fline W a b q) a x ix ?_ ?_ pt u hu ?_
    · rw [tangent,eval_add,eval_mul,eval_ofNat,ea,eval_add,eval_mul,eval_C,eval_X,eval_C]
      convert hc using 1
      unfold c negY
      ring
    · rw [ea]
      exact ⟨g,rfl⟩
    · rw [fiberInter W a b g.1 hc,he,mul_assoc]
end
section
variable {K : Type} [Field K] (W : Affine K)

variable [W.IsElliptic] [IsAlgClosed K]

lemma existsOrdinate (x : K) : ∃ y, W.Nonsingular x y := by
  let p : K[X] := X^2+C (W.a₁*x+W.a₃)*X-C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
  have dp : p.degree = 2 := by unfold p; compute_degree!
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (by rw [dp]; norm_num)
  refine ⟨y,(equation_iff_nonsingular ..).mp ?_⟩
  simp [p,IsRoot.def] at hy
  rw [equation_iff']
  linear_combination hy

omit [IsAlgClosed K] [W.IsElliptic] in
lemma doubleEq {x y : K} (h : W.Equation x y) (a : K) :
    (L W x y)^2 + W.a₁*(L W x y)*c W x y - (W.a₂+2*x+a)*(c W x y)^2 =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ - a*(4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆) := by
  rw [equation_iff] at h
  simp only [L,c,negY,b₂,b₄,b₆,b₈]
  linear_combination -(W.a₁^2+4*W.a₂+8*x+4*a)*h

lemma doublePreimage (P : W.Point) : ∃ Q, Q+Q = P := by
  cases P with
  | zero => exact ⟨0,zero_add _⟩
  | some a b g =>
    let p : K[X] := X^4-C W.b₄*X^2-2*C W.b₆*X-C W.b₈-
      C a*(4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆)
    have dp : p.degree = 4 := by unfold p; compute_degree!
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by rw [dp]; norm_num)
    obtain ⟨y,h⟩ := existsOrdinate W x
    have e := doubleEq W h.1 a
    simp only [p,IsRoot.def,eval_sub,eval_mul,eval_X,eval_C,eval_pow,eval_add,eval_ofNat] at hx
    rw [hx] at e
    have hn : c W x y ≠ 0 := by
      intro he
      rw [he] at e
      have nz : L W x y = 0 := by simpa using e
      rcases ((nonsingular_iff ..).mp h).2 with bad|bad
      · apply bad
        unfold L at nz
        linear_combination -nz
      · exact bad (sub_eq_zero.mp he)
    have ne : y ≠ W.negY x y := sub_ne_zero.mp hn
    have ex : W.addX x x (W.slope x x y y) = a := by
      rw [slope_of_Y_ne rfl ne,addX]
      change (L W x y/c W x y)^2 + W.a₁*(L W x y/c W x y)-W.a₂-x-x = a
      field_simp
      linear_combination e
    let Q : W.Point := .some x y h
    have ht : Q+Q = .some a b g ∨ Q+Q = -(.some a b g : W.Point) := by
      unfold Q
      rw [Point.add_some (fun t => ne t.2)]
      exact Point.X_eq_iff.mp ex
    rcases ht with t|t
    · exact ⟨Q,t⟩
    · exact ⟨-Q,by rw [← neg_add,t,neg_neg]⟩

lemma nonPeriodic {q : ℕ} {F : W.Point →+ W.Point} (powX : PowX W q F) (hq : 1 < q) :
    ∃ P, F (F P) ≠ P := by
  have nq : 1 < q*q := by nlinarith
  have inf : Infinite K := inferInstance
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset
    (X^(q*q)-X : K[X]).roots.toFinset
  obtain ⟨y,h⟩ := existsOrdinate W x
  refine ⟨.some x y h,?_⟩
  obtain ⟨z,g,e⟩ := powX x y h
  obtain ⟨w,t,d⟩ := powX _ _ g
  rw [e,d]
  intro he
  apply hx
  rw [Multiset.mem_toFinset,mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K nq)]
  simp only [IsRoot.def,eval_sub,eval_X,eval_pow,sub_eq_zero,pow_mul]
  exact (Point.some.inj he).1
end
section
variable {K : Type} [Field K] (W : Affine K)

section Groups
variable {G : Type} [AddCommGroup G]

/-- On a 2-divisible group it suffices to compare doubled values away from
the kernel of a nonzero homomorphism. -/
lemma extend (A E : G →+ G) (half : ∀ x : G, ∃ y, y+y=x) (hn : ∃ x, A x ≠ 0)
    (B : G) (h : ∀ x, A x ≠ -A x → B + (E x+E x) = 0) : ∀ x, E x = 0 := by
  let D := A+A
  have test (x) (hx : D x ≠ 0) : B + (E x + E x) = 0 := by
    apply h
    intro eq
    apply hx
    change A x + A x = 0
    exact eq_neg_iff_add_eq_zero.mp eq
  have find (x) : ∃ t, D t ≠ 0 ∧ D (t+x) ≠ 0 := by
    by_cases hx : D x = 0
    · obtain ⟨z,hz⟩ := hn
      obtain ⟨u,rfl⟩ := half z
      rw [map_add] at hz
      refine ⟨u,hz,?_⟩
      rw [map_add,hx,add_zero]
      exact hz
    by_cases hh : D (x+x) = 0
    · obtain ⟨u,hu⟩ := half x
      refine ⟨u,?_,?_⟩
      · intro e
        exact hx (by rw [← hu,map_add,e,zero_add])
      · intro e
        have h' : D ((u+x)+(u+x)) = 0 := by rw [map_add,e,zero_add]
        rw [show (u+x)+(u+x) = (u+u)+(x+x) by abel,hu,map_add,hh,add_zero] at h'
        exact hx h'
    exact ⟨x,hx,hh⟩
  intro x
  obtain ⟨u,rfl⟩ := half x
  obtain ⟨t,ht,htu⟩ := find u
  have e := add_left_cancel ((test _ htu).trans (test _ ht).symm)
  rw [map_add,add_add_add_comm] at e
  rw [map_add]
  exact add_left_cancel (e.trans (add_zero _).symm)

abbrev Plus (F : G →+ G) := {P // F P = P}
abbrev Minus (F : G →+ G) := {P // F P = -P}

def shifted (F : G →+ G) (P : G) : Plus F ⊕ Minus F → G
  | .inl x => x.val + (F P + P)
  | .inr x => x.val + (P - F P)

lemma leftShift (F : G →+ G) (P : G) (x : Plus F) :
    shifted F P (.inl x) + (F (F P) - P) = F (shifted F P (.inl x)) := by
  simp only [shifted,map_add,x.property]
  abel

lemma rightShift (F : G →+ G) (P : G) (x : Minus F) :
    shifted F P (.inr x) + (F (F P) - P) = -F (shifted F P (.inr x)) := by
  simp only [shifted,map_add,map_sub,x.property]
  abel

lemma injShift (F : G →+ G) (inj : Function.Injective F) (P : G)
    (h : F (F P)-P ≠ -(F (F P)-P)) : Function.Injective (shifted F P) := by
  have cross (x : Plus F) (y : Minus F) : shifted F P (.inl x) ≠ shifted F P (.inr y) := by
    intro e
    have a := leftShift F P x
    rw [e] at a
    have b := a.symm.trans (rightShift F P y)
    have d := inj (b.trans (map_neg F _).symm)
    apply h
    apply add_left_cancel (a := shifted F P (.inr y))
    nth_rw 2 [d]
    rw [← neg_add,a,b.symm]
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Subtype.ext (add_right_cancel e))
  · exact (cross _ _ e).elim
  · exact (cross _ _ e.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (add_right_cancel e))

lemma traceCalc (x y z B : G) (q n m : ℕ) (ct : n+m = 2*q+2)
    (h : B + (n • (y+x) + m • (x-y)) + ((z-x)+(z-x)) = 0) :
    B + ((z+(q:ℤ) • x - ((q:ℤ)+1-n) • y) + (z+(q:ℤ) • x - ((q:ℤ)+1-n) • y)) = 0 := by
  have em : (m:ℤ) = 2*(q:ℤ)+2-n := by omega
  rw [← Nat.cast_smul_eq_nsmul ℤ,← Nat.cast_smul_eq_nsmul ℤ m,em] at h
  rw [← h]
  simp only [add_smul,sub_smul,mul_smul,one_smul,two_smul,smul_add,smul_sub]
  abel

end Groups

lemma relation [W.IsElliptic] [IsAlgClosed K] (F : W.Point →+ W.Point) (q : ℕ)
    (hq : 1 < q) (powX : PowX W q F) (inj : Function.Injective F)
    [Fintype (Plus F)] [Fintype (Minus F)]
    (ct : Fintype.card (Plus F)+Fintype.card (Minus F) = 2*q+2) (P : W.Point) :
    F (F P) + (q:ℤ) • P = ((q:ℤ)+1-Fintype.card (Plus F)) • F P := by
  let A := F.comp F - AddMonoidHom.id _
  let E := F.comp F + (q:ℤ) • AddMonoidHom.id _ - ((q:ℤ)+1-Fintype.card (Plus F)) • F
  let B := (∑ i : Plus F, i.val) + ∑ i : Minus F, i.val
  have hn : ∃ x, A x ≠ 0 := by
    obtain ⟨x,hx⟩ := nonPeriodic W powX hq
    exact ⟨x,sub_ne_zero.mpr hx⟩
  apply sub_eq_zero.mp
  refine extend A E (doublePreimage W) hn B ?_ P
  intro x hx
  have t := intersection powX hq (shifted F x) (injShift F inj x hx)
    (F (F x)-x) hx (by rwa [Fintype.card_sum])
    (by rintro (i|i); exact Or.inl (leftShift _ _ _); exact Or.inr (rightShift _ _ _))
  rw [Fintype.sum_sum_type] at t
  simp only [shifted] at t
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Finset.card_univ] at t
  conv at t => lhs; lhs; rw [add_add_add_comm]
  exact traceCalc x (F x) (F (F x)) B _ _ _ ct t
end
section
variable {K : Type} [Field K] (W : Affine K)

section Counts
variable {G β : Type} [AddCommGroup G] (F : G →+ G)

def unpack : Plus F ⊕ Minus F → G
  | .inl p => p.val
  | .inr p => p.val

lemma countTwo (π : Plus F ⊕ Minus F → β) (b : β) (P : G)
    (hp : F P = P ∨ F P = -P)
    (hπ : ∀ i, π i = b ↔ unpack F i = P ∨ unpack F i = -P) :
    Nat.card {i // π i = b} = 2 := by
  have pair (x y : Plus F ⊕ Minus F) (ne : x ≠ y) (hx : unpack F x = P)
      (hy : unpack F y = -P)
      (cover : ∀ i, π i = b → i = x ∨ i = y) : Nat.card {i // π i = b} = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨⟨x,(hπ x).mpr (Or.inl hx)⟩,⟨y,(hπ y).mpr (Or.inr hy)⟩,
      fun e => ne (congrArg Subtype.val e),?_⟩
    ext i
    simpa [Subtype.ext_iff] using cover i.val i.property
  by_cases t : P = -P
  · have a : F P = P := hp.elim id (fun e => e.trans t.symm)
    apply pair (.inl ⟨P,a⟩) (.inr ⟨P,a.trans t⟩) (by simp) rfl t
    intro i h
    have e := ((hπ i).mp h).elim id (fun u => u.trans t.symm)
    cases i with
    | inl j => exact Or.inl (congrArg Sum.inl (Subtype.ext e))
    | inr j => exact Or.inr (congrArg Sum.inr (Subtype.ext e))
  rcases hp with a|a
  · apply pair (.inl ⟨P,a⟩) (.inl ⟨-P,by rw [map_neg,a]⟩)
      (fun e => t (congrArg Subtype.val (Sum.inl.inj e))) rfl rfl
    intro i h
    have e := (hπ i).mp h
    cases i with
    | inl j => exact e.imp (fun w => congrArg Sum.inl (Subtype.ext w)) (fun w => congrArg Sum.inl (Subtype.ext w))
    | inr j =>
      have d := j.property
      change j.val = P ∨ j.val = -P at e
      rcases e with u|u
      · rw [u,a] at d; contradiction
      · rw [u,map_neg,a,neg_neg] at d; exact (t d.symm).elim
  · apply pair (.inr ⟨P,a⟩) (.inr ⟨-P,by rw [map_neg,a]⟩)
      (fun e => t (congrArg Subtype.val (Sum.inr.inj e))) rfl rfl
    intro i h
    have e := (hπ i).mp h
    cases i with
    | inr j => exact e.imp (fun w => congrArg Sum.inr (Subtype.ext w)) (fun w => congrArg Sum.inr (Subtype.ext w))
    | inl j =>
      have d := j.property
      change j.val = P ∨ j.val = -P at e
      rcases e with u|u
      · rw [u,a] at d; exact (t d.symm).elim
      · rw [u,map_neg,a,neg_neg] at d; contradiction

lemma countAll [Fintype β] (π : Plus F ⊕ Minus F → β)
    (h : ∀ b, Nat.card {i // π i = b} = 2) :
    Nat.card (Plus F ⊕ Minus F) = 2*Fintype.card β := by
  have fin (b : β) : Finite {i // π i = b} := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π),Nat.card_sigma]
  simp [h,mul_comm]

end Counts

variable {W}
def abscissa : W.Point → Option K
  | .zero => none
  | .some x _ _ => some x

lemma projEq (P Q : W.Point) : abscissa P = abscissa Q ↔ P = Q ∨ P = -Q := by
  cases P <;> cases Q
  · simp [abscissa]
  · simp [abscissa,Point.neg_some]
  · change _ ↔ _ = (0:W.Point) ∨ _ = -(0:W.Point)
    simp [abscissa,Point.some_ne_zero]
  · exact Option.some.injEq .. |>.to_iff.trans Point.X_eq_iff

variable {k : Type} [Field k] [Fintype k] [Algebra k K]

lemma ratPow (x : K) (h : x^Fintype.card k = x) : ∃ z : k, algebraMap k K z = x := by
  let p : k[X] := X ^ Fintype.card k - X
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have sp : p.Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k hq,← Finset.card_def,Finset.card_univ]
  have mem : x ∈ (p.map (algebraMap k K)).roots := by
    rw [show p.map (algebraMap k K) = X^Fintype.card k-X by simp [p],
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K hq)]
    simp [IsRoot.def,h]
  rw [sp.roots_map,Multiset.mem_map] at mem
  obtain ⟨z,_,e⟩ := mem
  exact ⟨z,e⟩
end
variable {K : Type} [Field K] (W : Affine K)

variable {k : Type} [Field k] [Fintype k] [Algebra k K]
variable {W}

lemma signedCount [W.IsElliptic] [IsAlgClosed K] (F : W.Point →+ W.Point)
    (h : PowX W (Fintype.card k) F) :
    Nat.card (Plus F ⊕ Minus F) = 2 * (Fintype.card k+1) := by
  let i := algebraMap k K
  have hi : Function.Injective (Option.map i) := by
    rintro (_|x) (_|y) e <;> simp [i] at *
    exact e
  have aux (j : Plus F ⊕ Minus F) :
      ∃ z : Option k, Option.map i z = abscissa (unpack F j) := by
    have hj : F (unpack F j) = unpack F j ∨ F (unpack F j) = -unpack F j := by
      cases j with
      | inl p => exact Or.inl p.property
      | inr p => exact Or.inr p.property
    generalize unpack F j = p at *
    cases p with
    | zero => exact ⟨none,rfl⟩
    | some x y g =>
      obtain ⟨b,g',e⟩ := h x y g
      rw [e,Point.neg_some] at hj
      have t : x^Fintype.card k = x := by rcases hj with u|u <;> exact (Point.some.inj u).1
      obtain ⟨z,hz⟩ := ratPow x t
      exact ⟨some z,congrArg some hz⟩
  choose π hp using aux
  rw [← Fintype.card_option]
  apply countAll F π
  intro z
  have mk : ∃ P : W.Point, abscissa P = Option.map i z ∧ abscissa (F P) = abscissa P := by
    cases z with
    | none => exact ⟨0,rfl,by rw [map_zero]⟩
    | some a =>
      obtain ⟨b,g⟩ := existsOrdinate W (i a)
      obtain ⟨b',g',e⟩ := h (i a) b g
      refine ⟨.some (i a) b g,rfl,?_⟩
      rw [e]
      exact congrArg some (by rw [← map_pow,FiniteField.pow_card])
  obtain ⟨P,hP,e⟩ := mk
  apply countTwo F π z P ((projEq ..).mp e)
  intro j
  rw [← projEq,hP,← hp,hi.eq_iff]

def inc (D : Affine k) : D.Point → (D.baseChange K).Point
  | .zero => .zero
  | .some x y g => .some _ _ ((D.map_nonsingular (algebraMap k K).injective x y).mpr g)

lemma fixedCard (D : Affine k) :
    let F := Point.map (W' := D) (FiniteField.frobeniusAlgHom k K)
    Nat.card (Plus F) = Nat.card D.Point := by
  intro F
  have hf (P : D.Point) : F (inc (K := K) D P) = inc D P := by
    cases P with
    | zero => rfl
    | some x y g =>
      erw [inc,Point.map_some]
      congr 1 <;> exact AlgHom.commutes _ _
  let j : D.Point → Plus F := fun P => ⟨_,hf P⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective j ?_)
  constructor
  · intro P Q h
    have e : inc (K := K) D P = inc D Q := congrArg Subtype.val h
    cases P <;> cases Q <;> simp [inc] at e ⊢
    simpa using Point.some.inj e
  · rintro ⟨P,h⟩
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y g =>
      have e := Point.some.inj (show Point.some _ _ _ = Point.some x y g from h)
      obtain ⟨a,rfl⟩ := ratPow (k := k) x e.1
      obtain ⟨b,rfl⟩ := ratPow (k := k) y e.2
      exact ⟨.some a b ((D.map_nonsingular (algebraMap k K).injective a b).mp g),rfl⟩

end TraceEq
open TraceEq WeierstrassCurve
open scoped Classical

end
end ESGood
namespace ESBad



/-
# Singular fibers in all characteristics

The local valuation and tangent polynomial lemmas follow
`proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H1.lean`,
which credits @mnewlin, @kaleidoKurt and @paulogeyer.

Translate the singularity to the origin and use the pencil of lines through
it. For a line of slope t and tangent roots r,s the coordinate z = 1/(t-r)
has addition law z + w + (r-s)zw. The point at infinity maps to zero.
-/
noncomputable section
namespace SingularFiber
open WeierstrassCurve
open scoped Classical
variable {K : Type} [Field K]

structure Chart (W : WeierstrassCurve K) where
  u : K
  v : K
  r : K
  s : K
  h1 : W.a₁ = -(r+s)
  h2 : W.a₂ = -r*s - 3*u
  h3 : W.a₃ = -2*v - W.a₁*u
  h4 : W.a₄ = W.a₁*v - 3*u^2 - 2*W.a₂*u
  h6 : W.a₆ = v^2 + W.a₁*u*v + W.a₃*v - u^3 - W.a₂*u^2 - W.a₄*u

namespace Chart
variable {W : WeierstrassCurve K} (C : Chart W)

def f (t : K) := (t-C.r)*(t-C.s)

lemma equation (x y : K) :
    W.toAffine.Equation (C.u+x) (C.v+y) ↔
      y^2 - (C.r+C.s)*x*y = x^3 - C.r*C.s*x^2 := by
  rw [Affine.equation_iff, ← sub_eq_zero, ← sub_eq_zero (a := y^2 - _)]
  rw [C.h6, C.h4, C.h3, C.h2, C.h1]
  ring_nf

lemma smooth (x y : K) :
    W.toAffine.Nonsingular (C.u+x) (C.v+y) ↔
      (y^2 - (C.r+C.s)*x*y = x^3 - C.r*C.s*x^2) ∧ x ≠ 0 := by
  rw [Affine.nonsingular_iff', C.equation]
  refine and_congr_right fun he => ⟨?_, ?_⟩
  · rintro h rfl
    have hy : y = 0 := by simpa using he
    subst y
    rw [C.h4, C.h3] at h
    rcases h with h|h <;> exact h (by ring)
  · intro hx
    by_contra! bad
    rw [C.h4, C.h3, C.h2, C.h1] at bad
    apply pow_ne_zero 3 hx
    linear_combination 2 * he - x * bad.1 - y * bad.2

lemma ok (t : K) (h : C.f t ≠ 0) :
    W.toAffine.Nonsingular (C.u+C.f t) (C.v+t*C.f t) := by
  rw [C.smooth]
  exact ⟨by unfold f; ring, h⟩

def pt (t : K) (h : C.f t ≠ 0) : W.toAffine.Point :=
  .some _ _ (C.ok t h)

lemma cover (P : W.toAffine.Point) :
    P = 0 ∨ ∃ (t : K) (h : C.f t ≠ 0), P = C.pt t h := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    obtain ⟨X, rfl⟩ : ∃ X, x = C.u + X := ⟨x-C.u, by ring⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, y = C.v + Y := ⟨y-C.v, by ring⟩
    obtain ⟨he, hx⟩ := (C.smooth X Y).mp h
    have hf : C.f (Y/X) = X := by
      unfold f
      field_simp
      linear_combination he
    refine ⟨Y/X, hf.symm ▸ hx, ?_⟩
    unfold pt
    congr 1 <;> simp [hf, div_mul_cancel₀ _ hx]

def z : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => (x-C.u)/(y-C.v-C.r*(x-C.u))

lemma zpt (t : K) (h : C.f t ≠ 0) : C.z (C.pt t h) = 1/(t-C.r) := by
  have hn := (mul_ne_zero_iff.mp h).1
  simp only [pt, z, add_sub_cancel_left, ← sub_mul]
  exact (div_eq_div_iff (mul_ne_zero hn h) hn).mpr (by ring)

lemma z_inj : Function.Injective C.z := by
  intro P Q
  rcases C.cover P with rfl|⟨t,h,rfl⟩ <;> rcases C.cover Q with rfl|⟨u,g,rfl⟩
  · exact fun _ => rfl
  · rw [C.zpt]; exact fun e => ((one_div_ne_zero (mul_ne_zero_iff.mp g).1) e.symm).elim
  · rw [C.zpt]; exact fun e => ((one_div_ne_zero (mul_ne_zero_iff.mp h).1) e).elim
  · rw [C.zpt, C.zpt, one_div, one_div, inv_inj, sub_left_inj]
    rintro rfl
    rfl

lemma z_range (a : K) : (∃ P, C.z P = a) ↔ 1 + (C.r-C.s)*a ≠ 0 := by
  constructor
  · rintro ⟨P, rfl⟩
    rcases C.cover P with rfl|⟨t,h,rfl⟩
    · change 1 + _ * (0 : K) ≠ 0
      simp
    · rw [C.zpt]
      obtain ⟨hr,hs⟩ := mul_ne_zero_iff.mp h
      intro he
      field_simp at he
      exact hs (by linear_combination he)
  · intro h
    by_cases ha : a = 0
    · exact ⟨0, ha.symm⟩
    have hf : C.f (1/a+C.r) ≠ 0 := by
      unfold f
      apply mul_ne_zero
      · rw [add_sub_cancel_right]; exact one_div_ne_zero ha
      · intro he
        field_simp at he
        exact h (by linear_combination he)
    exact ⟨C.pt _ hf, by rw [C.zpt, add_sub_cancel_right, one_div_one_div]⟩

lemma vertical (t w : K) (ht : C.f t ≠ 0) (hw : C.f w ≠ 0)
    (hd : t+w-(C.r+C.s) = 0) : C.pt t ht + C.pt w hw = 0 := by
  apply Affine.Point.add_of_Y_eq
  · unfold f
    linear_combination (t-w) * hd
  · rw [Affine.negY, C.h3, C.h1]
    have e : C.f t = C.f w := by unfold f; linear_combination (t-w) * hd
    rw [e]
    linear_combination C.f w * hd

lemma nonvert (t w : K) (ht : C.f t ≠ 0) (hd : t+w-(C.r+C.s) ≠ 0) :
    ¬ (C.u+C.f t = C.u+C.f w ∧
      C.v+t*C.f t = W.toAffine.negY (C.u+C.f w) (C.v+w*C.f w)) := by
  rintro ⟨hx, hy⟩
  rw [Affine.negY, C.h3, C.h1, ← add_left_cancel hx] at hy
  exact mul_ne_zero hd ht (by linear_combination hy)

lemma chord (t w z : K) (ht : C.f t ≠ 0) (hd : t+w-(C.r+C.s) ≠ 0)
    (hz : z * (t+w-(C.r+C.s)) = t*w-C.r*C.s) :
    W.toAffine.slope (C.u+C.f t) (C.u+C.f w) (C.v+t*C.f t) (C.v+w*C.f w) = t+w-z := by
  by_cases hx : C.u+C.f t = C.u+C.f w
  · have he : t = w := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t-w)*(t+w-(C.r+C.s)) = 0 by unfold f at hx; linear_combination hx)).resolve_right hd)
    subst w
    have hny := fun h => C.nonvert t t ht hd ⟨hx,h⟩
    rw [Affine.slope_of_Y_ne hx hny, div_eq_iff (sub_ne_zero.mpr hny),
      Affine.negY, C.h4, C.h3, C.h2, C.h1]
    unfold f
    linear_combination (t-C.r)*(t-C.s) * hz
  · rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    unfold f
    linear_combination (t-w)*hz

lemma sumCoords (t w z : K) (ht : C.f t ≠ 0) (hw : C.f w ≠ 0)
    (hd : t+w-(C.r+C.s) ≠ 0) (hz : z * (t+w-(C.r+C.s)) = t*w-C.r*C.s)
    (hz' : C.f z ≠ 0) : C.pt t ht + C.pt w hw = C.pt z hz' := by
  unfold pt
  rw [Affine.Point.add_some (C.nonvert t w ht hd), Affine.Point.some.injEq]
  rw [C.chord t w z ht hd hz]
  have hx : W.toAffine.addX (C.u+C.f t) (C.u+C.f w) (t+w-z) = C.u+C.f z := by
    rw [Affine.addX, C.h2, C.h1]
    unfold f
    linear_combination -2*hz
  refine ⟨hx, ?_⟩
  rw [Affine.addY, Affine.negAddY, Affine.negY, hx, C.h3, C.h1]
  unfold f
  linear_combination -(t+z-(C.r+C.s))*hz

lemma law (P Q : W.toAffine.Point) :
    C.z (P+Q) = C.z P + C.z Q + (C.r-C.s)*C.z P*C.z Q := by
  rcases C.cover P with rfl|⟨t,ht,rfl⟩
  · simp [z]
  rcases C.cover Q with rfl|⟨w,hw,rfl⟩
  · simp [z]
  obtain ⟨tr, ts⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨wr, ws⟩ := mul_ne_zero_iff.mp hw
  by_cases hd : t+w-(C.r+C.s) = 0
  · rw [C.vertical t w ht hw hd, C.zpt, C.zpt]
    change (0 : K) = _
    field_simp
    linear_combination -hd
  let l := (t*w-C.r*C.s)/(t+w-(C.r+C.s))
  have hz : l * (t+w-(C.r+C.s)) = t*w-C.r*C.s := div_mul_cancel₀ _ hd
  have hz' : C.f l ≠ 0 := by
    apply mul_ne_zero
    · intro h
      exact mul_ne_zero tr wr (by linear_combination (t+w-(C.r+C.s))*h - hz)
    · intro h
      exact mul_ne_zero ts ws (by linear_combination (t+w-(C.r+C.s))*h - hz)
  have hl := (mul_ne_zero_iff.mp hz').1
  rw [C.sumCoords t w l ht hw hd hz hz', C.zpt, C.zpt, C.zpt]
  field_simp
  linear_combination -hz

def cusp (h : C.r = C.s) : W.toAffine.Point ≃+ K where
  toEquiv := Equiv.ofBijective C.z ⟨C.z_inj, fun a => (C.z_range a).mpr (by simp [h])⟩
  map_add' P Q := by change C.z _ = C.z P + C.z Q; simp [law,h]

def tor (P : W.toAffine.Point) := 1+(C.r-C.s)*C.z P

def param (P : W.toAffine.Point) : Additive Kˣ :=
  Additive.ofMul (Units.mk0 (C.tor P) ((C.z_range _).mp ⟨P,rfl⟩))

def node (h : C.r ≠ C.s) : W.toAffine.Point ≃+ Additive Kˣ where
  toEquiv := Equiv.ofBijective C.param (by
    have d := sub_ne_zero.mpr h
    constructor
    · intro P Q e
      have a : C.tor P = C.tor Q := congrArg (fun y : Additive Kˣ => (y.toMul : K)) e
      exact C.z_inj (mul_left_cancel₀ d (add_left_cancel a))
    · intro y
      have a : 1+(C.r-C.s)*(((y.toMul:K)-1)/(C.r-C.s)) = y.toMul := by field_simp; ring
      obtain ⟨P,hP⟩ := (C.z_range _).mpr (a.symm ▸ y.toMul.ne_zero : 1+(C.r-C.s)*(((y.toMul:K)-1)/(C.r-C.s)) ≠ 0)
      refine ⟨P, Additive.toMul.injective (Units.ext ?_)⟩
      change C.tor P = y.toMul
      rwa [tor,hP])
  map_add' P Q := by
    apply Additive.toMul.injective
    apply Units.ext
    change C.tor (P+Q) = C.tor P * C.tor Q
    unfold tor
    rw [law]
    ring

include C in
lemma c4 : W.c₄ = (C.r-C.s)^4 := by
  unfold c₄ b₂ b₄
  rw [C.h4,C.h3,C.h2,C.h1]
  ring

lemma center : 18*W.b₆-W.b₂*W.b₄ = C.u*W.c₄ := by
  unfold c₄ b₆ b₂ b₄
  rw [C.h6,C.h4,C.h3,C.h2,C.h1]
  ring

end Chart

lemma doubleRoot [IsAlgClosed K] (P : Cubic K) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ x z : K, P.b = P.a * -(x+x+z) ∧ P.c = P.a * (x*x+x*z+x*z) ∧
      P.d = P.a * -(x*x*z) := by
  obtain ⟨x,y,z,h⟩ := Multiset.card_eq_three.mp
    ((Cubic.splits_iff_card_roots (φ := RingHom.id K) ha).mp (IsAlgClosed.splits _))
  have bad := mt (Cubic.discr_ne_zero_iff_roots_ne ha h).mpr (not_not.mpr hd)
  obtain ⟨u,w,e⟩ : ∃ u w, (P.map (RingHom.id K)).roots = {u,u,w} := by
    by_cases a : x = y
    · subst y; exact ⟨x,z,h⟩
    by_cases b : x = z
    · subst z; exact ⟨x,y,by rw [h]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; omega⟩
    have : y = z := by by_contra c; exact bad ⟨a,b,c⟩
    subst z
    exact ⟨y,x,by rw [h]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; omega⟩
  exact ⟨u,w,Cubic.b_eq_three_roots ha e,Cubic.c_eq_three_roots ha e,Cubic.d_eq_three_roots ha e⟩

/-- In characteristic two translate the equation directly. Otherwise the
2-torsion cubic has a repeated root, even in characteristic three. -/
lemma singular [IsAlgClosed K] (W : WeierstrassCurve K) (hd : W.Δ = 0) :
    ∃ x y : K, W.a₃ = -2*y-W.a₁*x ∧ W.a₄ = W.a₁*y-3*x^2-2*W.a₂*x ∧
      W.a₆ = y^2+W.a₁*x*y+W.a₃*y-x^3-W.a₂*x^2-W.a₄*x := by
  by_cases h : (2:K) = 0
  · have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
    by_cases a : W.a₁ = 0
    · rw [Δ_of_char_two,a] at hd
      have b : W.a₃ = 0 := by simpa using hd
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq W.a₄ (n := 2) (by decide)
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
        (x^3+W.a₂*x^2+W.a₄*x+W.a₆) (n := 2) (by decide)
      refine ⟨x,y,by simp [a,b,h],?_,?_⟩
      · rw [a]; linear_combination -hx + (2*x^2+W.a₂*x)*h
      · rw [a,b,hy]; ring
    let x := -W.a₃/W.a₁
    let y := (3*x^2+2*W.a₂*x+W.a₄)/W.a₁
    have b : W.a₃ = -2*y-W.a₁*x := by rw [h]; unfold x; field_simp; ring
    have c : W.a₄ = W.a₁*y-3*x^2-2*W.a₂*x := by unfold y; field_simp; ring
    refine ⟨x,y,b,c,?_⟩
    let T : VariableChange K := ⟨1,x,0,y⟩
    have d : (T • W).Δ = 0 := by rw [variableChange_Δ,hd,mul_zero]
    have b' : (T • W).a₃ = 0 := by simp [variableChange_a₃,T,b]; ring
    have c' : (T • W).a₄ = 0 := by simp [variableChange_a₄,T,c]; ring
    have a' : (T • W).a₁ = W.a₁ := by simp [variableChange_a₁,T]
    have four : (4:K) = 0 := by linear_combination 2*h
    rw [Δ_of_char_two,b₈,b',c',a'] at d
    have e : (T • W).a₆ = 0 := by simpa [four,a] using d
    simp [variableChange_a₆,T] at e
    linear_combination e
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    change (4:K) ≠ 0
    rw [show (4:K) = 2^2 by ring]
    exact pow_ne_zero _ h
  obtain ⟨x,z,b,c,d⟩ := doubleRoot _ ha (by rw [twoTorsionPolynomial_discr,hd,mul_zero])
  simp only [twoTorsionPolynomial,b₂,b₄,b₆] at b c d
  refine ⟨x,-(W.a₁*x+W.a₃)/2,?_,?_,?_⟩
  · field_simp; ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 h)
    linear_combination 2*x*b + c - 2*W.a₁ * (div_mul_cancel₀ (-(W.a₁*x+W.a₃)) h)
  · field_simp
    linear_combination x^2*b + x*c + d

open Polynomial
lemma chart [IsAlgClosed K] (W : WeierstrassCurve K) (hd : W.Δ = 0) : Nonempty (Chart W) := by
  obtain ⟨x,y,b,c,d⟩ := singular W hd
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root (X^2+C W.a₁*X-C (W.a₂+3*x))
    (by apply ne_of_eq_of_ne (b := (2 : WithBot ℕ)) <;> first | norm_num1; done | compute_degree!)
  simp [IsRoot.def] at hr
  refine ⟨⟨x,y,r,-W.a₁-r,by ring,?_,b,c,d⟩⟩
  linear_combination -hr
variable {R : Type*} [CommRing R]

/-- The polynomial used in the test for split multiplicative reduction. -/
private noncomputable def tangentPolynomial (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma tangentPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) :
    (tangentPolynomial W).map φ = tangentPolynomial (W.map φ) := by
  simp [tangentPolynomial, map_ofNat]

variable {k : Type} [Field k] [Fintype k] [Algebra k K]
omit [Fintype k] in
lemma descend {p : k[X]} (hp : p.Splits) {r : K}
    (hr : r ∈ (p.map (algebraMap k K)).roots) : ∃ x : k, algebraMap k K x = r := by
  rw [hp.roots_map,Multiset.mem_map] at hr
  obtain ⟨x,_,e⟩ := hr
  exact ⟨x,e⟩

lemma fixed {r : K} (hr : FiniteField.frobeniusAlgHom k K r = r) :
    ∃ x : k, algebraMap k K x = r := by
  have h : 1 < Fintype.card k := Fintype.one_lt_card
  apply descend (p := X^Fintype.card k-X)
  · rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k h,← Finset.card_def,Finset.card_univ]
  · rw [Polynomial.map_sub,Polynomial.map_pow,map_X,
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h)]
    simpa [IsRoot.def,sub_eq_zero] using (show r^Fintype.card k = r from hr)

namespace Chart
lemma factor {W : WeierstrassCurve K} (A : Chart W) :
    tangentPolynomial W = C W.c₄ * (X-C A.r) * (X-C A.s) := by
  have e : 54*W.b₆-3*W.b₂*W.b₄+W.a₂*W.c₄ = -(A.r*A.s*W.c₄) := by
    linear_combination 3*A.center + W.c₄*A.h2
  unfold tangentPolynomial
  rw [e,A.h1]
  simp only [map_neg,map_mul,map_add]
  ring

variable {D : WeierstrassCurve k} (A : Chart (D.baseChange K))
lemma branches (h : D.c₄ ≠ 0) :
    let σ := FiniteField.frobeniusAlgHom k K
    if (tangentPolynomial D).Splits then σ A.r = A.r ∧ σ A.s = A.s
    else σ A.r = A.s ∧ σ A.s = A.r := by
  intro σ
  let i := algebraMap k K
  have fac : (tangentPolynomial D).map i = C (i D.c₄)*(X-C A.r)*(X-C A.s) := by
    rw [tangentPolynomial_map]; simpa only [baseChange,map_c₄] using A.factor
  have hr : A.r ∈ ((tangentPolynomial D).map i).roots := by
    rw [fac,mem_roots (by simp [h,i,X_sub_C_ne_zero])]
    simp [IsRoot.def]
  have sum : σ A.r + σ A.s = A.r + A.s := by
    have e : i D.a₁ = -(A.r+A.s) := A.h1
    have t := σ.commutes D.a₁
    change σ (i D.a₁) = i D.a₁ at t
    simpa only [e,map_neg,map_add,neg_inj] using t
  split
  next hs =>
    obtain ⟨x,hx⟩ := descend hs hr
    have a : σ A.r = A.r := hx ▸ σ.commutes x
    exact ⟨a,by rw [a] at sum; exact add_left_cancel sum⟩
  next hs =>
    have ne : σ A.r ≠ A.r := by
      intro e
      obtain ⟨x,hx⟩ := fixed e
      obtain ⟨y,hy⟩ := fixed (k := k) (r := A.s) (add_left_cancel (by rw [e] at sum; exact sum : A.r + σ A.s = A.r + A.s))
      apply hs
      have eq : tangentPolynomial D = C D.c₄*(X-C x)*(X-C y) := by
        apply Polynomial.map_injective i i.injective
        simp [fac,i,hx,hy]
      rw [eq]
      exact ((Splits.C _).mul (.X_sub_C _)).mul (.X_sub_C _)
    have root := isRoot_of_mem_roots hr
    have t := congrArg (Polynomial.map σ.toRingHom) fac
    rw [Polynomial.map_map,show σ.toRingHom.comp i = i from AlgHom.comp_algebraMap σ] at t
    rw [t] at root
    have a : σ A.r = A.s := by
      have z : A.r = σ A.s := by
        apply Or.resolve_left _ (Ne.symm ne)
        simpa [IsRoot.def,i,h,sub_eq_zero,σ] using root
      rw [← z,add_comm A.r A.s] at sum
      exact add_right_cancel sum
    exact ⟨a,by rw [a,add_comm A.r] at sum; exact add_left_cancel sum⟩

omit [Fintype k] in
-- The center identity recovers u without dividing by 2 or 3. Subtracting
-- the two curve equations then forces the square of the y difference to vanish.
lemma coords (σ : K →ₐ[k] K) (h : D.c₄ ≠ 0) : σ A.u = A.u ∧ σ A.v = A.v := by
  have u := congrArg σ A.center
  simp only [baseChange,map_b₆,map_b₂,map_b₄,map_c₄,map_mul,map_sub,map_ofNat,AlgHom.commutes] at u
  have hu : σ A.u = A.u := by
    apply mul_right_cancel₀ (show algebraMap k K D.c₄ ≠ 0 by simp [h])
    rw [← u]
    simpa only [baseChange,map_b₆,map_b₂,map_b₄,map_c₄] using A.center
  refine ⟨hu,?_⟩
  have d := congrArg σ A.h6
  simp only [baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_add,map_mul,map_sub,
    map_pow,AlgHom.commutes,hu] at d
  have B := A.h3
  have E := A.h6
  simp only [baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] at B E
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  linear_combination E - d - (σ A.v - A.v)*B

omit [Fintype k] in
lemma torMap (σ : K →ₐ[k] K) (h : D.c₄ ≠ 0) (t : K) (ht : A.f t ≠ 0)
    (hr : σ t ≠ A.r) :
    A.tor (Affine.Point.map (W' := D.toAffine) σ (A.pt t ht)) =
      (σ t - A.s)/(σ t - A.r) := by
  obtain ⟨u,v⟩ := A.coords σ h
  have hf := (map_ne_zero_iff σ σ.injective).mpr ht
  change 1+(A.r-A.s)*((σ (A.u+A.f t)-A.u)/
    (σ (A.v+t*A.f t)-A.v-A.r*(σ (A.u+A.f t)-A.u))) = _
  rw [map_add,map_add,map_mul,u,v,add_sub_cancel_left,add_sub_cancel_left,← sub_mul]
  have ne := sub_ne_zero.mpr hr
  field_simp
  ring

/-- Exchanging the two tangents inverts the slope ratio, giving the negative sign. -/
lemma action (h : D.c₄ ≠ 0) (hne : A.r ≠ A.s) (P : (D.baseChange K).toAffine.Point) :
    A.node hne (Affine.Point.map (W' := D.toAffine) (FiniteField.frobeniusAlgHom k K) P) =
      (if (tangentPolynomial D).Splits then (Nat.card k : ℤ) else -(Nat.card k : ℤ)) • A.node hne P := by
  rcases A.cover P with rfl|⟨t,ht,rfl⟩
  · simp
  let σ := FiniteField.frobeniusAlgHom k K
  have tr : t ≠ A.r := by intro e; exact ht (by simp [f,e])
  have ts : t ≠ A.s := by intro e; exact ht (by simp [f,e])
  have tp : A.tor (A.pt t ht) = (t-A.s)/(t-A.r) := by
    rw [tor,zpt]
    have := sub_ne_zero.mpr tr
    field_simp
    ring
  have b := A.branches h
  apply Additive.toMul.injective
  rw [toMul_zsmul,Nat.card_eq_fintype_card]
  split
  next hs =>
    rw [if_pos hs] at b
    rw [zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change A.tor _ = σ (A.tor (A.pt t ht))
    have hr : σ t ≠ A.r := fun e => tr (σ.injective (e.trans b.1.symm))
    rw [A.torMap σ h t ht hr,tp,map_div₀,map_sub,map_sub,b.1,b.2]
  next hs =>
    rw [if_neg hs] at b
    rw [zpow_neg,zpow_natCast]
    apply Units.ext
    rw [Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val]
    change A.tor _ = (σ (A.tor (A.pt t ht)))⁻¹
    have hr : σ t ≠ A.r := fun e => ts (σ.injective (e.trans b.2.symm))
    rw [A.torMap σ h t ht hr,tp,map_div₀,map_sub,map_sub,b.1,b.2,inv_div]

end Chart
section Local

end Local
end SingularFiber
end
end ESBad
namespace CuspArc
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Classical
noncomputable section
open ESGood.TraceEq
theorem smoothRelation :
  ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K],
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k K)
    |(Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point| ≤ (Nat.card k : ℤ) ∧
    ∀ P, F (F P) + (Nat.card k : ℤ) • P =
      ((Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point) • F P := by
  intro k inst fin D hD K field algc alg F
  let W := D.toAffine.baseChange K
  have hW : W.IsElliptic := by
    change (D.map (algebraMap k K)).IsElliptic
    infer_instance
  have hx : PowX W (Fintype.card k) F := fun _ _ _ => ⟨_,_,rfl⟩
  have ct := signedCount (k := k) F hx
  have hs : Finite (Plus (G := W.Point) F ⊕ Minus (G := W.Point) F) := Nat.finite_of_card_ne_zero (by rw [ct]; omega)
  have fp : Finite (Plus (G := W.Point) F) := Finite.of_injective
    (Sum.inl : Plus (G := W.Point) F → _ ⊕ Minus (G := W.Point) F) Sum.inl_injective
  have fm : Finite (Minus (G := W.Point) F) := Finite.of_injective
    (Sum.inr : Minus (G := W.Point) F → Plus (G := W.Point) F ⊕ _) Sum.inr_injective
  let plusType : Fintype (Plus (G := W.Point) F) := Fintype.ofFinite _
  let minusType : Fintype (Minus (G := W.Point) F) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sum] at ct
  have hp : Fintype.card (Plus (G := W.Point) F) = Nat.card D.toAffine.Point := by
    rw [← Nat.card_eq_fintype_card]
    exact fixedCard (K := K) D.toAffine
  rw [Nat.card_eq_fintype_card,← hp]
  constructor
  · have neP : Nonempty (Plus F) := ⟨⟨0, map_zero _⟩⟩
    have neM : Nonempty (Minus F) := ⟨⟨0, by rw [map_zero, neg_zero]⟩⟩
    have ppos : 0 < Fintype.card (Plus F) := Fintype.card_pos
    have mpos : 0 < Fintype.card (Minus F) := Fintype.card_pos
    rw [abs_le]
    omega
  intro P
  exact relation W F _ Fintype.one_lt_card hx (Affine.Point.map_injective _) (by omega) P

section
open Polynomial
variable {R : Type*} [CommRing R]

/-- The polynomial used in the test for split multiplicative reduction. -/
private noncomputable def tangentPolynomial (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma tangentPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) :
    (tangentPolynomial W).map φ = tangentPolynomial (W.map φ) := by
  simp [tangentPolynomial, map_ofNat]

end
section
open IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

end
open ESBad.SingularFiber IsLocalRing
theorem singularRelation :
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := M.reduction R
    ¬ M.HasGoodReduction R →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K],
    let Y := (D.toAffine.baseChange K).Point
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k K)
    if M.HasMultiplicativeReduction R then
      ∃ e : Y ≃+ Additive Kˣ, ∀ P : Y,
        e (F P) = (if M.HasSplitMultiplicativeReduction R then (Nat.card k : ℤ)
          else -(Nat.card k : ℤ)) • e P
    else Nonempty (Y ≃+ K) := by
  intro v inst U hU R k D hg K field algc alg Y F
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 :=
    (hasGoodReduction_iff_isElliptic_reduction R).trans
      (D.isElliptic_iff.trans isUnit_iff_ne_zero)
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ (tangentPolynomial D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    change (∃ _ : U.HasMultiplicativeReduction R,
      ((tangentPolynomial (U.integralModel R)).map (residue R)).Splits) ↔ _
    rw [tangentPolynomial_map, exists_prop, mult]
    rfl
  have hd : D.Δ = 0 := Classical.byContradiction fun e => hg (good.mpr e)
  obtain ⟨A⟩ := chart (D.baseChange K) (by simp [baseChange,hd])
  have test : D.c₄ ≠ 0 ↔ A.r ≠ A.s := by
    have a : algebraMap k K D.c₄ = (A.r-A.s)^4 := by
      simpa only [WeierstrassCurve.baseChange,map_c₄] using A.c4
    rw [← (map_ne_zero_iff (algebraMap k K)
      (algebraMap k K).injective),a]
    simp [sub_eq_zero]
  split
  next hm =>
    have hc := (mult.mp hm).2
    refine ⟨A.node (test.mp hc), fun P => ?_⟩
    have hs := split.trans (and_iff_right (mult.mp hm))
    simp only [hs]
    exact A.action hc (test.mp hc) P
  next hm => exact ⟨A.cusp (Classical.byContradiction fun e => hm (mult.mpr ⟨hd,test.mpr e⟩))⟩

end
end CuspArc
namespace CuspArc

variable {p : ℕ}

lemma zero_of_all_powers (hp : p.Prime) (a : ℤ)
    (h : ∀ n : ℕ, (p : ℤ) ^ n ∣ a) : a = 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt a.natAbs hp.one_lt
  have hd : p ^ n ∣ a.natAbs := Int.natCast_dvd.mp (by simpa using h n)
  by_contra ha
  exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd)

/-- A sequence divisible by pⁿ and satisfying the good Hecke recurrence
has zero Casoratian, since a nonzero determinant grows by only p per step. -/
lemma det_zero (hp : p.Prime) (z : ℤ) (b : ℕ → ℤ)
    (rec : ∀ n, b (n+2) = z * b (n+1) - p * b n)
    (h : ∀ n : ℕ, (p : ℤ) ^ n ∣ b n) :
    b 1 ^ 2 - b 0 * b 2 = 0 := by
  let W (n : ℕ) := b (n+1) ^ 2 - b n * b (n+2)
  have hw (n : ℕ) : W n = (p : ℤ) ^ n * W 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_right_comm, ← ih]
      dsimp [W]
      rw [rec (n+1), rec n]
      ring
  change W 0 = 0
  apply zero_of_all_powers hp
  intro n
  have hd (m : ℕ) (hm : n ≤ m) : (p : ℤ) ^ n ∣ b m :=
    (pow_dvd_pow _ hm).trans (h m)
  have he : (p : ℤ)^n * (p : ℤ)^n ∣ W n := by
    unfold W
    rw [sq]
    exact dvd_sub (mul_dvd_mul (hd _ (by omega)) (hd _ (by omega)))
      (mul_dvd_mul (hd _ le_rfl) (hd _ (by omega)))
  rw [hw] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero n (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))).mp he

/-- A nonzero scaled good Euler sequence cannot be divisible by pⁿ
for every n, even if its first coefficient is omitted. -/
lemma good_zero (hp : p.Prime) {a : ℕ → ℤ} {z : ℤ}
    (one : a 0 = 1) (first : a 1 = z)
    (rec : ∀ n, a (n+2) = z * a (n+1) - p * a n)
    (m : ℤ) (h : ∀ n : ℕ, (p : ℤ) ^ n ∣ m * a (n+1)) : m = 0 := by
  have det := det_zero hp z (fun n => m * a (n+1)) (fun n => by rw [rec (n+1)]; ring) h
  have he : ((p : ℤ) * m)^2 = 0 := by
    change (m * a 2) ^ 2 - m * a 1 * (m * a 3) = 0 at det
    rw [rec 1, rec 0] at det
    norm_num [one, first] at det
    linear_combination det
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_left (by exact_mod_cast hp.ne_zero)

/-- The corresponding assertion at a simple level prime only requires
the sign condition. -/
lemma sign_zero (hp : p.Prime) {a : ℕ → ℤ} {z : ℤ}
    (one : a 0 = 1) (sign : z^2 = 1)
    (rec : ∀ n, a (n+1) = z * a n)
    (m : ℤ) (h : ∀ n : ℕ, (p : ℤ) ^ n ∣ m * a n) : m = 0 := by
  have ha (n : ℕ) : a n ^ 2 = 1 := by
    induction n with
    | zero => rw [one, one_pow]
    | succ n ih => rw [rec, mul_pow, sign, ih, one_mul]
  apply zero_of_all_powers hp
  intro n
  simpa only [mul_assoc, ← sq, ha, mul_one] using dvd_mul_of_dvd_left (h n) (a n)

/-- Logarithmic derivative data on arcs. Sigma substitutes q^p for q.
The divisibility condition holds for any integer value of the logarithmic
derivative of an arc reducing to the identity. -/
structure Datum {Y : Type} [AddCommGroup Y] (F : Y →+ Y) (p : ℕ) (a : ℕ → ℤ) where
  G : Type
  [group : AddCommGroup G]
  red : G →+ Y
  sigma : G →+ G
  B : Type
  [ring : CommRing B]
  [charZero : CharZero B]
  L : ℕ → G →+ B
  arc : G
  d : ℤ
  ne : d ≠ 0
  pull : ∀ n, L n arc = (d : B) * a n
  shift : ∀ n x, L (n+1) (sigma x) = (p : B) * L n x
  frob : ∀ x, red (sigma x) = F (red x)
  kernel : ∀ x, red x = 0 → ∀ (n : ℕ) (b : ℤ), L n x = (b : B) → (p : ℤ)^n ∣ b

section
variable {Y : Type} [AddCommGroup Y] {F : Y →+ Y} {a : ℕ → ℤ}
instance (D : Datum F p a) : AddCommGroup D.G := D.group
instance (D : Datum F p a) : CommRing D.B := D.ring
instance (D : Datum F p a) : CharZero D.B := D.charZero
end

namespace Datum
variable {Y : Type} [AddCommGroup Y] {F : Y →+ Y} {a : ℕ → ℤ}
  (D : Datum F p a)

/-- The ASD recurrence up to the differential scale. -/
lemma congruence (t : ℤ) (geo : ∀ x, F (F x) + (p : ℤ) • x = t • F x)
    (n : ℕ) :
    (p : ℤ) ^ (n+2) ∣ (p : ℤ) * D.d * (a (n+2) - t * a (n+1) + p * a n) := by
  apply D.kernel (D.sigma (D.sigma D.arc) + (p : ℤ) • D.arc - t • D.sigma D.arc)
  · rw [map_sub, map_add, map_zsmul, map_zsmul, D.frob, D.frob, geo, sub_self]
  · rw [map_sub, map_add, map_zsmul, map_zsmul, D.shift (n+1), D.shift, D.shift (n+1),
      D.pull, D.pull, D.pull, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

lemma additive (geo : ∀ x : Y, (p : ℤ) • x = 0) (n : ℕ) :
    (p : ℤ)^n ∣ (p : ℤ) * D.d * a n := by
  apply D.kernel ((p : ℤ) • D.arc)
  · rw [map_zsmul, geo]
  · rw [map_zsmul, zsmul_eq_mul, D.pull]
    push_cast
    ring

include D

theorem good (hp : p.Prime) (z : ℤ) (one : a 0 = 1) (first : a 1 = z)
    (rec : ∀ n, a (n+2) = z * a (n+1) - p * a n)
    (t : ℤ) (geo : ∀ x, F (F x) + (p : ℤ) • x = t • F x) : z = t := by
  have he : (p : ℤ) * D.d * (z - t) = 0 := by
    apply good_zero hp one first rec
    intro n
    have h := D.congruence t geo n
    rw [rec n, show z * a (n+1) - p * a n - t * a (n+1) + p * a n =
      (z-t) * a (n+1) by ring, ← mul_assoc] at h
    exact (pow_dvd_pow _ (by omega : n ≤ n+2)).trans h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by exact_mod_cast hp.ne_zero) D.ne))

theorem simple (hp : p.Prime) (z : ℤ) (one : a 0 = 1) (sign : z^2 = 1)
    (rec : ∀ n, a (n+1) = z * a n)
    (t : ℤ) (geo : ∀ x, F (F x) + (p : ℤ) • x = t • F x) : t = (p+1 : ℤ) * z := by
  have he : (p : ℤ) * D.d * (z^2 - t*z + p) = 0 := by
    apply sign_zero hp one sign rec
    intro n
    have h := D.congruence t geo n
    rw [rec (n+1), rec n, show z * (z * a n) - t * (z * a n) + p * a n =
      (z^2 - t*z + p) * a n by ring, ← mul_assoc] at h
    exact (pow_dvd_pow _ (by omega : n ≤ n+2)).trans h
  have ht := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by exact_mod_cast hp.ne_zero) D.ne)
  linear_combination -z * ht + (z - t) * sign

theorem nonadditive_good (hp : p.Prime) (z : ℤ) (one : a 0 = 1) (first : a 1 = z)
    (rec : ∀ n, a (n+2) = z * a (n+1) - p * a n)
    (geo : ∀ x : Y, (p : ℤ) • x = 0) : False := by
  apply mul_ne_zero (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) D.ne
  apply good_zero hp one first rec
  intro n
  exact (pow_dvd_pow _ (Nat.le_succ n)).trans (D.additive geo (n+1))

theorem nonadditive_simple (hp : p.Prime) (z : ℤ) (one : a 0 = 1) (sign : z^2 = 1)
    (rec : ∀ n, a (n+1) = z * a n)
    (geo : ∀ x : Y, (p : ℤ) • x = 0) : False := by
  exact mul_ne_zero (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) D.ne
    (sign_zero hp one sign rec _ (D.additive geo))

end Datum
end CuspArc



/-
# Integral formal logarithms over the p-adic integers

An integral formal differential has a primitive with possible denominators n.
Evaluating at a parameter divisible by p cancels every such denominator.
-/
namespace CuspArc
open PowerSeries
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

/-- A parameter on the open formal disc. -/
abbrev up (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℚ_[p] := algebraMap _ _

/-- An integral parametrisation at the cusp. The derivative is taken with
respect to q, after multiplying by q. The scale can depend on the prime. -/
structure Param {Y : Type} [AddCommGroup Y] (F : Y →+ Y) (p : ℕ) [hp : Fact p.Prime]
    (a : ℕ → ℤ) where
  G : Type
  [group : AddCommGroup G]
  red : G →+ Y
  sigma : G →+ G
  X : G → PowerSeries ℤ_[p]
  origin : ∀ x, constantCoeff (X x) = 0
  sigma_param : ∀ x, X (sigma x) = expand p hp.out.ne_zero (X x)
  frob : ∀ x, red (sigma x) = F (red x)
  kernel : ∀ x, red x = 0 ↔ ∃ b : PowerSeries ℤ_[p], X x = (p : PowerSeries ℤ_[p]) * b
  log : PowerSeries ℚ_[p]
  constant : coeff 0 log = 0
  linear : coeff 1 log = 1
  integral : ∀ n : ℕ, ‖(n : ℚ_[p]) * coeff n log‖ ≤ 1
  lambda : G →+ PowerSeries ℚ_[p]
  law : ∀ x, lambda x = subst (PowerSeries.map (up p) (X x)) log
  arc : G
  d : ℤ
  ne : d ≠ 0
  pull : ∀ n : ℕ, 0 < n → (n : ℚ_[p]) * coeff n (lambda arc) = (d : ℚ_[p]) * a n

instance {Y : Type} [AddCommGroup Y] {F : Y →+ Y} {a : ℕ → ℤ}
    (P : Param F p a) : AddCommGroup P.G := P.group

lemma p_le_nat_norm (n : ℕ) (hn : n ≠ 0) : ‖(p : ℚ_[p])^n‖ ≤ ‖(n : ℚ_[p])‖ := by
  rw [Padic.norm_p_pow]
  by_contra! h
  have hd : (p : ℤ)^n ∣ (n : ℤ) := by
    apply (Padic.norm_int_le_pow_iff_dvd _ _).mp
    simpa only [Int.cast_natCast] using h.le
  have h' : p^n ∣ n := by exact_mod_cast hd
  exact (Nat.lt_pow_self hp.out.one_lt).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h')

lemma finsum_bound (f : ℕ → ℚ_[p]) (hf : Function.HasFiniteSupport f)
    (h : ∀ n, ‖f n‖ ≤ 1) : ‖finsum f‖ ≤ 1 := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset) (fun _ hx => hf.mem_toFinset.mpr hx)]
  suffices hb : ∀ s : Finset ℕ, ‖∑ i ∈ s, f i‖ ≤ 1 from hb _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans (max_le (h i) ih)

/-- The logarithm of an arc reducing to zero has integral coefficients. -/
theorem integral_subst (log : PowerSeries ℚ_[p])
    (zero : coeff 0 log = 0)
    (int : ∀ n : ℕ, ‖(n : ℚ_[p]) * coeff n log‖ ≤ 1)
    (u : PowerSeries ℤ_[p]) (origin : constantCoeff u = 0)
    (du : ∃ b : PowerSeries ℤ_[p], u = (p : PowerSeries ℤ_[p]) * b)
    (m : ℕ) : ‖coeff m (subst (PowerSeries.map (up p) u) log)‖ ≤ 1 := by
  have ok : HasSubst (PowerSeries.map (up p) u) :=
    HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, origin, map_zero])
  rw [coeff_subst' ok]
  apply finsum_bound _ (coeff_subst_finite' ok log m)
  intro n
  by_cases hn : n = 0
  · simp [hn, zero]
  obtain ⟨b, hb⟩ := du
  have hc : ‖up p (coeff m (b^n))‖ ≤ 1 := (coeff m (b^n)).property
  have ht : ‖coeff n log‖ * ‖(p : ℚ_[p])^n‖ ≤ 1 := by
    calc
      _ ≤ ‖coeff n log‖ * ‖(n : ℚ_[p])‖ :=
        mul_le_mul_of_nonneg_left (p_le_nat_norm n hn) (norm_nonneg _)
      _ ≤ 1 := by rw [mul_comm, ← norm_mul]; exact int n
  rw [smul_eq_mul, hb, ← map_pow, mul_pow, ← map_natCast (C (R := ℤ_[p])) p,
    ← map_pow, coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, ← mul_assoc, norm_mul, norm_mul]
  exact mul_le_one₀ ht (norm_nonneg _) hc

end
end CuspArc

namespace CuspArc
open PowerSeries
noncomputable section

namespace Param
variable {p : ℕ} [hp : Fact p.Prime]
  {Y : Type} [AddCommGroup Y] {F : Y →+ Y} {a : ℕ → ℤ}
  (P : Param F p a)

def derivative (n : ℕ) : P.G →+ ℚ_[p] where
  toFun x := (p : ℚ_[p]) ^ n * coeff (p^n) (P.lambda x)
  map_zero' := by simp
  map_add' x y := by rw [map_add, map_add, mul_add]

lemma log_shift (x : P.G) :
    P.lambda (P.sigma x) = expand p hp.out.ne_zero (P.lambda x) := by
  rw [P.law, P.law, P.sigma_param, PowerSeries.map_expand]
  have h : HasSubst (PowerSeries.map (up p) (P.X x)) :=
    HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, P.origin, map_zero])
  exact (PowerSeries.expand_subst p hp.out.ne_zero h P.log).symm

def data : Datum F p (fun n => a (p^n)) where
  G := P.G
  B := ℚ_[p]
  red := P.red
  sigma := P.sigma
  L := P.derivative
  arc := P.arc
  d := P.d
  ne := P.ne
  pull n := by
    change (p : ℚ_[p]) ^ n * coeff (p^n) (P.lambda P.arc) = _
    simpa only [Nat.cast_pow] using P.pull (p^n) (pow_pos hp.out.pos n)
  shift n x := by
    change (p : ℚ_[p]) ^ (n+1) * coeff (p^(n+1)) (P.lambda (P.sigma x)) =
      (p : ℚ_[p]) * ((p : ℚ_[p]) ^ n * coeff (p^n) (P.lambda x))
    rw [log_shift, pow_succ', pow_succ' p, coeff_expand_mul, mul_assoc]
  frob := P.frob
  kernel x hx n b hb := by
    change (p : ℚ_[p]) ^ n * coeff (p^n) (P.lambda x) = (b : ℚ_[p]) at hb
    apply (Padic.norm_int_le_pow_iff_dvd _ _).mp
    rw [← hb, norm_mul, P.law, ← Padic.norm_p_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (integral_subst P.log P.constant P.integral (P.X x) (P.origin x) ((P.kernel x).mp hx) _)

end Param
end
end CuspArc



/-
# Recovering the full local operator equation from one formal arc

A reduced arc may be defined over a transcendental extension of the residue field.
Its q-expansion determines the operator identity on *all* geometric points.
No nonvanishing of the reduced arc or invertibility of its leading term is imposed.
-/

namespace CuspArc
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [Fintype k]

abbrev Points (D : WeierstrassCurve k) (K : Type) [Field K] [Algebra k K] :=
  (D.toAffine.baseChange K).Point

abbrev Fr (D : WeierstrassCurve k) (K : Type) [Field K] [Algebra k K] :=
  Affine.Point.map (W' := D.toAffine) (FiniteField.frobeniusAlgHom k K)

/-- The alternatives for the nonsingular locus, uniformly in the ambient field. -/
def Classes (p : ℕ) (D : WeierstrassCurve k) : Prop :=
  (∃ t : ℤ, |t| ≤ p ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K],
    ∀ x, Fr D K (Fr D K x) + (p : ℤ) • x = t • Fr D K x) ∨
  (∃ s : ℤ, s^2 = 1 ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K],
    ∀ x, Fr D K x = (p * s : ℤ) • x) ∨
  (∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K],
    ∀ x : Points D K, (p : ℤ) • x = 0)

theorem classify (v : HeightOneSpectrum (𝓞 ℚ))
    [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)] :
    Classes (primesEquiv v).val (M.reduction (v.adicCompletionIntegers ℚ)) := by
  let R := v.adicCompletionIntegers ℚ
  let D := M.reduction R
  let k := IsLocalRing.ResidueField R
  rw [← OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1.residueSize v]
  by_cases hg : M.HasGoodReduction R
  · have he : D.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    exact Or.inl ⟨_, (smoothRelation k D he (AlgebraicClosure k)).1,
      fun K _ _ _ => (smoothRelation k D he K).2⟩
  right
  by_cases hm : M.HasMultiplicativeReduction R
  · let s : ℤ := if M.HasSplitMultiplicativeReduction R then 1 else -1
    refine Or.inl ⟨s, by unfold s; split <;> norm_num, ?_⟩
    intro K fld algc alg x
    have rel := singularRelation v M hg K
    rw [if_pos hm] at rel
    obtain ⟨e, he⟩ := rel
    apply e.injective
    rw [map_zsmul, he]
    unfold s
    by_cases hs : M.HasSplitMultiplicativeReduction R
    · rw [if_pos hs, if_pos hs, mul_one]
    · rw [if_neg hs, if_neg hs, mul_neg, mul_one]
  · right
    intro K fld algc alg x
    have rel := singularRelation v M hg K
    rw [if_neg hm] at rel
    obtain ⟨e⟩ := rel
    have ch : (Nat.card k : k) = 0 := by
      rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
    have ch' : (Nat.card k : K) = 0 := by
      rw [← map_natCast (algebraMap k K), ch, map_zero]
    apply e.injective
    rw [map_zsmul, map_zero, zsmul_eq_mul, Int.cast_natCast, ch', zero_mul]

lemma torusPolynomial {Y : Type} [AddCommGroup Y] (F : Y →+ Y) (p : ℕ)
    (s : ℤ) (hs : s^2 = 1) (h : ∀ x, F x = (p*s : ℤ) • x) (x : Y) :
    F (F x) + (p : ℤ) • x = ((p+1 : ℤ)*s) • F x := by
  rw [h, h, ← mul_smul, ← mul_smul, ← add_smul]
  congr 1
  linear_combination -(p : ℤ) * hs

/-- Hecke recurrence data restricted to the p-power subsequence. -/
def Recurrence (N p : ℕ) (a : ℕ → ℤ) : Prop :=
  a 0 = 1 ∧
  (¬ p ∣ N → ∀ n, a (n+2) = a 1 * a (n+1) - p * a n) ∧
  (p ∣ N → a 1 ^ 2 = 1 ∧ ∀ n, a (n+1) = a 1 * a n)

/-- One suitable formal arc at a prime. -/
def HasArc (p : ℕ) (a : ℕ → ℤ) (D : WeierstrassCurve k) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K),
    Nonempty (Datum (Fr D K) p a)

/-- A single arc recovers the projected Frobenius equation without any
condition on the reduction type of the model. -/
theorem local_equation (p : ℕ) (hp : p.Prime) (N : ℕ) (a : ℕ → ℤ)
    (ha : Recurrence N p a) (D : WeierstrassCurve k) (hc : Classes p D)
    (arc : HasArc p a D) (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (x : Points D L) :
    a 1 • Fr D L x = (p : ℤ) • x + if p ∣ N then 0 else Fr D L (Fr D L x) := by
  obtain ⟨K, fld, algc, alg, ⟨A⟩⟩ := arc
  obtain ⟨one, good, bad⟩ := ha
  rcases hc with ⟨t, bound, smooth⟩ | ⟨s, sign, torus⟩ | add
  · by_cases hv : p ∣ N
    · obtain ⟨sgn, rec⟩ := bad hv
      have ht := A.simple hp (a 1) one sgn rec t (smooth K)
      exfalso
      rcases sq_eq_one_iff.mp sgn with hz|hz <;> rw [hz] at ht <;>
        rw [abs_le] at bound <;> simp only [mul_one, mul_neg] at ht <;> omega
    · have ht := A.good hp (a 1) one rfl (good hv) t (smooth K)
      rw [if_neg hv, ht, ← smooth L, add_comm]
  · have poly := fun (E : Type) [Field E] [IsAlgClosed E] [Algebra k E] =>
      torusPolynomial (Fr D E) p s sign (torus E)
    by_cases hv : p ∣ N
    · obtain ⟨sgn, rec⟩ := bad hv
      have ht := A.simple hp (a 1) one sgn rec _ (poly K)
      have he : s = a 1 := mul_left_cancel₀ (by positivity : (p+1 : ℤ) ≠ 0) ht
      rw [if_pos hv, add_zero, torus L, he, ← mul_smul, mul_left_comm, ← sq, sgn, mul_one]
    · have ht := A.good hp (a 1) one rfl (good hv) _ (poly K)
      rw [if_neg hv, ht, ← poly L, add_comm]
  · by_cases hv : p ∣ N
    · exact (A.nonadditive_simple hp (a 1) one (bad hv).1 (bad hv).2 (add K)).elim
    · exact (A.nonadditive_good hp (a 1) one rfl (good hv) (add K)).elim

end
end CuspArc
end LocalArc

open LocalArc.CuspArc WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum PowerSeries
open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro v fin M minimal p hp R k D N a b hrec data F x
  obtain ⟨K, fld, algc, alg, G, grp, r, s, u, L, l, g, d, hd, zero, one, intg, eq, pull⟩ := data
  let A : Param (Y := (D.baseChange K).Point)
      (Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k K)) p a :=
    { G := G
      red := r
      sigma := s
      X := u
      origin := fun x => (eq x).1
      sigma_param := fun x => (eq x).2.1
      frob := fun x => (eq x).2.2.1
      kernel := fun x => (eq x).2.2.2.1
      log := L
      constant := zero
      linear := one
      integral := intg
      lambda := l
      law := fun x => (eq x).2.2.2.2
      arc := g
      d := d
      ne := hd
      pull := pull }
  have arc : HasArc p b (M.reduction R) := ⟨K, fld, algc, alg, ⟨A.data⟩⟩
  have he := local_equation p hp.out N b hrec (M.reduction R) (classify v M) arc
    (AlgebraicClosure k) x
  rwa [show b 1 = a p by simp [b]] at he
