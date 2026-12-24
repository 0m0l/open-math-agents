import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
The finite-field argument is adapted from the local torsion comparison
proof by @drdedge. Here its conclusion identifies a projected Hecke
eigenvalue rather than a residual representation.
-/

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

lemma smoothRelation :
  ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    ∀ P, F (F P) + (Nat.card k : ℤ) • P =
      ((Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point) • F P := by
  intro k inst fin D hD F P
  let K := AlgebraicClosure k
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
  exact relation W F _ Fintype.one_lt_card hx (Affine.Point.map_injective _) (by omega) P

end
end ESGood

open WeierstrassCurve
open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro k inst fin D hD Y F z J add π φ T V faith equiv scalar dual es
  apply sub_eq_zero.mp
  apply faith
  intro x
  have he := scalar (φ x)
  rw [es, map_add, dual, equiv, equiv, map_zsmul] at he
  apply (show Function.Injective F from Affine.Point.map_injective _)
  rw [map_zsmul, map_zero, sub_smul, sub_eq_zero]
  exact he.symm.trans (ESGood.smoothRelation k D hD (π x))
