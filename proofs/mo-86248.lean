import OMAStatements.S_mo_86248
import Mathlib

open OMA.S_mo_86248 Polynomial Finset
namespace Aux86248
noncomputable section
variable {k : Type} [Field k]
abbrev P (k : Type) [Field k] := Polynomial (Polynomial k)
def x (k : Type) [Field k] : P k := X
def y (k : Type) [Field k] : P k := C X
def c (a : k) : P k := C (C a)
def E (p : Poly2 k) : P k :=
  ∑ i ∈ range p.bound, monomial i (∑ j ∈ range p.bound, monomial j (p.coeff i j))

lemma ec (p : Poly2 k) (i j : ℕ) : ((E p).coeff i).coeff j = p.coeff i j := by
  simp only [E, finset_sum_coeff, coeff_monomial]
  simp only [apply_ite (fun z : Polynomial k => z.coeff j), finset_sum_coeff, coeff_monomial, coeff_zero]
  by_cases hi : i < p.bound
  · by_cases hj : j < p.bound
    · simp [hi,hj]
    · simp [hi,hj,p.zero_of_ge i j (by omega)]
  · simp [hi,p.zero_of_ge i j (by omega)]

lemma eqE (p q : Poly2 k) : Poly2Eq p q ↔ E p = E q := by
  constructor
  · intro h
    ext i j
    rw [ec,ec,h]
  · intro h i j
    rw [← ec, h, ec]

lemma fs (n : ℕ) (f : ℕ → k) : fieldSum n f = ∑ i ∈ range n, f i := by
  induction n <;> simp [fieldSum, *, sum_range_succ]

lemma emul (p q : Poly2 k) : E (poly2Mul p q) = E p * E q := by
  ext i j
  simp only [ec, poly2Mul, fs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    finset_sum_coeff]

lemma eadd (p q : Poly2 k) : E (poly2Add p q) = E p + E q := by
  ext i j
  simp [ec,poly2Add]
lemma esub (p q : Poly2 k) : E (poly2Sub p q) = E p - E q := by
  ext i j
  simp [ec,poly2Sub,poly2Add,poly2Neg,sub_eq_add_neg]
lemma esm (a : k) (p : Poly2 k) : E (poly2Smul a p) = c a * E p := by
  ext i j
  simp [ec,poly2Smul,c,coeff_C_mul]
lemma ez : E (poly2Zero k) = 0 := by
  simp [E,poly2Zero]
lemma econ (a : k) : E (poly2Const a) = c a := by
  simp [E,poly2Const,c]
lemma emon (a b : ℕ) : E (poly2Monom k a b) = x k ^ a * y k ^ b := by
  ext i j
  rw [ec, mul_comm]
  simp [x,y,← map_pow,coeff_C_mul,coeff_X_pow,poly2Monom,apply_ite,eq_comm,and_comm]
  <;> split_ifs <;> simp_all [eq_comm]
lemma epow (p : Poly2 k) (n : ℕ) : E (poly2Pow p n) = E p ^ n := by
  induction n <;> simp [poly2Pow,econ,c,emul, *,pow_succ]
lemma edx (p : Poly2 k) : E (poly2Dx p) = derivative (E p) := by
  ext i j
  rw [ec,coeff_derivative]
  rw [← C_eq_natCast, ← map_one (C : k →+* Polynomial k), ← map_add, coeff_mul_C, ec]
  simp [poly2Dx,mul_comm]

def D (p : P k) : P k := p.sum fun i a => monomial i (derivative a)
lemma dc (p : P k) (i : ℕ) : (D p).coeff i = derivative (p.coeff i) := by
  simp only [D, Polynomial.sum_def, finset_sum_coeff, coeff_monomial, sum_ite_eq',
    mem_support_iff]
  split <;> simp_all
lemma edy (p : Poly2 k) : E (poly2Dy p) = D (E p) := by
  ext i j
  simp [ec,dc,coeff_derivative,poly2Dy,mul_comm]
lemma dm (p q : P k) : D (p*q) = D p*q + p*D q := by
  ext i
  simp [dc,coeff_mul,derivative_mul,sum_add_distrib]

lemma da (p q : P k) : D (p+q) = D p + D q := by
  ext i
  simp [dc]
lemma ds (p q : P k) : D (p-q) = D p - D q := by
  ext i
  simp [dc]
lemma dx : D (x k) = 0 := by
  ext i
  simp [dc,x,coeff_X,apply_ite]
lemma dy : D (y k) = 1 := by
  ext i
  simp [dc,y,coeff_C,coeff_one,apply_ite]
lemma d1 : D (1 : P k) = 0 := by
  ext i
  simp [dc,coeff_one,apply_ite]
lemma dd (p : P k) : D (derivative p) = derivative (D p) := by
  ext i
  simp [dc,coeff_derivative,derivative_mul]

def Z (k : Type) [Field k] : P k := 1 - x k ^ 2 - y k ^ 2
lemma ev (a : SphereRing k × SphereRing k × SphereRing k) :
    E (sphereD1 a).even =
      x k * (D (E a.2.2.even) - E a.2.1.odd) +
      y k * (E a.1.odd - derivative (E a.2.2.even)) +
      Z k * (derivative (E a.2.1.odd) - D (E a.1.odd)) := by
  simp [sphereD1,sphereAdd,sphereMul,sphereSub,sphereX,sphereY,sphereZ,sphereZ2,
    sphereDx,sphereDy,sphereDz,eadd,esub,emul,ez,econ,emon,edx,edy,c,Z]
lemma od (a : SphereRing k × SphereRing k × SphereRing k) :
    E (sphereD1 a).odd =
      x k * D (E a.2.2.odd) - y k * derivative (E a.2.2.odd) +
      (derivative (E a.2.1.even) - D (E a.1.even)) := by
  simp [sphereD1,sphereAdd,sphereMul,sphereSub,sphereX,sphereY,sphereZ,
    sphereDx,sphereDy,sphereDz,eadd,esub,emul,ez,econ,emon,edx,edy,c,sub_eq_add_neg]
  <;> ring

lemma closed (a : SphereRing k) :
    SphereEq (sphereD1 (sphereD0 a)) ⟨poly2Zero k, poly2Zero k⟩ := by
  have dz : D (0 : P k) = 0 := by ext i; simp [dc]
  simp [SphereEq,eqE,ev,od,sphereD0,sphereDx,sphereDy,sphereDz,ez,edx,edy,dd,dz]

set_option maxHeartbeats 1000000 in
lemma rel (a : SphereRing k) :
    SphereEq (sphereD1 (sphereMul a (sphereX k), sphereMul a (sphereY k), sphereMul a (sphereZ k)))
      ⟨poly2Zero k, poly2Zero k⟩ := by
  have hx : derivative (x k) = 1 := derivative_X
  have hy : derivative (y k) = 0 := derivative_C
  simp [SphereEq,eqE,ev,od,sphereMul,sphereX,sphereY,sphereZ,sphereZ2,
    eadd,esub,emul,ez,econ,emon,c,Z,ds,d1,derivative_mul,pow_two,dm,dx,dy,hx,hy]
  <;> constructor <;> ring

def A (k : Type) [Field k] : ℕ → k
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1 : k) * A k n
def B (k : Type) [Field k] : ℕ → k
  | 0 => 1
  | 1 => 1
  | n+2 => B k n / (n+3 : k)
def W (k : Type) [Field k] (i j : ℕ) := A k i * A k j * B k (i+j)
def L (p : P k) : k := p.sum fun i q => q.sum fun j a => a * W k i j
lemma la (p q : P k) : L (p+q) = L p + L q := by
  unfold L
  refine sum_add_index _ _ _ (by simp) ?_
  intro i a b
  apply sum_add_index <;> simp [add_mul]
lemma lz : L (0 : P k) = 0 := by simp [L]
lemma ls (p q : P k) : L (p-q) = L p - L q := by
  rw [eq_sub_iff_add_eq, ← la, sub_add_cancel]
def M (i j : ℕ) (a : k) := c a * y k ^ j * x k ^ i
lemma mm (i j : ℕ) (a : k) : M i j a = monomial i (monomial j a) := by
  simp [M,c,x,y,← map_pow,← map_mul,C_mul_X_pow_eq_monomial]
lemma lm (i j : ℕ) (a : k) : L (M i j a) = a * W k i j := by
  rw [mm,L,sum_monomial_index _ _ (by simp),sum_monomial_index _ _ (by simp)]
lemma mi {F : P k → Prop} (p : P k)
    (add : ∀ p q, F p → F q → F (p+q)) (base : ∀ i j a, F (M i j a)) : F p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact add p q hp hq
  | monomial i q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add _ _ hp hq
    | monomial j a => rw [← mm]; exact base i j a

lemma mx (i j : ℕ) (a : k) : x k * M i j a = M (i+1) j a := by
  unfold M
  ring
lemma my (i j : ℕ) (a : k) : y k * M i j a = M i (j+1) a := by
  unfold M
  ring
lemma mdx (i j : ℕ) (a : k) : derivative (M i j a) = M (i-1) j ((i:k)*a) := by
  simp [M,c,x,y,derivative_mul,derivative_X_pow,derivative_pow]
  <;> ring
lemma mdy (i j : ℕ) (a : k) : D (M i j a) = M i (j-1) ((j:k)*a) := by
  ext n
  simp [mm,dc,coeff_monomial,apply_ite,derivative_monomial,mul_comm]

variable [CharZero k]
lemma wx (i j : ℕ) :
    W k (i+1) j = (i:k) * (W k (i-1) j - W k (i-1+2) j - W k (i-1) (j+2)) := by
  cases i with
  | zero => simp [W,A]
  | succ i =>
    have h : (i:k)+j+3 ≠ 0 := by
      exact_mod_cast (show i+j+3 ≠ 0 by omega)
    simp only [Nat.succ_sub_one,Nat.cast_succ,W,A,show i+2+j = i+j+2 by omega,
      show i+(j+2) = i+j+2 by omega]
    rw [show B k (i+j+2) = B k (i+j) / ((i:k)+j+3) by rw [B,Nat.cast_add]]
    field_simp
    <;> ring
lemma wy (i j : ℕ) :
    W k i (j+1) = (j:k) * (W k i (j-1) - W k (i+2) (j-1) - W k i (j-1+2)) := by
  have symm (a b : ℕ) : W k a b = W k b a := by
    unfold W
    rw [add_comm,mul_comm (A k a)]
  rw [symm,wx,symm (j-1) i,symm (j-1+2) i,symm (j-1) (i+2)]
  ring
lemma lzm (i j : ℕ) (a : k) :
    L (Z k * M i j a) = a * (W k i j - W k (i+2) j - W k i (j+2)) := by
  simp only [Z,sub_mul,one_mul,pow_two,mul_assoc,mx,my,ls,lm]
  ring
lemma parts (p : P k) :
    L (Z k * derivative p) = L (x k * p) ∧
    L (Z k * D p) = L (y k * p) ∧
    L (x k * D p) = L (y k * derivative p) := by
  induction p using mi with
  | add p q hp hq =>
    simp [da,mul_add,la,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2]
  | base i j a =>
    simp only [mdx,mdy,mx,my,lzm,lm]
    refine ⟨?_,?_,?_⟩
    · rw [wx i j]; ring
    · rw [wy i j]; ring
    · cases i <;> cases j <;> simp [W,A,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      <;> ring
lemma area (a : SphereRing k × SphereRing k × SphereRing k) :
    ¬ SphereEq (sphereD1 a) (sphereOne k) := by
  intro h
  have e := congrArg L ((eqE _ _).mp h.1)
  simp only [ev,sphereOne,econ,mul_sub,la,ls,(parts _).1,(parts _).2.1,(parts _).2.2] at e
  have u : L (c (1:k)) = 1 := by simpa [M,W,A,B] using lm 0 0 (1:k)
  rw [u] at e
  ring_nf at e
  exact zero_ne_one e

lemma esum (n : ℕ) (f : ℕ → Poly2 k) :
    E (poly2Sum n f) = ∑ i ∈ range n, E (f i) := by
  induction n <;> simp [poly2Sum,ez,eadd,sum_range_succ, *]
def R (k : Type) [Field k] : P k := x k ^ 2 + y k ^ 2 + 1
lemma er : E (polyR k) = R k := by
  simp [polyR,R,eadd,emon,econ,c]
lemma expandE (p : Poly2 k) :
    E p = ∑ i ∈ range p.bound, ∑ j ∈ range p.bound, M i j (p.coeff i j) := by
  simp [E,mm,map_sum]

variable {K : Type} [Field K]
lemma pull (F G : P k →+* K) (hc : ∀ a, F (c a) = G (c a))
    (hu : 2 * F (x k) = G (x k) * F (R k))
    (hv : 2 * F (y k) = G (y k) * F (R k)) (p : Poly2 k) :
    F (E (stereoPoly2 p).num) = G (E p) * F (R k) ^ (stereoPoly2 p).pow := by
  have two : c (2:k) = 2 := by norm_num [c,map_ofNat]
  rw [expandE p]
  simp only [stereoPoly2,esum,esm,emul,epow,emon,er,two,pow_zero,pow_one,mul_one,one_mul,
    M,map_sum,map_mul,map_pow,map_ofNat,hu,hv,hc,sum_mul]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hi hj
  rw [mul_pow,mul_pow]
  conv_rhs => rw [show 2*p.bound = i+j+(2*p.bound-i-j) by omega,pow_add,pow_add]
  ring

lemma injAt (G : P k →+* K) (ht : (2:K) ≠ 0) (z : K)
    (hz : z^2 = G (Z k)) (hn : 1+z ≠ 0)
    (a b : SphereRing k) (h : FracREq (stereo0 a) (stereo0 b)) :
    G (E a.even) + z * G (E a.odd) = G (E b.even) + z * G (E b.odd) := by
  let F : P k →+* K := eval₂RingHom
    (eval₂RingHom ((G.comp C).comp C) (G (y k) / (1+z))) (G (x k) / (1+z))
  have hc (t : k) : F (c t) = G (c t) := by simp [F,c]
  have fx : F (x k) = G (x k) / (1+z) := by simp [F,x]
  have fy : F (y k) = G (y k) / (1+z) := by simp [F,y]
  simp only [Z,map_sub,map_one,map_pow] at hz
  have fr : F (R k) = 2 / (1+z) := by
    simp only [R,map_add,map_pow,map_one,fx,fy]
    field_simp
    <;> linear_combination hz
  have fz : F (Z k) = z * F (R k) := by
    rw [fr]
    simp only [Z,map_sub,map_pow,map_one,fx,fy]
    field_simp
    <;> linear_combination -hz
  have hu : 2 * F (x k) = G (x k) * F (R k) := by rw [fx,fr]; ring
  have hv : 2 * F (y k) = G (y k) * F (R k) := by rw [fy,fr]; ring
  have sn (p : SphereRing k) : F (E (stereo0 p).num) =
      (G (E p.even) + z * G (E p.odd)) * F (R k) ^ (stereo0 p).pow := by
    have sz : E (stereoZ k).num = Z k := by simp [stereoZ,Z,esub,econ,emon,c]
    simp only [stereo0,fracRAdd,fracRMul,eadd,emul,epow,er,sz,map_add,map_mul,map_pow,
      pull F G hc hu hv,fz,pow_add]
    rw [show (stereoZ k).pow = 1 from rfl]
    ring
  have e := congrArg F ((eqE _ _).mp h)
  simp only [emul,epow,er,map_mul,map_pow,sn] at e
  have nr : F (R k) ≠ 0 := by rw [fr]; exact div_ne_zero ht hn
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (stereo0 a).pow nr)
    (pow_ne_zero (stereo0 b).pow nr))
  linear_combination e

lemma dominant (a b : SphereRing k) (h : FracREq (stereo0 a) (stereo0 b)) :
    SphereEq a b := by
  let T := FractionRing (P k)
  let U := AlgebraicClosure T
  let G : P k →+* U := (algebraMap T U).comp (algebraMap (P k) T)
  have gi : Function.Injective G :=
    (algebraMap T U).injective.comp (IsFractionRing.injective (P k) T)
  have ht : (2:U) ≠ 0 := by
    intro e
    have e' : G 2 = G 0 := by rw [map_ofNat,map_zero,e]
    exact two_ne_zero (gi e')
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (G (Z k)) (show 0 < 2 by decide)
  have zn : z ≠ 0 := by
    intro e
    have u : Z k = 0 := gi (by rw [← hz,e,map_zero,zero_pow (by decide)])
    have v := congrArg (fun p : P k => (p.coeff 0).coeff 0) u
    simp [Z,x,y,← map_pow,coeff_X_pow,coeff_C] at v
  have hh (t : U) (he : t^2 = G (Z k)) : 1+t ≠ 0 := by
    intro e
    have et : t = -1 := by linear_combination e
    have u : Z k = 1 := gi (by rw [← he,et,map_one]; ring)
    have v := congrArg (fun p : P k => p.coeff 2) u
    simp [Z,x,y,← map_pow,coeff_X_pow,coeff_C,coeff_one] at v
  have e := injAt G ht z hz (hh z hz) a b h
  have hn : (-z)^2 = G (Z k) := by rw [neg_sq,hz]
  have f := injAt G ht (-z) hn (hh _ hn) a b h
  constructor
  · apply (eqE _ _).mpr
    apply gi
    apply mul_left_cancel₀ ht
    linear_combination e + f
  · apply (eqE _ _).mpr
    apply gi
    apply mul_left_cancel₀ (mul_ne_zero ht zn)
    linear_combination e - f

set_option maxHeartbeats 1000000 in
lemma punct (k : Type) [Field k] [CharZero k] :
    ∃ η : FracR k × FracR k, FracREq (punctD1 η) (stereo2 (sphereOne k)) := by
  refine ⟨(⟨poly2Smul (-2) (poly2Monom k 0 1),1⟩,⟨poly2Smul 2 (poly2Monom k 1 0),1⟩),?_⟩
  have hx : derivative (x k) = 1 := derivative_X
  have hy : derivative (y k) = 0 := derivative_C
  have two : c (2:k) = 2 := by norm_num [c,map_ofNat]
  have four : c (4:k) = 4 := by norm_num [c,map_ofNat]
  have neg : c (-2:k) = -2 := by unfold c at *; rw [map_neg,map_neg,two]
  have one : c (1:k) = 1 := by simp [c]
  apply (eqE _ _).mpr
  simp only [punctD1,fracRSub,fracRDu,fracRDv,stereo2,stereo0,sphereOne,fracRMul,
    fracRAdd,stereoPoly2,stereoZ,emul,eadd,esub,epow,er,esm,edx,edy,emon,econ,esum,
    show (poly2Const (1:k)).bound = 1 from rfl, show (poly2Zero k).bound = 0 from rfl]
  have dn : D (-2 : P k) = 0 := by
    have dz : D (0 : P k) = 0 := by ext i; simp [dc]
    rw [← zero_sub (2 : P k),ds,dz,← one_add_one_eq_two,da,d1,add_zero,sub_zero]
  simp [poly2Const,dn,R,two,four,neg,one,derivative_mul,hx,hy,dm,ds,da,d1,dx,dy,pow_two,
    show D (2 : P k) = 0 by rw [← one_add_one_eq_two,da,d1,add_zero]]
  <;> ring

end
end Aux86248

open Aux86248

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_86248.main := by
  intro k inst hk
  letI : CharZero k := ⟨by
    intro m n e
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact hk (n-m) (by omega) (by rw [Nat.cast_sub h.le,e,sub_self])
    · exact hk (m-n) (by omega) (by rw [Nat.cast_sub h.le,e,sub_self])⟩
  refine ⟨?_,⟨?_,?_⟩,?_,closed,rel,dominant,area,punct k⟩
  · intro C D f hf x _ h
    exact hf _ _ (h.trans (f.map_zero 0).symm)
  · intro C D f tr d hd ht i x _ h
    have nd := hk d hd.ne'
    have inv : C.smul i (d:k)⁻¹ (tr.map i (f.map i x)) = x := by
      rw [ht,C.smul_mul,inv_mul_cancel₀ nd,C.one_smul]
    cases i with
    | zero =>
      change f.map 0 x = D.zero 0 at h
      rw [h,tr.map_zero,C.smul_zero] at inv
      exact inv.symm
    | succ i =>
      obtain ⟨y,hy⟩ := h
      exact ⟨C.smul i (d:k)⁻¹ (tr.map i y), by rw [C.d_smul,tr.comm_d,hy,inv]⟩
  · intro d hd
    have nd : (d:ℤ) ≠ 0 := by omega
    refine ⟨?_,?_,?_,?_⟩
    · intro f m
      simp only [gmD0,gmPow0,gmPow1,sub_add_cancel]
      split
      · next h =>
        rw [← mul_assoc,← Int.cast_natCast (R := k) d,← Int.cast_mul,Int.mul_ediv_cancel' h]
      · rw [mul_zero]
    · intro f _ h n
      simpa [gmPow0,Int.mul_ediv_cancel_left n nd] using h ((d:ℤ)*n)
    · rintro w ⟨g,hg⟩
      have hw : w.coeff (-1) = 0 := by
        have h := hg (-1)
        simpa [gmD0,gmPow1,hk d hd.ne'] using h.symm
      refine ⟨⟨fun n => w.coeff (n-1) / (n:k),w.bound+1,?_⟩,?_⟩
      · intro n hn
        rw [w.zero_of_ge _ (by omega),zero_div]
      · intro n
        simp only [gmD0,add_sub_cancel_right]
        by_cases h : n+1 = 0
        · rw [show n = -1 by omega,hw,zero_div,mul_zero]
        · exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr h)
    · intro f h
      simpa [gmD0,gmLogForm] using h (-1)
  · intro C D f r hr i x _ h
    cases i with
    | zero =>
      change f.map 0 x = D.zero 0 at h
      exact (hr 0 x).symm.trans ((congrArg (r.map 0) h).trans (r.map_zero 0))
    | succ i =>
      obtain ⟨y,hy⟩ := h
      exact ⟨r.map i y, by rw [r.comm_d,hy,hr]⟩
