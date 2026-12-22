import OMAStatements.S_mo_140378
import Mathlib
/-!
# The size derivative of the charged partition product

Nithilher asks for the missing zero-charge recurrence in MathOverflow 140378.
Here we use the size Euler derivative on the full Laurent polynomial coefficient
series. Contributions from a part of size d repeated j times shift the charge
by j or -j and decrease the size by dj. No auxiliary partition sequence enters
the recurrence. The Heine-transform answer of მამუკა ჯიბლაძე on the source
page gives a different recurrence involving ordinary partition numbers.
-/
namespace OMA.S_mo_140378
open PowerSeries
noncomputable section

def mon (d : ℕ) (s : ℤ) : PS := C (LaurentPolynomial.T s)*X^(d+1)

lemma geom_unit (d : ℕ) (s : ℤ) : (1-mon d s)*geom d s=1 := by
  let G : PS := mk (fun k : ℕ => LaurentPolynomial.T (s*k))
  have he : (1-C (LaurentPolynomial.T s)*X)*G=1 := by
    ext k
    rw [sub_mul,one_mul,map_sub,mul_assoc]
    cases k with
    | zero => simp [G,coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      rw [coeff_C_mul,coeff_succ_X_mul]
      simp only [G,coeff_mk,coeff_one,Nat.succ_ne_zero,if_false,Nat.cast_succ]
      rw [← LaurentPolynomial.T_add]
      have ht : s*((k:ℤ)+1)=s+s*k := by ring
      rw [ht,sub_self]
  have he' := congrArg (expand (d+1) (by omega)) he
  simpa [geom,mon,G,expand_C] using he'

def Eul (f : PS) : PS := X*derivative LP f

lemma Eul_prod (f g : PS) : Eul (f*g)=Eul f*g+f*Eul g := by
  rw [Eul,Derivation.leibniz,smul_eq_mul,smul_eq_mul];unfold Eul;ring

lemma Eul_mon (d : ℕ) (s : ℤ) : Eul (mon d s)=((d+1:ℕ):PS)*mon d s := by
  have hP : derivative LP (X^(d+1)) = ((d+1:ℕ):PS) * X^d := by
    rw [Derivation.leibniz_pow,derivative_X]
    simp [nsmul_eq_mul]
  rw [Eul,mon,Derivation.leibniz,derivative_C,hP,smul_zero,add_zero,smul_eq_mul,pow_succ]
  ring

lemma Eul_geom (d : ℕ) (s : ℤ) : Eul (geom d s)=((d+1:ℕ):PS)*(geom d s-1)*geom d s := by
  let G := geom d s
  let M := mon d s
  have h : (1-M)*G=1 := geom_unit d s
  have e := congrArg Eul h
  rw [Eul_prod] at e
  have e1 : Eul (1-M) = -(((d+1:ℕ):PS)*M) := by
    change X*derivative LP (1-M) = _
    rw [map_sub,derivative_one,zero_sub,mul_neg,← Eul,show Eul M=_ from Eul_mon d s]
  have ez : Eul 1=0 := by simp [Eul]
  rw [e1,ez] at e
  change Eul G=((d+1:ℕ):PS)*(G-1)*G
  linear_combination G * e - Eul G * h - ((d+1:ℕ):PS)*G*h

def rate (d : ℕ) : PS := ((d+1:ℕ):PS)*((geom d 1-1)+(geom d (-1)-1))

lemma Eul_product (m : ℕ) :
    Eul (partitionProduct m)=(∑ d ∈ Finset.range m, rate d)*partitionProduct m := by
  induction m with
  | zero => simp [partitionProduct,Eul]
  | succ m ih =>
    have he : partitionProduct (m+1)=partitionProduct m*(geom m 1*geom m (-1)) := Finset.prod_range_succ _ _
    rw [he,Eul_prod,Eul_prod,ih,Eul_geom,Eul_geom,Finset.sum_range_succ]
    unfold rate
    ring

lemma coeff_Eul (f : PS) (k : ℕ) : coeff k (Eul f)=(k:LP)*coeff k f := by
  cases k with
  | zero => simp [Eul,coeff_zero_eq_constantCoeff_apply]
  | succ k => rw [Eul,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma coeff_geom (d : ℕ) (s : ℤ) (k : ℕ) : coeff k (geom d s)=
    if d+1 ∣ k then LaurentPolynomial.T (s*(k/(d+1):ℕ)) else 0 := by
  rw [geom,coeff_expand];simp

lemma coeff_same (f : PS) (d : ℕ) (s : ℤ) (k : ℕ) (hk : k≤d) :
    coeff k (geom d s*f)=coeff k f := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single 0]
  · simp [coeff_geom]
  · intro b hb hb0
    have hb' := Finset.mem_range.mp hb
    have hnd : ¬ d+1 ∣ b := fun hd => by have := Nat.le_of_dvd (by omega : 0<b) hd;omega
    simp [coeff_geom,hnd]
  · simp

lemma stable (m N : ℕ) (h : m≤N) : coeff m (partitionProduct N)=coeff m (partitionProduct m) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    have he : partitionProduct (N+1)=geom N 1*(geom N (-1)*partitionProduct N) := by
      rw [partitionProduct,Finset.prod_range_succ];unfold partitionProduct;ring
    rw [he,coeff_same _ _ _ _ h,coeff_same _ _ _ _ h,ih]

end
end OMA.S_mo_140378

namespace OMA.S_mo_140378
open PowerSeries
noncomputable section

def charge (z : ℤ) : LP →+ ℤ where
  toFun x := x.coeff z
  map_zero' := rfl
  map_add' _ _ := rfl

lemma charge_shift (z e : ℤ) (f : LP) : charge z (LaurentPolynomial.T e*f)=charge (z-e) f := by
  change (AddMonoidAlgebra.single e (1:ℤ)*f).coeff z=f.coeff (z-e)
  rw [AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  congr 1;abel

lemma convolution (d m : ℕ) (z : ℤ) :
    charge z (coeff m (((geom d 1-1)+(geom d (-1)-1))*partitionProduct m)) =
    ∑ r ∈ Finset.range m, if d+1 ∣ r+1 then
      count (m-(r+1)) (z-((r+1)/(d+1):ℕ)) + count (m-(r+1)) (z+((r+1)/(d+1):ℕ))
      else 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum,Finset.sum_range_succ']
  have hz : coeff 0 ((geom d 1-1)+(geom d (-1)-1))=0 := by simp [coeff_zero_eq_constantCoeff_apply,geom]
  rw [hz,zero_mul,map_zero,add_zero]
  apply Finset.sum_congr rfl
  intro r _
  simp only [map_add,map_sub,coeff_one,Nat.succ_ne_zero,if_false,sub_zero,coeff_geom]
  split_ifs with hd
  · rw [stable _ _ (Nat.sub_le _ _)]
    simp only [one_mul,neg_one_mul,add_mul,map_add,charge_shift,sub_neg_eq_add];rfl
  · simp

lemma recurrence (m : ℕ) (z : ℤ) (_hm : 0 < m) :
    (m:ℤ)*count m z = ∑ d ∈ Finset.range m, ∑ r ∈ Finset.range m,
        if d+1 ∣ r+1 then ((d+1:ℕ):ℤ) *
          (count (m-(r+1)) (z-((r+1)/(d+1):ℕ)) +
           count (m-(r+1)) (z+((r+1)/(d+1):ℕ))) else 0 := by
  have he : Eul (partitionProduct m)=∑ d ∈ Finset.range m, (d+1) •
      (((geom d 1-1)+(geom d (-1)-1))*partitionProduct m) := by
    rw [Eul_product,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _;rw [rate,nsmul_eq_mul,mul_assoc]
  have h := congrArg (fun f : PS => charge z (coeff m f)) he
  change charge z (coeff m (Eul (partitionProduct m))) = _ at h
  simp only [coeff_Eul,← nsmul_eq_mul,map_nsmul,map_sum] at h
  change m • charge z (coeff m (partitionProduct m))=∑ d ∈ Finset.range m, (d+1) •
    charge z (coeff m (((geom d 1-1)+(geom d (-1)-1))*partitionProduct m)) at h
  simp only [convolution,nsmul_eq_mul,Finset.mul_sum,mul_ite,mul_zero] at h
  exact h

lemma solution_all : count 0 0=1 ∧ ∀ (m : ℕ) (z : ℤ), 0 < m →
    (m:ℤ)*count m z = ∑ d ∈ Finset.range m, ∑ r ∈ Finset.range m,
        if d+1 ∣ r+1 then ((d+1:ℕ):ℤ) *
          (count (m-(r+1)) (z-((r+1)/(d+1):ℕ)) +
           count (m-(r+1)) (z+((r+1)/(d+1):ℕ))) else 0 :=
  ⟨by simp [count,partitionProduct],recurrence⟩

end
end OMA.S_mo_140378
theorem OMA.solution : type_of% @OMA.S_mo_140378.main := OMA.S_mo_140378.solution_all
