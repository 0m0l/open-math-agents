import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation
/- # Elimination of the three continuously variable Vega interaction densities

For the merged small-core eleven-cell problem of @sbeurms (#191470), settle the
near-pentagon contact with ten explicit selectors and the exact missing-incidence budget. Away from contact six fixed rational triangles cover all
ordered edge triples with middle density at most 7/8. Above 7/8 both large
coordinates can approach one only when the cheap coordinate is at most 15/64.
The latter case admits a single parameter-free upper envelope: the total
deficit against (235/1000,1,1) is at least 235/1000, so deduct that amount
times the least of the three selected pair-products. No triangle-free hypothesis
is imposed on the eleven-cell array. This reduces one leaf, not the prize.
Credit: @damred.
-/
namespace VegaContactMod
open Finset
@[local simp] private theorem rot1 (i:Fin 5) : (i+1)+2 = i+3 := by revert i; decide
@[local simp] private theorem rot2 (i:Fin 5) : (i+2)+2 = i+4 := by revert i; decide
@[local simp] private theorem rot3 (i:Fin 5) : (i+3)+2 = i := by revert i; decide
@[local simp] private theorem rot4 (i:Fin 5) : (i+4)+2 = i+1 := by revert i; decide
theorem shell_charge (x a b m : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) (hbm : b ≤ m)
    (hm : 3025*x ≤ 324*m) : 46*(x*a) ≤ 9*(a*b+x*(m-b)) := by
  by_cases h : 46*x ≤ 9*b
  · nlinarith only [mul_nonneg ha (sub_nonneg.mpr h), mul_nonneg hx (sub_nonneg.mpr hbm)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (le_of_not_ge h)),
        mul_nonneg hx (sub_nonneg.mpr hm), sq_nonneg (18*b-55*x)]
theorem core_charge (x r s p q z : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : p ≤ 1) (hq : q ≤ 1)
    (htri : p+q+z ≤ 2) (hm : 47*(r+s) ≤ 5*x) :
    47*(r*s*z) ≤ 5*x*(r*(1-p)+s*(1-q)) := by
  have hz : z ≤ (1-p)+(1-q) := by linarith
  have h1 : 47*r ≤ 5*x := by linarith
  have h2 : 47*s ≤ 5*x := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg hr hs),
    mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hs (sub_nonneg.mpr hq)),
    mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg hr (sub_nonneg.mpr hp))]
theorem phases (M X S E : ℝ) (hM : 0 ≤ M) (hX : 0 ≤ X) (hS : 46*S ≤ 9*M) (hE : 47*E ≤ 5*X) :
    (9/20+(15/94:ℝ)^2/5)*E + ((3+2*(15/94:ℝ))/10)*S ≤ ((1-2*(15/94:ℝ))/10)*(M+X) := by
  norm_num at *
  linarith
@[local simp] private theorem cn1_0 : ((0:Fin 1).succ : Fin 2) = 1 := rfl
@[local simp] private theorem cn2_0 : ((0:Fin 2).succ : Fin 3) = 1 := rfl
@[local simp] private theorem cn2_1 : ((1:Fin 2).succ : Fin 3) = 2 := rfl
@[local simp] private theorem cn3_0 : ((0:Fin 3).succ : Fin 4) = 1 := rfl
@[local simp] private theorem cn3_1 : ((1:Fin 3).succ : Fin 4) = 2 := rfl
@[local simp] private theorem cn3_2 : ((2:Fin 3).succ : Fin 4) = 3 := rfl
@[local simp] private theorem cn4_0 : ((0:Fin 4).succ : Fin 5) = 1 := rfl
@[local simp] private theorem cn4_1 : ((1:Fin 4).succ : Fin 5) = 2 := rfl
@[local simp] private theorem cn4_2 : ((2:Fin 4).succ : Fin 5) = 3 := rfl
@[local simp] private theorem cn4_3 : ((3:Fin 4).succ : Fin 5) = 4 := rfl
@[local simp] private theorem cn5_0 : ((0:Fin 5).succ : Fin 6) = 1 := rfl
@[local simp] private theorem cn5_1 : ((1:Fin 5).succ : Fin 6) = 2 := rfl
@[local simp] private theorem cn5_2 : ((2:Fin 5).succ : Fin 6) = 3 := rfl
@[local simp] private theorem cn5_3 : ((3:Fin 5).succ : Fin 6) = 4 := rfl
@[local simp] private theorem cn5_4 : ((4:Fin 5).succ : Fin 6) = 5 := rfl
@[local simp] private theorem cn6_0 : ((0:Fin 6).succ : Fin 7) = 1 := rfl
@[local simp] private theorem cn6_1 : ((1:Fin 6).succ : Fin 7) = 2 := rfl
@[local simp] private theorem cn6_2 : ((2:Fin 6).succ : Fin 7) = 3 := rfl
@[local simp] private theorem cn6_3 : ((3:Fin 6).succ : Fin 7) = 4 := rfl
@[local simp] private theorem cn6_4 : ((4:Fin 6).succ : Fin 7) = 5 := rfl
@[local simp] private theorem cn6_5 : ((5:Fin 6).succ : Fin 7) = 6 := rfl
@[local simp] private theorem cn7_0 : ((0:Fin 7).succ : Fin 8) = 1 := rfl
@[local simp] private theorem cn7_1 : ((1:Fin 7).succ : Fin 8) = 2 := rfl
@[local simp] private theorem cn7_2 : ((2:Fin 7).succ : Fin 8) = 3 := rfl
@[local simp] private theorem cn7_3 : ((3:Fin 7).succ : Fin 8) = 4 := rfl
@[local simp] private theorem cn7_4 : ((4:Fin 7).succ : Fin 8) = 5 := rfl
@[local simp] private theorem cn7_5 : ((5:Fin 7).succ : Fin 8) = 6 := rfl
@[local simp] private theorem cn7_6 : ((6:Fin 7).succ : Fin 8) = 7 := rfl
@[local simp] private theorem cn8_0 : ((0:Fin 8).succ : Fin 9) = 1 := rfl
@[local simp] private theorem cn8_1 : ((1:Fin 8).succ : Fin 9) = 2 := rfl
@[local simp] private theorem cn8_2 : ((2:Fin 8).succ : Fin 9) = 3 := rfl
@[local simp] private theorem cn8_3 : ((3:Fin 8).succ : Fin 9) = 4 := rfl
@[local simp] private theorem cn8_4 : ((4:Fin 8).succ : Fin 9) = 5 := rfl
@[local simp] private theorem cn8_5 : ((5:Fin 8).succ : Fin 9) = 6 := rfl
@[local simp] private theorem cn8_6 : ((6:Fin 8).succ : Fin 9) = 7 := rfl
@[local simp] private theorem cn8_7 : ((7:Fin 8).succ : Fin 9) = 8 := rfl
@[local simp] private theorem cn9_0 : ((0:Fin 9).succ : Fin 10) = 1 := rfl
@[local simp] private theorem cn9_1 : ((1:Fin 9).succ : Fin 10) = 2 := rfl
@[local simp] private theorem cn9_2 : ((2:Fin 9).succ : Fin 10) = 3 := rfl
@[local simp] private theorem cn9_3 : ((3:Fin 9).succ : Fin 10) = 4 := rfl
@[local simp] private theorem cn9_4 : ((4:Fin 9).succ : Fin 10) = 5 := rfl
@[local simp] private theorem cn9_5 : ((5:Fin 9).succ : Fin 10) = 6 := rfl
@[local simp] private theorem cn9_6 : ((6:Fin 9).succ : Fin 10) = 7 := rfl
@[local simp] private theorem cn9_7 : ((7:Fin 9).succ : Fin 10) = 8 := rfl
@[local simp] private theorem cn9_8 : ((8:Fin 9).succ : Fin 10) = 9 := rfl
@[local simp] private theorem cn10_0 : ((0:Fin 10).succ : Fin 11) = 1 := rfl
@[local simp] private theorem cn10_1 : ((1:Fin 10).succ : Fin 11) = 2 := rfl
@[local simp] private theorem cn10_2 : ((2:Fin 10).succ : Fin 11) = 3 := rfl
@[local simp] private theorem cn10_3 : ((3:Fin 10).succ : Fin 11) = 4 := rfl
@[local simp] private theorem cn10_4 : ((4:Fin 10).succ : Fin 11) = 5 := rfl
@[local simp] private theorem cn10_5 : ((5:Fin 10).succ : Fin 11) = 6 := rfl
@[local simp] private theorem cn10_6 : ((6:Fin 10).succ : Fin 11) = 7 := rfl
@[local simp] private theorem cn10_7 : ((7:Fin 10).succ : Fin 11) = 8 := rfl
@[local simp] private theorem cn10_8 : ((8:Fin 10).succ : Fin 11) = 9 := rfl
@[local simp] private theorem cn10_9 : ((9:Fin 10).succ : Fin 11) = 10 := rfl
@[local simp] private theorem ca00 : (0:Fin 5)+0=0 := rfl
@[local simp] private theorem ca01 : (0:Fin 5)+1=1 := rfl
@[local simp] private theorem ne01 : (0:Fin 5) ≠ 1 := by decide +kernel
@[local simp] private theorem ca02 : (0:Fin 5)+2=2 := rfl
@[local simp] private theorem ne02 : (0:Fin 5) ≠ 2 := by decide +kernel
@[local simp] private theorem ca03 : (0:Fin 5)+3=3 := rfl
@[local simp] private theorem ne03 : (0:Fin 5) ≠ 3 := by decide +kernel
@[local simp] private theorem ca04 : (0:Fin 5)+4=4 := rfl
@[local simp] private theorem ne04 : (0:Fin 5) ≠ 4 := by decide +kernel
@[local simp] private theorem ca10 : (1:Fin 5)+0=1 := rfl
@[local simp] private theorem ne10 : (1:Fin 5) ≠ 0 := by decide +kernel
@[local simp] private theorem ca11 : (1:Fin 5)+1=2 := rfl
@[local simp] private theorem ca12 : (1:Fin 5)+2=3 := rfl
@[local simp] private theorem ne12 : (1:Fin 5) ≠ 2 := by decide +kernel
@[local simp] private theorem ca13 : (1:Fin 5)+3=4 := rfl
@[local simp] private theorem ne13 : (1:Fin 5) ≠ 3 := by decide +kernel
@[local simp] private theorem ca14 : (1:Fin 5)+4=0 := rfl
@[local simp] private theorem ne14 : (1:Fin 5) ≠ 4 := by decide +kernel
@[local simp] private theorem ca20 : (2:Fin 5)+0=2 := rfl
@[local simp] private theorem ne20 : (2:Fin 5) ≠ 0 := by decide +kernel
@[local simp] private theorem ca21 : (2:Fin 5)+1=3 := rfl
@[local simp] private theorem ne21 : (2:Fin 5) ≠ 1 := by decide +kernel
@[local simp] private theorem ca22 : (2:Fin 5)+2=4 := rfl
@[local simp] private theorem ca23 : (2:Fin 5)+3=0 := rfl
@[local simp] private theorem ne23 : (2:Fin 5) ≠ 3 := by decide +kernel
@[local simp] private theorem ca24 : (2:Fin 5)+4=1 := rfl
@[local simp] private theorem ne24 : (2:Fin 5) ≠ 4 := by decide +kernel
@[local simp] private theorem ca30 : (3:Fin 5)+0=3 := rfl
@[local simp] private theorem ne30 : (3:Fin 5) ≠ 0 := by decide +kernel
@[local simp] private theorem ca31 : (3:Fin 5)+1=4 := rfl
@[local simp] private theorem ne31 : (3:Fin 5) ≠ 1 := by decide +kernel
@[local simp] private theorem ca32 : (3:Fin 5)+2=0 := rfl
@[local simp] private theorem ne32 : (3:Fin 5) ≠ 2 := by decide +kernel
@[local simp] private theorem ca33 : (3:Fin 5)+3=1 := rfl
@[local simp] private theorem ca34 : (3:Fin 5)+4=2 := rfl
@[local simp] private theorem ne34 : (3:Fin 5) ≠ 4 := by decide +kernel
@[local simp] private theorem ca40 : (4:Fin 5)+0=4 := rfl
@[local simp] private theorem ne40 : (4:Fin 5) ≠ 0 := by decide +kernel
@[local simp] private theorem ca41 : (4:Fin 5)+1=0 := rfl
@[local simp] private theorem ne41 : (4:Fin 5) ≠ 1 := by decide +kernel
@[local simp] private theorem ca42 : (4:Fin 5)+2=1 := rfl
@[local simp] private theorem ne42 : (4:Fin 5) ≠ 2 := by decide +kernel
@[local simp] private theorem ca43 : (4:Fin 5)+3=2 := rfl
@[local simp] private theorem ne43 : (4:Fin 5) ≠ 3 := by decide +kernel
@[local simp] private theorem ca44 : (4:Fin 5)+4=3 := rfl

private theorem L_coef_symm :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    ∀ (h: Fin 5→ℝ) (i j: Fin 5), coef h i j = coef h j i := by
  intro occ coef h i j
  simp only [coef,mul_comm]

private theorem L_adj :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    ∀ (h: Fin 5→ℝ) (i: Fin 5), coef h i (i+1)=(1+h i-h (i+1))/10 := by
  intro occ coef h i
  fin_cases i <;> simp [coef,occ,Fin.sum_univ_succ] <;> ring

private theorem L_same :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    ∀ (h: Fin 5→ℝ) (i: Fin 5), coef h i i=9/20+(h i)^2/5 := by
  intro occ coef h i
  fin_cases i <;> simp [coef,occ,Fin.sum_univ_succ] <;> ring

private theorem L_wrong :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    ∀ (h: Fin 5→ℝ) (i: Fin 5), coef h i (i+2)=(3-h i+h (i+2))/10 := by
  intro occ coef h i
  fin_cases i <;> simp [coef,occ,Fin.sum_univ_succ] <;> ring

private theorem L_occ_mem :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    ∀ (h: Fin 5→ℝ) (_: ∀j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94) (k i: Fin 5) (b: Bool), 0 ≤ occ h k b i ∧ occ h k b i ≤ 1 := by
  intro occ h bound k i b
  obtain ⟨hl,hu⟩:=bound k
  by_cases eq:i=k
  · cases b <;> simp only [occ,if_pos eq,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith
  · cases b <;> simp only [occ,if_neg eq,Bool.false_eq_true,if_false,if_true] <;> split <;> norm_num

private theorem L_cap_half :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    ∀ (L h: Fin 5→ℝ) (_: ∑ i,L i=1) (_: ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (k: Fin 5) (b: Bool), ∑ i, occ h k b i * L i = 1/2 := by
  intro occ L h one fill k b
  have z0 := fill 0
  have z1 := fill 1
  have z2 := fill 2
  have z3 := fill 3
  have z4 := fill 4
  fin_cases k <;> cases b <;>
    simp [occ,Fin.sum_univ_succ] at one z0 z1 z2 z3 z4 ⊢ <;> nlinarith only [one,z0,z1,z2,z3,z4]

private theorem L_nominal :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    ∀ (L h: Fin 5→ℝ) (_: ∑i,L i=1) (_: ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3)), ∑i, coef h i (i+1)*L i*L (i+1)
          = 1/50-(∑i,(L i+L (i+2)-2/5)^2)/10 := by
  intro occ coef L h one fill
  have adj (h : Fin 5→ℝ) (i : Fin 5) : coef h i (i+1)=(1+h i-h (i+1))/10 := L_adj h i
  simp_rw [adj]
  have z (i : Fin 5) : h i*L i = 1/2-L (i+1)-L (i+3)-L i/2 := by linarith [fill i]
  calc
    _ = ∑i : Fin 5, (L i*L (i+1)+(h i*L i)*L (i+1)-L i*(h (i+1)*L (i+1)))/10 := by
      apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by
      simp_rw [z]
      simp [Fin.sum_univ_succ] at one ⊢
      have last : L 4 = 1-L 0-L 1-L 2-L 3 := by linarith only [one]
      rw [last]; ring

private theorem L_avg_add :
    let avg (f : Fin 5 → Bool → ℝ) : ℝ := (∑k : Fin 5, (f k true + f k false))/10
    ∀ (f g: Fin 5→Bool→ℝ), avg (fun k b => f k b + g k b) = avg f + avg g := by
  intro avg f g
  unfold avg
  have hh (k : Fin 5) : f k true+g k true+(f k false+g k false) =
       (f k true+f k false)+(g k true+g k false) := by ring
  simp_rw [hh,Finset.sum_add_distrib]; ring

private theorem L_avg_scale :
    let avg (f : Fin 5 → Bool → ℝ) : ℝ := (∑k : Fin 5, (f k true + f k false))/10
    ∀ (t: ℝ) (f: Fin 5→Bool→ℝ), avg (fun k b => t*f k b) = t*avg f := by
  intro avg t f
  unfold avg
  simp_rw [←mul_add,←Finset.mul_sum];ring

private theorem L_avg_pair :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let avg (f : Fin 5 → Bool → ℝ) : ℝ := (∑k : Fin 5, (f k true + f k false))/10
    ∀ (v z: ℝ) (h: Fin 5→ℝ) (i j: Fin 5), avg (fun k b => (v*occ h k b i)*(z*occ h k b j)) = v*z*coef h i j := by
  intro occ coef avg v z h i j
  have avg_scale (t : ℝ) (f : Fin 5→Bool→ℝ) : avg (fun k b => t*f k b) = t*avg f := L_avg_scale t f
  have he : (fun k b => (v*occ h k b i)*(z*occ h k b j)) =
      (fun k b => (v*z)*(occ h k b i*occ h k b j)) := by ext k b; ring
  rw [he,avg_scale (v*z) (fun k b=>occ h k b i*occ h k b j)]

private theorem L_energy_avg :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let avg (f : Fin 5 → Bool → ℝ) : ℝ := (∑k : Fin 5, (f k true + f k false))/10
    let Edge := ℝ×Fin 11×Fin 11
    let energy (es : List Edge) (x : Fin 11→ℝ) : ℝ :=
      (es.map (fun e => e.1*x e.2.1*x e.2.2)).sum
    let softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    ∀ (es: List Edge) (x: Fin 11→ℝ) (h: Fin 5→ℝ) (label: Fin 11→Fin 5), avg (fun k b => energy es (fun i => x i*occ h k b (label i))) =
          softEnergy es x h label := by
  intro occ coef avg Edge energy softEnergy es x h label
  have avg_add (f g : Fin 5→Bool→ℝ) : avg (fun k b => f k b + g k b) = avg f + avg g := L_avg_add f g
  have avg_scale (t : ℝ) (f : Fin 5→Bool→ℝ) : avg (fun k b => t*f k b) = t*avg f := L_avg_scale t f
  have avg_pair (v z : ℝ) (h : Fin 5→ℝ) (i j : Fin 5) : avg (fun k b => (v*occ h k b i)*(z*occ h k b j)) = v*z*coef h i j := L_avg_pair v z h i j
  induction es with
  | nil => simp [energy,softEnergy,avg]
  | cons e es ih =>
    change avg (fun k b => e.1*(x e.2.1*occ h k b (label e.2.1))*(x e.2.2*occ h k b (label e.2.2))+
        energy es (fun i=>x i*occ h k b (label i))) = _ + _
    rw [avg_add (fun k b=>e.1*(x e.2.1*occ h k b (label e.2.1))*(x e.2.2*occ h k b (label e.2.2))) (fun k b=>energy es (fun i=>x i*occ h k b (label i))),ih]
    congr 1
    have hg : (fun k b=>e.1*(x e.2.1*occ h k b (label e.2.1))*(x e.2.2*occ h k b (label e.2.2))) =
        (fun k b=>e.1*((x e.2.1*occ h k b (label e.2.1))*(x e.2.2*occ h k b (label e.2.2)))) := by
      ext k b; ring
    rw [hg,avg_scale e.1 (fun k b=>(x e.2.1*occ h k b (label e.2.1))*(x e.2.2*occ h k b (label e.2.2))),avg_pair (x e.2.1) (x e.2.2) h (label e.2.1) (label e.2.2)];ring

private theorem L_avg_gt_of_forall :
    let avg (f : Fin 5 → Bool → ℝ) : ℝ := (∑k : Fin 5, (f k true + f k false))/10
    ∀ (f: Fin 5→Bool→ℝ) (t: ℝ) (_: ∀k b, t < f k b), t<avg f := by
  intro avg f t hf
  have hh : ∑ _k : Fin 5, (t+t) < ∑ k : Fin 5, (f k true+f k false) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => add_lt_add (hf k true) (hf k false))
  norm_num [Fin.sum_univ_succ] at hh
  norm_num [avg,Fin.sum_univ_succ]
  linarith

private theorem L_edges_cost :
    let Edge := ℝ×Fin 11×Fin 11
    let energy (es : List Edge) (x : Fin 11→ℝ) : ℝ :=
      (es.map (fun e => e.1*x e.2.1*x e.2.2)).sum
    let edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    ∀ (s: Fin 11→ℝ) (p q z: ℝ), energy (edges p q z) s = cost s p q z := by
  intro Edge energy edges cost s p q z
  simp [energy,edges,cost]; ring

private theorem L_regroup :
    ∀ (w: Fin 11→ℝ) (label: Fin 11→Fin 5) (g: Fin 5→ℝ), ∑ i,w i * g (label i) = ∑ j : Fin 5, (∑i : Fin 11, if label i=j then w i else 0)*g j := by
  intro w label g
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

private theorem L_cyc :
    ∀ (w:Fin 5→ℝ) (i:Fin 5), w i+w (i+1)+w (i+2)+w (i+3)+w (i+4) = ∑j,w j := by
  intro w i
  fin_cases i <;> simp [Fin.sum_univ_succ] <;> ring

private theorem L_geometry :
    let U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    ∀ (e:ℝ) (_: e ≤ 1/52) (W E:Fin 5→ℝ) (_:∑i,W i=1-e) (_:∑i,E i=e) (_:∀i,0 ≤ E i) (_:∀i,U W i ≤ 2/5), (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
            2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := by
  intro U e he W E wa ea en cap
  have cyc (w:Fin 5→ℝ) (i:Fin 5) : w i+w (i+1)+w (i+2)+w (i+3)+w (i+4) = ∑j,w j := L_cyc w i
  constructor
  · rw [Finset.sum_add_distrib,wa,ea];ring
  intro i
  have c1:=cap (i+1);have c2:=cap (i+2);have c3:=cap (i+3);have c4:=cap (i+4)
  simp [U] at c1 c2 c3 c4
  have wc:=cyc W i; rw [wa] at wc
  have ec:=cyc E i; rw [ea] at ec
  have m : 1/5-e ≤ W i := by linarith only [wc,c1,c2]
  have low : 2/5-2*e ≤ W i+W (i+2) := by linarith only [wc,c1,c2,c3,c4]
  have ecap : E i+E (i+2) ≤ e := by linarith only [ec,en (i+1),en (i+3),en (i+4)]
  have up:=cap i; dsimp [U] at up ⊢
  exact ⟨by linarith only [m,he,en i],by linarith only [m,he,en i],
    by linarith only [low,en i,en (i+2)],by linarith only [ecap,up]⟩

private theorem L_make_h :
    let U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    ∀ (L:Fin 5→ℝ) (e:ℝ) (_:∑j,L j=1) (_: ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e), ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
          ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := by
  intro U L e one geom
  have cyc (w:Fin 5→ℝ) (i:Fin 5) : w i+w (i+1)+w (i+2)+w (i+3)+w (i+4) = ∑j,w j := L_cyc w i
  let h:=fun i:Fin 5 => (U L (i+2)-U L (i+1))/(2*L i)
  refine ⟨h,?_,?_⟩
  · intro i
    have d : 0<2*L i := by linarith [(geom i).1]
    constructor
    · exact (le_div_iff₀ d).2 (by linarith only [(geom i).2.1,(geom (i+2)).2.2.1,(geom (i+1)).2.2.2])
    · exact (div_le_iff₀ d).2 (by linarith only [(geom i).2.1,(geom (i+2)).2.2.2,(geom (i+1)).2.2.1])
  · intro i
    have d : 2*L i ≠ 0 := by linarith [(geom i).1]
    have cancel := div_mul_cancel₀ (U L (i+2)-U L (i+1)) d
    have form : h i*(2*L i) = L (i+2)+L (i+4)-(L (i+1)+L (i+3)) := by
      simpa only [h,U,rot1,rot2] using cancel
    have c := cyc L i;rw [one] at c
    nlinarith only [c,form]

private theorem L_extract :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let _avg (f : Fin 5 → Bool → ℝ) : ℝ := (∑k : Fin 5, (f k true + f k false))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _energy (es : List Edge) (x : Fin 11→ℝ) : ℝ :=
      (es.map (fun e => e.1*x e.2.1*x e.2.2)).sum
    let softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    ∀ (w: Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (_:∀i,0 ≤ w i) (_:∑i,L i=1) (_:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (_:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (_: ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (_:softEnergy (edges p q z) w h lab ≤ 1/50), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef avg Edge energy softEnergy edges cost w p q z L h lab wn one ls hf fill thin
  have occ_mem (h : Fin 5→ℝ) (bound : ∀j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94) (k i : Fin 5) (b : Bool) : 0 ≤ occ h k b i ∧ occ h k b i ≤ 1 := L_occ_mem h bound k i b
  have cap_half (L h : Fin 5→ℝ) (one : ∑ i,L i=1) (fill : ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (k : Fin 5) (b : Bool) : ∑ i, occ h k b i * L i = 1/2 := L_cap_half L h one fill k b
  have energy_avg (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ) (label : Fin 11→Fin 5) : avg (fun k b => energy es (fun i => x i*occ h k b (label i))) =
        softEnergy es x h label := L_energy_avg es x h label
  have avg_gt_of_forall (f : Fin 5→Bool→ℝ) (t : ℝ) (hf : ∀k b, t < f k b) : t<avg f := L_avg_gt_of_forall f t hf
  have edges_cost (s : Fin 11→ℝ) (p q z : ℝ) : energy (edges p q z) s = cost s p q z := L_edges_cost s p q z
  have regroup (w : Fin 11→ℝ) (label : Fin 11→Fin 5) (g : Fin 5→ℝ) : ∑ i,w i * g (label i) = ∑ j : Fin 5, (∑i : Fin 11, if label i=j then w i else 0)*g j := L_regroup w label g
  have good : ∃k b,energy (edges p q z) (fun i=>w i*occ h k b (lab i)) ≤ 1/50 := by
    by_contra! bad
    have hh := avg_gt_of_forall (fun k b=>energy (edges p q z) (fun i=>w i*occ h k b (lab i))) (1/50) bad
    rw [energy_avg (edges p q z) w h lab] at hh
    exact (not_lt_of_ge thin) hh
  obtain ⟨k,b,low⟩ := good
  refine ⟨fun i=>w i*occ h k b (lab i),?_,?_,?_⟩
  · intro i
    have g:=occ_mem h hf k (lab i) b
    exact ⟨mul_nonneg (wn i) g.1,mul_le_of_le_one_right (wn i) g.2⟩
  · rw [regroup w lab (occ h k b)]
    simp_rw [ls]
    simpa only [mul_comm] using cap_half L h one fill k b
  · rw [edges_cost (fun i=>w i*occ h k b (lab i)) p q z] at low
    linarith only [low]

private theorem L_nominal_le :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    ∀ (L h:Fin 5→ℝ) (_:∑i,L i=1) (_: ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)), (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := by
  intro occ coef L h one fill
  have nominal (L h : Fin 5→ℝ) (one : ∑i,L i=1) (fill : ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : ∑i, coef h i (i+1)*L i*L (i+1)
        = 1/50-(∑i,(L i+L (i+2)-2/5)^2)/10 := L_nominal L h one fill
  rw [nominal L h one fill]
  have z : 0 ≤ ∑i : Fin 5,(L i+L (i+2)-2/5)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  linarith

private theorem L_adj_floor :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let alpha : ℝ := (1-2*(15/94:ℝ))/10
    let Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (h: Fin 5→ℝ) (_:Fine h) (i:Fin 5), alpha ≤ coef h i (i+1) := by
  intro occ coef alpha Fine h hf i
  have adj (h : Fin 5→ℝ) (i : Fin 5) : coef h i (i+1)=(1+h i-h (i+1))/10 := L_adj h i
  rw [adj]; unfold alpha; linarith only [(hf i).1,(hf (i+1)).2]

private theorem L_wrong_ceiling :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let gamma : ℝ := (3+2*(15/94:ℝ))/10
    let Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (h: Fin 5→ℝ) (_:Fine h) (i:Fin 5), coef h i (i+2) ≤ gamma := by
  intro occ coef gamma Fine h hf i
  have wrong (h : Fin 5→ℝ) (i : Fin 5) : coef h i (i+2)=(3-h i+h (i+2))/10 := L_wrong h i
  rw [wrong];unfold gamma; linarith only [(hf i).1,(hf (i+2)).2]

private theorem L_common_ceiling :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (h: Fin 5→ℝ) (_:Fine h) (i:Fin 5), coef h i i ≤ beta := by
  intro occ coef beta Fine h hf i
  have same (h : Fin 5→ℝ) (i : Fin 5) : coef h i i=9/20+(h i)^2/5 := L_same h i
  rw [same];unfold beta
  nlinarith only [mul_nonneg (sub_nonneg.mpr (hf i).2) (sub_nonneg.mpr (hf i).1)]

private theorem L_far_ceiling :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (h: Fin 5→ℝ) (_:Fine h) (i:Fin 5), coef h i (i+2) ≤ beta := by
  intro occ coef gamma beta Fine h hf i
  have wrong_ceiling (h : Fin 5→ℝ) (hf:Fine h) (i:Fin 5) : coef h i (i+2) ≤ gamma := L_wrong_ceiling h hf i
  exact (wrong_ceiling h hf i).trans (by norm_num [beta,gamma])

private theorem L_pay :
    let alpha : ℝ := (1-2*(15/94:ℝ))/10
    let gamma : ℝ := (3+2*(15/94:ℝ))/10
    let beta : ℝ := 9/20+(15/94:ℝ)^2/5
    ∀ (N P Q R X Y U V Z: ℝ) (p q r x y u v z: ℝ) (_:N ≤ 1/50) (_:0 ≤ P) (_:0 ≤ Q) (_:0 ≤ R) (_:0 ≤ X) (_:0 ≤ Y) (_:0 ≤ U) (_:0 ≤ V) (_:0 ≤ Z) (_:alpha ≤ p) (_:alpha ≤ q) (_:alpha ≤ r) (_:alpha ≤ x) (_:alpha ≤ y) (_:u ≤ gamma) (_:v ≤ gamma) (_:z ≤ beta) (_:46*(U+V) ≤ 9*(P+Q+R)) (_:47*Z ≤ 5*(X+Y)), N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := by
  intro alpha gamma beta N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have K : beta*Z+gamma*(U+V) ≤ alpha*((P+Q+R)+(X+Y)) :=
    phases (P+Q+R) (X+Y) (U+V) Z (by linarith only [pN,qN,rN]) (by linarith only [xN,yN]) s46 c47
  linarith only [hn,K,mul_le_mul_of_nonneg_right hp pN,mul_le_mul_of_nonneg_right hq qN,
    mul_le_mul_of_nonneg_right hr rN,mul_le_mul_of_nonneg_right hx xN,mul_le_mul_of_nonneg_right hy yN,
    mul_le_mul_of_nonneg_right hu uN,mul_le_mul_of_nonneg_right hv vN,mul_le_mul_of_nonneg_right hz zN]

private theorem L_good_coef_adj :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let alpha : ℝ := (1-2*(15/94:ℝ))/10
    let Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (h:Fin 5→ℝ) (_:Fine h) (i j:Fin 5) (_:j=i+1 ∨ i=j+1), alpha ≤ coef h i j := by
  intro occ coef alpha Fine h hf i j k
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have adj_floor (h : Fin 5→ℝ) (hf:Fine h) (i:Fin 5) : alpha ≤ coef h i (i+1) := L_adj_floor h hf i
  rcases k with k|k
  · rw [k]; exact adj_floor h hf i
  · rw [k,coef_symm];exact adj_floor h hf j

private theorem L_good_coef_wrong :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let gamma : ℝ := (3+2*(15/94:ℝ))/10
    let Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (h:Fin 5→ℝ) (_:Fine h) (i j:Fin 5) (_:j=i+2 ∨ i=j+2), coef h i j ≤ gamma := by
  intro occ coef gamma Fine h hf i j k
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have wrong_ceiling (h : Fin 5→ℝ) (hf:Fine h) (i:Fin 5) : coef h i (i+2) ≤ gamma := L_wrong_ceiling h hf i
  rcases k with k|k
  · rw [k];exact wrong_ceiling h hf i
  · rw [k,coef_symm];exact wrong_ceiling h hf j

private theorem L_good_coef_exc :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (h:Fin 5→ℝ) (_:Fine h) (i j:Fin 5) (_:i=j ∨ j=i+2 ∨ i=j+2), coef h i j ≤ beta := by
  intro occ coef beta Fine h hf i j k
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have common_ceiling (h : Fin 5→ℝ) (hf:Fine h) (i:Fin 5) : coef h i i ≤ beta := L_common_ceiling h hf i
  have far_ceiling (h : Fin 5→ℝ) (hf:Fine h) (i:Fin 5) : coef h i (i+2) ≤ beta := L_far_ceiling h hf i
  rcases k with k|k|k
  · rw [k];exact common_ceiling h hf j
  · rw [k];exact far_ceiling h hf i
  · rw [k,coef_symm];exact far_ceiling h hf j

set_option maxHeartbeats 2400000 in
private theorem L_contact000 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 1+w 2 ≤ 1/52) (_:w 0+w 8+w 9+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 0+w 4+w 5+w 6 ≤ 2/5) (_:w 3+w 7 ≤ 2/5) (_:w 4 ≤ w 8) (_:w 5 ≤ w 9) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 0,w 3,w 8+w 9+w 10,w 4+w 5+w 6,w 7]
  let D:Fin 5→ℝ := ![0,w 1+w 2,0,0,0]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![0,1,1,1,3,3,3,4,2,2,2]
  have wa : ∑i,W i=1-(w 1+w 2) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 1+w 2 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 1,wn 2]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 1+w 2) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 1+w 2) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (2:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 8 ≤ w 8+w 9+w 10 := by linarith only [wn 8,wn 9,wn 10]
  have charger:=shell_charge (w 1) (w 4) (w 8) (w 8+w 9+w 10) (wn 1) (wn 4) or mr (by linarith only [gr,wn 1,wn 2])
  have gs:= (gm (2:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 9 ≤ w 8+w 9+w 10 := by linarith only [wn 8,wn 9,wn 10]
  have charges:=shell_charge (w 2) (w 5) (w 9) (w 8+w 9+w 10) (wn 2) (wn 5) os ms (by linarith only [gs,wn 1,wn 2])
  have core:=core_charge (w 0) (w 1) (w 2) p z q (wn 1) (wn 2) dp.2 dz.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs10 : coef h 1 0 = coef h 0 1 := coef_symm h _ _
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 4*w 8+w 5*w 9)-(coef h 1 2)*(w 1*((w 8+w 9+w 10)-w 8))-(coef h 1 2)*(w 2*((w 8+w 9+w 10)-w 9))-(coef h 0 1)*(w 0*w 1*(1-p))-(coef h 0 1)*(w 0*w 2*(1-z))+(coef h 1 3)*(w 1*w 4)+(coef h 1 3)*(w 2*w 5)+(coef h 1 1)*(w 1*w 2*q) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs10,hcs32,hcs40]
    ring
  rw [idn]
  apply pay N (w 4*w 8+w 5*w 9) (w 1*((w 8+w 9+w 10)-w 8)) (w 2*((w 8+w 9+w 10)-w 9)) (w 0*w 1*(1-p)) (w 0*w 2*(1-z)) (w 1*w 4) (w 2*w 5) (w 1*w 2*q) (coef h 2 3) (coef h 1 2) (coef h 1 2) (coef h 0 1) (coef h 0 1) (coef h 1 3) (coef h 1 3) (coef h 1 1) hn
  · exact add_nonneg (mul_nonneg (wn 4) (wn 8)) (mul_nonneg (wn 5) (wn 9))
  · exact mul_nonneg (wn 1) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 2) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 1)) (sub_nonneg.mpr dp.2)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 2)) (sub_nonneg.mpr dz.2)
  · exact mul_nonneg (wn 1) (wn 4)
  · exact mul_nonneg (wn 2) (wn 5)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 2)) dq.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_exc h hf 1 1 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact001 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 1+w 2 ≤ 1/52) (_:w 0+w 8+w 9+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 0+w 4+w 5+w 6 ≤ 2/5) (_:w 3+w 7 ≤ 2/5) (_:w 4 ≤ w 8) (_:w 9 ≤ w 5) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 0,w 3,w 8+w 9+w 10,w 4+w 5+w 6,w 7]
  let D:Fin 5→ℝ := ![0,w 1,0,0,w 2]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![0,1,4,1,3,3,3,4,2,2,2]
  have wa : ∑i,W i=1-(w 1+w 2) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 1+w 2 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 1,wn 2]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 1+w 2) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 1+w 2) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (2:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 8 ≤ w 8+w 9+w 10 := by linarith only [wn 8,wn 9,wn 10]
  have charger:=shell_charge (w 1) (w 4) (w 8) (w 8+w 9+w 10) (wn 1) (wn 4) or mr (by linarith only [gr,wn 1,wn 2])
  have gs:= (gm (3:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 5 ≤ w 4+w 5+w 6 := by linarith only [wn 4,wn 5,wn 6]
  have charges:=shell_charge (w 2) (w 9) (w 5) (w 4+w 5+w 6) (wn 2) (wn 9) os ms (by linarith only [gs,wn 1,wn 2])
  have core:=core_charge (w 0) (w 1) (w 2) p z q (wn 1) (wn 2) dp.2 dz.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 4*w 8+w 5*w 9)-(coef h 1 2)*(w 1*((w 8+w 9+w 10)-w 8))-(coef h 4 3)*(w 2*((w 4+w 5+w 6)-w 5))-(coef h 0 1)*(w 0*w 1*(1-p))-(coef h 0 4)*(w 0*w 2*(1-z))+(coef h 1 3)*(w 1*w 4)+(coef h 4 2)*(w 2*w 9)+(coef h 1 4)*(w 1*w 2*q) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs32,hcs40,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 4*w 8+w 5*w 9) (w 1*((w 8+w 9+w 10)-w 8)) (w 2*((w 4+w 5+w 6)-w 5)) (w 0*w 1*(1-p)) (w 0*w 2*(1-z)) (w 1*w 4) (w 2*w 9) (w 1*w 2*q) (coef h 2 3) (coef h 1 2) (coef h 4 3) (coef h 0 1) (coef h 0 4) (coef h 1 3) (coef h 4 2) (coef h 1 4) hn
  · exact add_nonneg (mul_nonneg (wn 4) (wn 8)) (mul_nonneg (wn 5) (wn 9))
  · exact mul_nonneg (wn 1) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 2) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 1)) (sub_nonneg.mpr dp.2)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 2)) (sub_nonneg.mpr dz.2)
  · exact mul_nonneg (wn 1) (wn 4)
  · exact mul_nonneg (wn 2) (wn 9)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 2)) dq.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_exc h hf 1 4 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact010 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 1+w 2 ≤ 1/52) (_:w 0+w 8+w 9+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 0+w 4+w 5+w 6 ≤ 2/5) (_:w 3+w 7 ≤ 2/5) (_:w 8 ≤ w 4) (_:w 5 ≤ w 9) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 0,w 3,w 8+w 9+w 10,w 4+w 5+w 6,w 7]
  let D:Fin 5→ℝ := ![0,w 2,0,0,w 1]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![0,4,1,1,3,3,3,4,2,2,2]
  have wa : ∑i,W i=1-(w 1+w 2) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 1+w 2 := by simp [D,Fin.sum_univ_succ,add_comm]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 1,wn 2]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 1+w 2) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 1+w 2) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (3:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 4 ≤ w 4+w 5+w 6 := by linarith only [wn 4,wn 5,wn 6]
  have charger:=shell_charge (w 1) (w 8) (w 4) (w 4+w 5+w 6) (wn 1) (wn 8) or mr (by linarith only [gr,wn 1,wn 2])
  have gs:= (gm (2:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 9 ≤ w 8+w 9+w 10 := by linarith only [wn 8,wn 9,wn 10]
  have charges:=shell_charge (w 2) (w 5) (w 9) (w 8+w 9+w 10) (wn 2) (wn 5) os ms (by linarith only [gs,wn 1,wn 2])
  have core:=core_charge (w 0) (w 1) (w 2) p z q (wn 1) (wn 2) dp.2 dz.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs10 : coef h 1 0 = coef h 0 1 := coef_symm h _ _
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs41 : coef h 4 1 = coef h 1 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 4*w 8+w 5*w 9)-(coef h 4 3)*(w 1*((w 4+w 5+w 6)-w 4))-(coef h 1 2)*(w 2*((w 8+w 9+w 10)-w 9))-(coef h 0 4)*(w 0*w 1*(1-p))-(coef h 0 1)*(w 0*w 2*(1-z))+(coef h 4 2)*(w 1*w 8)+(coef h 1 3)*(w 2*w 5)+(coef h 4 1)*(w 1*w 2*q) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs10,hcs32,hcs40,hcs41,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 4*w 8+w 5*w 9) (w 1*((w 4+w 5+w 6)-w 4)) (w 2*((w 8+w 9+w 10)-w 9)) (w 0*w 1*(1-p)) (w 0*w 2*(1-z)) (w 1*w 8) (w 2*w 5) (w 1*w 2*q) (coef h 2 3) (coef h 4 3) (coef h 1 2) (coef h 0 4) (coef h 0 1) (coef h 4 2) (coef h 1 3) (coef h 4 1) hn
  · exact add_nonneg (mul_nonneg (wn 4) (wn 8)) (mul_nonneg (wn 5) (wn 9))
  · exact mul_nonneg (wn 1) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 2) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 1)) (sub_nonneg.mpr dp.2)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 2)) (sub_nonneg.mpr dz.2)
  · exact mul_nonneg (wn 1) (wn 8)
  · exact mul_nonneg (wn 2) (wn 5)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 2)) dq.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_exc h hf 4 1 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact011 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 1+w 2 ≤ 1/52) (_:w 0+w 8+w 9+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 0+w 4+w 5+w 6 ≤ 2/5) (_:w 3+w 7 ≤ 2/5) (_:w 8 ≤ w 4) (_:w 9 ≤ w 5) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 0,w 3,w 8+w 9+w 10,w 4+w 5+w 6,w 7]
  let D:Fin 5→ℝ := ![0,0,0,0,w 1+w 2]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![0,4,4,1,3,3,3,4,2,2,2]
  have wa : ∑i,W i=1-(w 1+w 2) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 1+w 2 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 1,wn 2]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 1+w 2) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 1+w 2) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (3:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 4 ≤ w 4+w 5+w 6 := by linarith only [wn 4,wn 5,wn 6]
  have charger:=shell_charge (w 1) (w 8) (w 4) (w 4+w 5+w 6) (wn 1) (wn 8) or mr (by linarith only [gr,wn 1,wn 2])
  have gs:= (gm (3:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 5 ≤ w 4+w 5+w 6 := by linarith only [wn 4,wn 5,wn 6]
  have charges:=shell_charge (w 2) (w 9) (w 5) (w 4+w 5+w 6) (wn 2) (wn 9) os ms (by linarith only [gs,wn 1,wn 2])
  have core:=core_charge (w 0) (w 1) (w 2) p z q (wn 1) (wn 2) dp.2 dz.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 4*w 8+w 5*w 9)-(coef h 4 3)*(w 1*((w 4+w 5+w 6)-w 4))-(coef h 4 3)*(w 2*((w 4+w 5+w 6)-w 5))-(coef h 0 4)*(w 0*w 1*(1-p))-(coef h 0 4)*(w 0*w 2*(1-z))+(coef h 4 2)*(w 1*w 8)+(coef h 4 2)*(w 2*w 9)+(coef h 4 4)*(w 1*w 2*q) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs32,hcs40,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 4*w 8+w 5*w 9) (w 1*((w 4+w 5+w 6)-w 4)) (w 2*((w 4+w 5+w 6)-w 5)) (w 0*w 1*(1-p)) (w 0*w 2*(1-z)) (w 1*w 8) (w 2*w 9) (w 1*w 2*q) (coef h 2 3) (coef h 4 3) (coef h 4 3) (coef h 0 4) (coef h 0 4) (coef h 4 2) (coef h 4 2) (coef h 4 4) hn
  · exact add_nonneg (mul_nonneg (wn 4) (wn 8)) (mul_nonneg (wn 5) (wn 9))
  · exact mul_nonneg (wn 1) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 2) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 1)) (sub_nonneg.mpr dp.2)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 2)) (sub_nonneg.mpr dz.2)
  · exact mul_nonneg (wn 1) (wn 8)
  · exact mul_nonneg (wn 2) (wn 9)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 2)) dq.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_exc h hf 4 4 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact100 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 2+w 0 ≤ 1/52) (_:w 1+w 9+w 7+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 1+w 5+w 3+w 6 ≤ 2/5) (_:w 4+w 8 ≤ 2/5) (_:w 5 ≤ w 9) (_:w 3 ≤ w 7) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 1,w 4,w 9+w 7+w 10,w 5+w 3+w 6,w 8]
  let D:Fin 5→ℝ := ![0,w 2+w 0,0,0,0]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![1,0,1,3,1,3,3,2,4,2,2]
  have wa : ∑i,W i=1-(w 2+w 0) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 2+w 0 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 2,wn 0]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 2+w 0) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 2+w 0) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (2:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 9 ≤ w 9+w 7+w 10 := by linarith only [wn 9,wn 7,wn 10]
  have charger:=shell_charge (w 2) (w 5) (w 9) (w 9+w 7+w 10) (wn 2) (wn 5) or mr (by linarith only [gr,wn 2,wn 0])
  have gs:= (gm (2:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 7 ≤ w 9+w 7+w 10 := by linarith only [wn 9,wn 7,wn 10]
  have charges:=shell_charge (w 0) (w 3) (w 7) (w 9+w 7+w 10) (wn 0) (wn 3) os ms (by linarith only [gs,wn 2,wn 0])
  have core:=core_charge (w 1) (w 2) (w 0) q p z (wn 2) (wn 0) dq.2 dp.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs10 : coef h 1 0 = coef h 0 1 := coef_symm h _ _
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 5*w 9+w 3*w 7)-(coef h 1 2)*(w 2*((w 9+w 7+w 10)-w 9))-(coef h 1 2)*(w 0*((w 9+w 7+w 10)-w 7))-(coef h 0 1)*(w 1*w 2*(1-q))-(coef h 0 1)*(w 1*w 0*(1-p))+(coef h 1 3)*(w 2*w 5)+(coef h 1 3)*(w 0*w 3)+(coef h 1 1)*(w 2*w 0*z) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs10,hcs32,hcs40]
    ring
  rw [idn]
  apply pay N (w 5*w 9+w 3*w 7) (w 2*((w 9+w 7+w 10)-w 9)) (w 0*((w 9+w 7+w 10)-w 7)) (w 1*w 2*(1-q)) (w 1*w 0*(1-p)) (w 2*w 5) (w 0*w 3) (w 2*w 0*z) (coef h 2 3) (coef h 1 2) (coef h 1 2) (coef h 0 1) (coef h 0 1) (coef h 1 3) (coef h 1 3) (coef h 1 1) hn
  · exact add_nonneg (mul_nonneg (wn 5) (wn 9)) (mul_nonneg (wn 3) (wn 7))
  · exact mul_nonneg (wn 2) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 0) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 2)) (sub_nonneg.mpr dq.2)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 0)) (sub_nonneg.mpr dp.2)
  · exact mul_nonneg (wn 2) (wn 5)
  · exact mul_nonneg (wn 0) (wn 3)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 0)) dz.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_exc h hf 1 1 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact101 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 2+w 0 ≤ 1/52) (_:w 1+w 9+w 7+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 1+w 5+w 3+w 6 ≤ 2/5) (_:w 4+w 8 ≤ 2/5) (_:w 5 ≤ w 9) (_:w 7 ≤ w 3) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 1,w 4,w 9+w 7+w 10,w 5+w 3+w 6,w 8]
  let D:Fin 5→ℝ := ![0,w 2,0,0,w 0]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![4,0,1,3,1,3,3,2,4,2,2]
  have wa : ∑i,W i=1-(w 2+w 0) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 2+w 0 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 2,wn 0]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 2+w 0) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 2+w 0) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (2:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 9 ≤ w 9+w 7+w 10 := by linarith only [wn 9,wn 7,wn 10]
  have charger:=shell_charge (w 2) (w 5) (w 9) (w 9+w 7+w 10) (wn 2) (wn 5) or mr (by linarith only [gr,wn 2,wn 0])
  have gs:= (gm (3:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 3 ≤ w 5+w 3+w 6 := by linarith only [wn 5,wn 3,wn 6]
  have charges:=shell_charge (w 0) (w 7) (w 3) (w 5+w 3+w 6) (wn 0) (wn 7) os ms (by linarith only [gs,wn 2,wn 0])
  have core:=core_charge (w 1) (w 2) (w 0) q p z (wn 2) (wn 0) dq.2 dp.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 5*w 9+w 3*w 7)-(coef h 1 2)*(w 2*((w 9+w 7+w 10)-w 9))-(coef h 4 3)*(w 0*((w 5+w 3+w 6)-w 3))-(coef h 0 1)*(w 1*w 2*(1-q))-(coef h 0 4)*(w 1*w 0*(1-p))+(coef h 1 3)*(w 2*w 5)+(coef h 4 2)*(w 0*w 7)+(coef h 1 4)*(w 2*w 0*z) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs32,hcs40,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 5*w 9+w 3*w 7) (w 2*((w 9+w 7+w 10)-w 9)) (w 0*((w 5+w 3+w 6)-w 3)) (w 1*w 2*(1-q)) (w 1*w 0*(1-p)) (w 2*w 5) (w 0*w 7) (w 2*w 0*z) (coef h 2 3) (coef h 1 2) (coef h 4 3) (coef h 0 1) (coef h 0 4) (coef h 1 3) (coef h 4 2) (coef h 1 4) hn
  · exact add_nonneg (mul_nonneg (wn 5) (wn 9)) (mul_nonneg (wn 3) (wn 7))
  · exact mul_nonneg (wn 2) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 0) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 2)) (sub_nonneg.mpr dq.2)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 0)) (sub_nonneg.mpr dp.2)
  · exact mul_nonneg (wn 2) (wn 5)
  · exact mul_nonneg (wn 0) (wn 7)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 0)) dz.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_exc h hf 1 4 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact110 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 2+w 0 ≤ 1/52) (_:w 1+w 9+w 7+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 1+w 5+w 3+w 6 ≤ 2/5) (_:w 4+w 8 ≤ 2/5) (_:w 9 ≤ w 5) (_:w 3 ≤ w 7) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 1,w 4,w 9+w 7+w 10,w 5+w 3+w 6,w 8]
  let D:Fin 5→ℝ := ![0,w 0,0,0,w 2]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![1,0,4,3,1,3,3,2,4,2,2]
  have wa : ∑i,W i=1-(w 2+w 0) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 2+w 0 := by simp [D,Fin.sum_univ_succ,add_comm]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 2,wn 0]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 2+w 0) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 2+w 0) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (3:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 5 ≤ w 5+w 3+w 6 := by linarith only [wn 5,wn 3,wn 6]
  have charger:=shell_charge (w 2) (w 9) (w 5) (w 5+w 3+w 6) (wn 2) (wn 9) or mr (by linarith only [gr,wn 2,wn 0])
  have gs:= (gm (2:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 7 ≤ w 9+w 7+w 10 := by linarith only [wn 9,wn 7,wn 10]
  have charges:=shell_charge (w 0) (w 3) (w 7) (w 9+w 7+w 10) (wn 0) (wn 3) os ms (by linarith only [gs,wn 2,wn 0])
  have core:=core_charge (w 1) (w 2) (w 0) q p z (wn 2) (wn 0) dq.2 dp.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs10 : coef h 1 0 = coef h 0 1 := coef_symm h _ _
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs41 : coef h 4 1 = coef h 1 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 5*w 9+w 3*w 7)-(coef h 4 3)*(w 2*((w 5+w 3+w 6)-w 5))-(coef h 1 2)*(w 0*((w 9+w 7+w 10)-w 7))-(coef h 0 4)*(w 1*w 2*(1-q))-(coef h 0 1)*(w 1*w 0*(1-p))+(coef h 4 2)*(w 2*w 9)+(coef h 1 3)*(w 0*w 3)+(coef h 4 1)*(w 2*w 0*z) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs10,hcs32,hcs40,hcs41,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 5*w 9+w 3*w 7) (w 2*((w 5+w 3+w 6)-w 5)) (w 0*((w 9+w 7+w 10)-w 7)) (w 1*w 2*(1-q)) (w 1*w 0*(1-p)) (w 2*w 9) (w 0*w 3) (w 2*w 0*z) (coef h 2 3) (coef h 4 3) (coef h 1 2) (coef h 0 4) (coef h 0 1) (coef h 4 2) (coef h 1 3) (coef h 4 1) hn
  · exact add_nonneg (mul_nonneg (wn 5) (wn 9)) (mul_nonneg (wn 3) (wn 7))
  · exact mul_nonneg (wn 2) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 0) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 2)) (sub_nonneg.mpr dq.2)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 0)) (sub_nonneg.mpr dp.2)
  · exact mul_nonneg (wn 2) (wn 9)
  · exact mul_nonneg (wn 0) (wn 3)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 0)) dz.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_exc h hf 4 1 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact111 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 2+w 0 ≤ 1/52) (_:w 1+w 9+w 7+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 1+w 5+w 3+w 6 ≤ 2/5) (_:w 4+w 8 ≤ 2/5) (_:w 9 ≤ w 5) (_:w 7 ≤ w 3) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 1,w 4,w 9+w 7+w 10,w 5+w 3+w 6,w 8]
  let D:Fin 5→ℝ := ![0,0,0,0,w 2+w 0]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![4,0,4,3,1,3,3,2,4,2,2]
  have wa : ∑i,W i=1-(w 2+w 0) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 2+w 0 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 2,wn 0]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 2+w 0) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 2+w 0) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (3:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 5 ≤ w 5+w 3+w 6 := by linarith only [wn 5,wn 3,wn 6]
  have charger:=shell_charge (w 2) (w 9) (w 5) (w 5+w 3+w 6) (wn 2) (wn 9) or mr (by linarith only [gr,wn 2,wn 0])
  have gs:= (gm (3:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 3 ≤ w 5+w 3+w 6 := by linarith only [wn 5,wn 3,wn 6]
  have charges:=shell_charge (w 0) (w 7) (w 3) (w 5+w 3+w 6) (wn 0) (wn 7) os ms (by linarith only [gs,wn 2,wn 0])
  have core:=core_charge (w 1) (w 2) (w 0) q p z (wn 2) (wn 0) dq.2 dp.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 5*w 9+w 3*w 7)-(coef h 4 3)*(w 2*((w 5+w 3+w 6)-w 5))-(coef h 4 3)*(w 0*((w 5+w 3+w 6)-w 3))-(coef h 0 4)*(w 1*w 2*(1-q))-(coef h 0 4)*(w 1*w 0*(1-p))+(coef h 4 2)*(w 2*w 9)+(coef h 4 2)*(w 0*w 7)+(coef h 4 4)*(w 2*w 0*z) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs32,hcs40,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 5*w 9+w 3*w 7) (w 2*((w 5+w 3+w 6)-w 5)) (w 0*((w 5+w 3+w 6)-w 3)) (w 1*w 2*(1-q)) (w 1*w 0*(1-p)) (w 2*w 9) (w 0*w 7) (w 2*w 0*z) (coef h 2 3) (coef h 4 3) (coef h 4 3) (coef h 0 4) (coef h 0 4) (coef h 4 2) (coef h 4 2) (coef h 4 4) hn
  · exact add_nonneg (mul_nonneg (wn 5) (wn 9)) (mul_nonneg (wn 3) (wn 7))
  · exact mul_nonneg (wn 2) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 0) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 2)) (sub_nonneg.mpr dq.2)
  · exact mul_nonneg (mul_nonneg (wn 1) (wn 0)) (sub_nonneg.mpr dp.2)
  · exact mul_nonneg (wn 2) (wn 9)
  · exact mul_nonneg (wn 0) (wn 7)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 0)) dz.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_exc h hf 4 4 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact200 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 0+w 1 ≤ 1/52) (_:w 2+w 7+w 8+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 2+w 3+w 4+w 6 ≤ 2/5) (_:w 5+w 9 ≤ 2/5) (_:w 3 ≤ w 7) (_:w 4 ≤ w 8) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 2,w 5,w 7+w 8+w 10,w 3+w 4+w 6,w 9]
  let D:Fin 5→ℝ := ![0,w 0+w 1,0,0,0]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![1,1,0,3,3,1,3,2,2,4,2]
  have wa : ∑i,W i=1-(w 0+w 1) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 0+w 1 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 0,wn 1]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 0+w 1) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 0+w 1) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (2:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 7 ≤ w 7+w 8+w 10 := by linarith only [wn 7,wn 8,wn 10]
  have charger:=shell_charge (w 0) (w 3) (w 7) (w 7+w 8+w 10) (wn 0) (wn 3) or mr (by linarith only [gr,wn 0,wn 1])
  have gs:= (gm (2:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 8 ≤ w 7+w 8+w 10 := by linarith only [wn 7,wn 8,wn 10]
  have charges:=shell_charge (w 1) (w 4) (w 8) (w 7+w 8+w 10) (wn 1) (wn 4) os ms (by linarith only [gs,wn 0,wn 1])
  have core:=core_charge (w 2) (w 0) (w 1) z q p (wn 0) (wn 1) dz.2 dq.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs10 : coef h 1 0 = coef h 0 1 := coef_symm h _ _
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 3*w 7+w 4*w 8)-(coef h 1 2)*(w 0*((w 7+w 8+w 10)-w 7))-(coef h 1 2)*(w 1*((w 7+w 8+w 10)-w 8))-(coef h 0 1)*(w 2*w 0*(1-z))-(coef h 0 1)*(w 2*w 1*(1-q))+(coef h 1 3)*(w 0*w 3)+(coef h 1 3)*(w 1*w 4)+(coef h 1 1)*(w 0*w 1*p) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs10,hcs32,hcs40]
    ring
  rw [idn]
  apply pay N (w 3*w 7+w 4*w 8) (w 0*((w 7+w 8+w 10)-w 7)) (w 1*((w 7+w 8+w 10)-w 8)) (w 2*w 0*(1-z)) (w 2*w 1*(1-q)) (w 0*w 3) (w 1*w 4) (w 0*w 1*p) (coef h 2 3) (coef h 1 2) (coef h 1 2) (coef h 0 1) (coef h 0 1) (coef h 1 3) (coef h 1 3) (coef h 1 1) hn
  · exact add_nonneg (mul_nonneg (wn 3) (wn 7)) (mul_nonneg (wn 4) (wn 8))
  · exact mul_nonneg (wn 0) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 1) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 0)) (sub_nonneg.mpr dz.2)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 1)) (sub_nonneg.mpr dq.2)
  · exact mul_nonneg (wn 0) (wn 3)
  · exact mul_nonneg (wn 1) (wn 4)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 1)) dp.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_exc h hf 1 1 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact201 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 0+w 1 ≤ 1/52) (_:w 2+w 7+w 8+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 2+w 3+w 4+w 6 ≤ 2/5) (_:w 5+w 9 ≤ 2/5) (_:w 3 ≤ w 7) (_:w 8 ≤ w 4) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 2,w 5,w 7+w 8+w 10,w 3+w 4+w 6,w 9]
  let D:Fin 5→ℝ := ![0,w 0,0,0,w 1]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![1,4,0,3,3,1,3,2,2,4,2]
  have wa : ∑i,W i=1-(w 0+w 1) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 0+w 1 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 0,wn 1]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 0+w 1) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 0+w 1) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (2:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 7 ≤ w 7+w 8+w 10 := by linarith only [wn 7,wn 8,wn 10]
  have charger:=shell_charge (w 0) (w 3) (w 7) (w 7+w 8+w 10) (wn 0) (wn 3) or mr (by linarith only [gr,wn 0,wn 1])
  have gs:= (gm (3:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 4 ≤ w 3+w 4+w 6 := by linarith only [wn 3,wn 4,wn 6]
  have charges:=shell_charge (w 1) (w 8) (w 4) (w 3+w 4+w 6) (wn 1) (wn 8) os ms (by linarith only [gs,wn 0,wn 1])
  have core:=core_charge (w 2) (w 0) (w 1) z q p (wn 0) (wn 1) dz.2 dq.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 3*w 7+w 4*w 8)-(coef h 1 2)*(w 0*((w 7+w 8+w 10)-w 7))-(coef h 4 3)*(w 1*((w 3+w 4+w 6)-w 4))-(coef h 0 1)*(w 2*w 0*(1-z))-(coef h 0 4)*(w 2*w 1*(1-q))+(coef h 1 3)*(w 0*w 3)+(coef h 4 2)*(w 1*w 8)+(coef h 1 4)*(w 0*w 1*p) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs32,hcs40,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 3*w 7+w 4*w 8) (w 0*((w 7+w 8+w 10)-w 7)) (w 1*((w 3+w 4+w 6)-w 4)) (w 2*w 0*(1-z)) (w 2*w 1*(1-q)) (w 0*w 3) (w 1*w 8) (w 0*w 1*p) (coef h 2 3) (coef h 1 2) (coef h 4 3) (coef h 0 1) (coef h 0 4) (coef h 1 3) (coef h 4 2) (coef h 1 4) hn
  · exact add_nonneg (mul_nonneg (wn 3) (wn 7)) (mul_nonneg (wn 4) (wn 8))
  · exact mul_nonneg (wn 0) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 1) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 0)) (sub_nonneg.mpr dz.2)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 1)) (sub_nonneg.mpr dq.2)
  · exact mul_nonneg (wn 0) (wn 3)
  · exact mul_nonneg (wn 1) (wn 8)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 1)) dp.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_exc h hf 1 4 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact210 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 0+w 1 ≤ 1/52) (_:w 2+w 7+w 8+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 2+w 3+w 4+w 6 ≤ 2/5) (_:w 5+w 9 ≤ 2/5) (_:w 7 ≤ w 3) (_:w 4 ≤ w 8) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 2,w 5,w 7+w 8+w 10,w 3+w 4+w 6,w 9]
  let D:Fin 5→ℝ := ![0,w 1,0,0,w 0]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![4,1,0,3,3,1,3,2,2,4,2]
  have wa : ∑i,W i=1-(w 0+w 1) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 0+w 1 := by simp [D,Fin.sum_univ_succ,add_comm]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 0,wn 1]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 0+w 1) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 0+w 1) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (3:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 3 ≤ w 3+w 4+w 6 := by linarith only [wn 3,wn 4,wn 6]
  have charger:=shell_charge (w 0) (w 7) (w 3) (w 3+w 4+w 6) (wn 0) (wn 7) or mr (by linarith only [gr,wn 0,wn 1])
  have gs:= (gm (2:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 8 ≤ w 7+w 8+w 10 := by linarith only [wn 7,wn 8,wn 10]
  have charges:=shell_charge (w 1) (w 4) (w 8) (w 7+w 8+w 10) (wn 1) (wn 4) os ms (by linarith only [gs,wn 0,wn 1])
  have core:=core_charge (w 2) (w 0) (w 1) z q p (wn 0) (wn 1) dz.2 dq.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs10 : coef h 1 0 = coef h 0 1 := coef_symm h _ _
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs41 : coef h 4 1 = coef h 1 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 3*w 7+w 4*w 8)-(coef h 4 3)*(w 0*((w 3+w 4+w 6)-w 3))-(coef h 1 2)*(w 1*((w 7+w 8+w 10)-w 8))-(coef h 0 4)*(w 2*w 0*(1-z))-(coef h 0 1)*(w 2*w 1*(1-q))+(coef h 4 2)*(w 0*w 7)+(coef h 1 3)*(w 1*w 4)+(coef h 4 1)*(w 0*w 1*p) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs10,hcs32,hcs40,hcs41,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 3*w 7+w 4*w 8) (w 0*((w 3+w 4+w 6)-w 3)) (w 1*((w 7+w 8+w 10)-w 8)) (w 2*w 0*(1-z)) (w 2*w 1*(1-q)) (w 0*w 7) (w 1*w 4) (w 0*w 1*p) (coef h 2 3) (coef h 4 3) (coef h 1 2) (coef h 0 4) (coef h 0 1) (coef h 4 2) (coef h 1 3) (coef h 4 1) hn
  · exact add_nonneg (mul_nonneg (wn 3) (wn 7)) (mul_nonneg (wn 4) (wn 8))
  · exact mul_nonneg (wn 0) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 1) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 0)) (sub_nonneg.mpr dz.2)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 1)) (sub_nonneg.mpr dq.2)
  · exact mul_nonneg (wn 0) (wn 7)
  · exact mul_nonneg (wn 1) (wn 4)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 1)) dp.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 1 2 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_adj h hf 0 1 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_wrong h hf 1 3 (by decide)
  · exact good_coef_exc h hf 4 1 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

set_option maxHeartbeats 2400000 in
private theorem L_contact211 :
    let occ (h : Fin 5 → ℝ) (k : Fin 5) (b : Bool) (i : Fin 5) : ℝ :=
      if i = k then if b then 1/2+h k else 1/2-h k
      else if b then if i=k+1 ∨ i=k+3 then 1 else 0
      else if i=k+2 ∨ i=k+4 then 1 else 0
    let coef (h : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
      (∑ k : Fin 5, (occ h k true i * occ h k true j + occ h k false i * occ h k false j))/10
    let Edge := ℝ×Fin 11×Fin 11
    let _softEnergy (es : List Edge) (x : Fin 11→ℝ) (h : Fin 5→ℝ)
        (label : Fin 11→Fin 5) : ℝ :=
      (es.map (fun e=>e.1*x e.2.1*x e.2.2*coef h (label e.2.1) (label e.2.2))).sum
    let _edges (p q z : ℝ) : List Edge := [(p,0,1),(q,1,2),(z,2,0),(1,0,3),(1,0,7),(1,1,4),(1,1,8),(1,2,5),(1,2,9),(1,3,8),(1,3,9),(1,3,10),(1,4,7),(1,4,9),(1,4,10),(1,5,7),(1,5,8),(1,5,10),(1,6,7),(1,6,8),(1,6,9),(1,6,10)]
    let cost (s : Fin 11→ℝ) (p q z : ℝ) : ℝ :=
      p*s 0*s 1+q*s 1*s 2+z*s 2*s 0+s 0*(s 3+s 7)+s 1*(s 4+s 8)+s 2*(s 5+s 9)+
      (s 3+s 4+s 5+s 6)*(s 7+s 8+s 9+s 10)-(s 3*s 7+s 4*s 8+s 5*s 9)
    let _U (w : Fin 5→ℝ) (i : Fin 5) : ℝ := w i+w (i+2)
    let _alpha : ℝ := (1-2*(15/94:ℝ))/10
    let _gamma : ℝ := (3+2*(15/94:ℝ))/10
    let _beta : ℝ := 9/20+(15/94:ℝ)^2/5
    let _Fine (h : Fin 5→ℝ) : Prop := ∀ j,-(15/94:ℝ) ≤ h j ∧ h j ≤ 15/94
    ∀ (w:Fin 11→ℝ) (p q z:ℝ) (_:∀i,0 ≤ w i) (_:∑i,w i=1) (_:w 0+w 1 ≤ 1/52) (_:w 2+w 7+w 8+w 10 ≤ 2/5) (_:w 3+w 4+w 5+w 6 ≤ 2/5) (_:w 7+w 8+w 9+w 10 ≤ 2/5) (_:w 2+w 3+w 4+w 6 ≤ 2/5) (_:w 5+w 9 ≤ 2/5) (_:w 7 ≤ w 3) (_:w 8 ≤ w 4) (_:0 ≤ p ∧ p ≤ 1) (_:0 ≤ q ∧ q ≤ 1) (_:0 ≤ z ∧ z ≤ 1) (_:p+q+z ≤ 2), ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := by
  intro occ coef Edge softEnergy edges cost U alpha gamma beta Fine w p q z wn one he c0 c1 c2 c3 c4 or os dp dq dz dd
  have coef_symm (h : Fin 5→ℝ) (i j : Fin 5) : coef h i j = coef h j i := L_coef_symm h i j
  have geometry (e:ℝ) (he : e ≤ 1/52) (W E:Fin 5→ℝ) (wa:∑i,W i=1-e) (ea:∑i,E i=e) (en:∀i,0 ≤ E i) (cap:∀i,U W i ≤ 2/5) : (∑i,(W i+E i))=1 ∧ ∀i, (0<W i+E i) ∧ 47*e ≤ 5*(W i+E i) ∧
          2/5-2*e ≤ U (fun j=>W j+E j) i ∧ U (fun j=>W j+E j) i ≤ 2/5+e := L_geometry e he W E wa ea en cap
  have make_h (L:Fin 5→ℝ) (e:ℝ) (one:∑j,L j=1) (geom : ∀i,0<L i ∧ 47*e ≤ 5*L i ∧ 2/5-2*e ≤ U L i ∧ U L i ≤ 2/5+e) : ∃ h:Fin 5→ℝ, (∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) ∧
        ∀i, (1/2+h i)*L i=1/2-L (i+1)-L (i+3) := L_make_h L e one geom
  have extract (w : Fin 11→ℝ) (p q z:ℝ) (L h:Fin 5→ℝ) (lab:Fin 11→Fin 5) (wn:∀i,0 ≤ w i) (one:∑i,L i=1) (ls:∀j,(∑i:Fin 11,if lab i=j then w i else 0)=L j) (hf:∀i,-(15/94:ℝ) ≤ h i ∧ h i ≤ 15/94) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) (thin:softEnergy (edges p q z) w h lab ≤ 1/50) : ∃ s:Fin 11→ℝ,(∀i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑i,s i)=1/2 ∧ 50*cost s p q z ≤ 1 := L_extract w p q z L h lab wn one ls hf fill thin
  have nominal_le (L h:Fin 5→ℝ) (one:∑i,L i=1) (fill : ∀i,(1/2+h i)*L i=1/2-L (i+1)-L (i+3)) : (∑i,coef h i (i+1)*L i*L (i+1)) ≤ 1/50 := L_nominal_le L h one fill
  have pay (N P Q R X Y U V Z : ℝ) (p q r x y u v z : ℝ) (hn:N ≤ 1/50) (pN:0 ≤ P) (qN:0 ≤ Q) (rN:0 ≤ R) (xN:0 ≤ X) (yN:0 ≤ Y) (uN:0 ≤ U) (vN:0 ≤ V) (zN:0 ≤ Z) (hp:alpha ≤ p) (hq:alpha ≤ q) (hr:alpha ≤ r) (hx:alpha ≤ x) (hy:alpha ≤ y) (hu:u ≤ gamma) (hv:v ≤ gamma) (hz:z ≤ beta) (s46:46*(U+V) ≤ 9*(P+Q+R)) (c47:47*Z ≤ 5*(X+Y)) : N-p*P-q*Q-r*R-x*X-y*Y+u*U+v*V+z*Z ≤ 1/50 := L_pay N P Q R X Y U V Z p q r x y u v z hn pN qN rN xN yN uN vN zN hp hq hr hx hy hu hv hz s46 c47
  have good_coef_adj (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+1 ∨ i=j+1) : alpha ≤ coef h i j := L_good_coef_adj h hf i j k
  have good_coef_wrong (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:j=i+2 ∨ i=j+2) : coef h i j ≤ gamma := L_good_coef_wrong h hf i j k
  have good_coef_exc (h:Fin 5→ℝ) (hf:Fine h) (i j:Fin 5) (k:i=j ∨ j=i+2 ∨ i=j+2) : coef h i j ≤ beta := L_good_coef_exc h hf i j k
  let W:Fin 5→ℝ := ![w 2,w 5,w 7+w 8+w 10,w 3+w 4+w 6,w 9]
  let D:Fin 5→ℝ := ![0,0,0,0,w 0+w 1]
  let L:=fun i=> W i+D i
  let lab:Fin 11→Fin 5 := ![4,4,0,3,3,1,3,2,2,4,2]
  have wa : ∑i,W i=1-(w 0+w 1) := by
    simp [W,Fin.sum_univ_succ] at one ⊢
    linarith only [one]
  have da : ∑i,D i=w 0+w 1 := by simp [D,Fin.sum_univ_succ]
  have dn (i:Fin 5) : 0 ≤ D i := by
    fin_cases i <;> simp [D]
    all_goals linarith only [wn 0,wn 1]
  have caps (i:Fin 5) : U W i ≤ 2/5 := by
    fin_cases i <;> simp [U,W] <;> linarith only [c0,c1,c2,c3,c4]
  obtain ⟨oneL,gm⟩:=geometry (w 0+w 1) he W D wa da dn caps
  obtain ⟨h,hf,fill⟩:=make_h L (w 0+w 1) oneL gm
  have labs (j:Fin 5) : (∑i:Fin 11,if lab i=j then w i else 0)=L j := by
    fin_cases j <;> simp [lab,L,W,D,Fin.sum_univ_succ] <;> ring
  apply extract w p q z L h lab wn oneL labs hf fill
  let N := ∑i,coef h i (i+1)*L i*L (i+1)
  have hn : N ≤ 1/50 := nominal_le L h oneL fill
  have g0:= (gm (0:Fin 5)).2.1; simp [W,D] at g0
  have gr:= (gm (3:Fin 5)).2.1; simp [W,D] at gr
  have mr : w 3 ≤ w 3+w 4+w 6 := by linarith only [wn 3,wn 4,wn 6]
  have charger:=shell_charge (w 0) (w 7) (w 3) (w 3+w 4+w 6) (wn 0) (wn 7) or mr (by linarith only [gr,wn 0,wn 1])
  have gs:= (gm (3:Fin 5)).2.1; simp [W,D] at gs
  have ms : w 4 ≤ w 3+w 4+w 6 := by linarith only [wn 3,wn 4,wn 6]
  have charges:=shell_charge (w 1) (w 8) (w 4) (w 3+w 4+w 6) (wn 1) (wn 8) os ms (by linarith only [gs,wn 0,wn 1])
  have core:=core_charge (w 2) (w 0) (w 1) z q p (wn 0) (wn 1) dz.2 dq.2 (by linarith only [dd]) (by linarith only [g0])
  have hcs32 : coef h 3 2 = coef h 2 3 := coef_symm h _ _
  have hcs40 : coef h 4 0 = coef h 0 4 := coef_symm h _ _
  have hcs42 : coef h 4 2 = coef h 2 4 := coef_symm h _ _
  have hcs43 : coef h 4 3 = coef h 3 4 := coef_symm h _ _
  have idn : softEnergy (edges p q z) w h lab = N-(coef h 2 3)*(w 3*w 7+w 4*w 8)-(coef h 4 3)*(w 0*((w 3+w 4+w 6)-w 3))-(coef h 4 3)*(w 1*((w 3+w 4+w 6)-w 4))-(coef h 0 4)*(w 2*w 0*(1-z))-(coef h 0 4)*(w 2*w 1*(1-q))+(coef h 4 2)*(w 0*w 7)+(coef h 4 2)*(w 1*w 8)+(coef h 4 4)*(w 0*w 1*p) := by
    simp [N,L,W,D,lab,softEnergy,edges,Fin.sum_univ_succ,hcs32,hcs40,hcs42,hcs43]
    ring
  rw [idn]
  apply pay N (w 3*w 7+w 4*w 8) (w 0*((w 3+w 4+w 6)-w 3)) (w 1*((w 3+w 4+w 6)-w 4)) (w 2*w 0*(1-z)) (w 2*w 1*(1-q)) (w 0*w 7) (w 1*w 8) (w 0*w 1*p) (coef h 2 3) (coef h 4 3) (coef h 4 3) (coef h 0 4) (coef h 0 4) (coef h 4 2) (coef h 4 2) (coef h 4 4) hn
  · exact add_nonneg (mul_nonneg (wn 3) (wn 7)) (mul_nonneg (wn 4) (wn 8))
  · exact mul_nonneg (wn 0) (sub_nonneg.mpr mr)
  · exact mul_nonneg (wn 1) (sub_nonneg.mpr ms)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 0)) (sub_nonneg.mpr dz.2)
  · exact mul_nonneg (mul_nonneg (wn 2) (wn 1)) (sub_nonneg.mpr dq.2)
  · exact mul_nonneg (wn 0) (wn 7)
  · exact mul_nonneg (wn 1) (wn 8)
  · exact mul_nonneg (mul_nonneg (wn 0) (wn 1)) dp.1
  · exact good_coef_adj h hf 2 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 4 3 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_adj h hf 0 4 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_wrong h hf 4 2 (by decide)
  · exact good_coef_exc h hf 4 4 (by decide)
  · linarith only [charger,charges]
  · linarith only [core]

private theorem contact :
  ∀ (w : Fin 11 → ℝ) (d01 d12 d20 : ℝ),
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    (w 0+w 1 ≤ 1/52 ∨ w 1+w 2 ≤ 1/52 ∨ w 2+w 0 ≤ 1/52) →
    0 ≤ d01 → d01 ≤ 1 → 0 ≤ d12 → d12 ≤ 1 → 0 ≤ d20 → d20 ≤ 1 →
    d01+d12+d20 ≤ 2 →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * (d01 * s 0 * s 1 + d12 * s 1 * s 2 + d20 * s 2 * s 0 +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1 := by
  intro w p q z wn one _ _ ac bc a0 a1 a2 b0 b1 b2 f01 f02 f10 f12 f20 f21 little dp0 dp1 dq0 dq1 dz0 dz1 tri
  rcases little with e|e|e
  · by_cases er:w 3 ≤ w 7
    · by_cases fr:w 4 ≤ w 8
      · exact L_contact200 w p q z wn one e (by linarith only [b2]) ac.le bc.le (by linarith only [a2]) (by linarith only [f20,wn 0]) er fr ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
      · exact L_contact201 w p q z wn one e (by linarith only [b2]) ac.le bc.le (by linarith only [a2]) (by linarith only [f20,wn 0]) er (le_of_lt (lt_of_not_ge fr)) ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
    · by_cases fr:w 4 ≤ w 8
      · exact L_contact210 w p q z wn one e (by linarith only [b2]) ac.le bc.le (by linarith only [a2]) (by linarith only [f20,wn 0]) (le_of_lt (lt_of_not_ge er)) fr ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
      · exact L_contact211 w p q z wn one e (by linarith only [b2]) ac.le bc.le (by linarith only [a2]) (by linarith only [f20,wn 0]) (le_of_lt (lt_of_not_ge er)) (le_of_lt (lt_of_not_ge fr)) ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
  · by_cases er:w 4 ≤ w 8
    · by_cases fr:w 5 ≤ w 9
      · exact L_contact000 w p q z wn one e (by linarith only [b0]) ac.le bc.le (by linarith only [a0]) (by linarith only [f01,wn 1]) er fr ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
      · exact L_contact001 w p q z wn one e (by linarith only [b0]) ac.le bc.le (by linarith only [a0]) (by linarith only [f01,wn 1]) er (le_of_lt (lt_of_not_ge fr)) ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
    · by_cases fr:w 5 ≤ w 9
      · exact L_contact010 w p q z wn one e (by linarith only [b0]) ac.le bc.le (by linarith only [a0]) (by linarith only [f01,wn 1]) (le_of_lt (lt_of_not_ge er)) fr ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
      · exact L_contact011 w p q z wn one e (by linarith only [b0]) ac.le bc.le (by linarith only [a0]) (by linarith only [f01,wn 1]) (le_of_lt (lt_of_not_ge er)) (le_of_lt (lt_of_not_ge fr)) ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
  · by_cases er:w 5 ≤ w 9
    · by_cases fr:w 3 ≤ w 7
      · exact L_contact100 w p q z wn one e (by linarith only [b1]) ac.le bc.le (by linarith only [a1]) (by linarith only [f12,wn 2]) er fr ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
      · exact L_contact101 w p q z wn one e (by linarith only [b1]) ac.le bc.le (by linarith only [a1]) (by linarith only [f12,wn 2]) er (le_of_lt (lt_of_not_ge fr)) ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
    · by_cases fr:w 3 ≤ w 7
      · exact L_contact110 w p q z wn one e (by linarith only [b1]) ac.le bc.le (by linarith only [a1]) (by linarith only [f12,wn 2]) (le_of_lt (lt_of_not_ge er)) fr ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri
      · exact L_contact111 w p q z wn one e (by linarith only [b1]) ac.le bc.le (by linarith only [a1]) (by linarith only [f12,wn 2]) (le_of_lt (lt_of_not_ge er)) (le_of_lt (lt_of_not_ge fr)) ⟨dp0,dp1⟩ ⟨dq0,dq1⟩ ⟨dz0,dz1⟩ tri

end VegaContactMod


namespace VegaEnvelope

/-- Compared with the coordinatewise upper template (S,1,1), at least S units of density
must be missing. Every unit costs at least the minimum selected pair-product. The bound
also allows a negative algebraic lower approximation `m`. -/
theorem envelope (p q z S a b c m : ℝ)
    (hS : 0 ≤ S) (hp : p ≤ S) (hq : q ≤ 1) (hz : z ≤ 1)
    (hs : p+q+z ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm1 : m ≤ a*b) (hm2 : m ≤ b*c) (hm3 : m ≤ c*a) :
    p*a*b+q*b*c+z*c*a ≤ S*a*b+b*c+c*a-S*m := by
  by_cases hm : 0 ≤ m
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm1),
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hm2),
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hm3),
      mul_nonneg (sub_nonneg.mpr hs) hm]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg ha hb),
      mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg hb hc),
      mul_nonneg (sub_nonneg.mpr hz) (mul_nonneg hc ha),mul_nonpos_of_nonneg_of_nonpos hS (le_of_not_ge hm)]


/-- Ordered Trybula triples lie below one of six rational triangles, or have a very cheap coordinate. -/
theorem ordered (s b a : ℝ) (hs : 0 ≤ s) (h1 : s ≤ b) (h2 : b ≤ a) (ha : a ≤ 1)
    (ht : s+a*b ≤ 1) :
    (s ≤ 619/1000 ∧ b ≤ 625/1000 ∧ a ≤ 1000/1000) ∨
    (s ≤ 610/1000 ∧ b ≤ 750/1000 ∧ a ≤ 750/1000) ∨
    (s ≤ 532/1000 ∧ b ≤ 750/1000 ∧ a ≤ 875/1000) ∨
    (s ≤ 454/1000 ∧ b ≤ 750/1000 ∧ a ≤ 1000/1000) ∨
    (s ≤ 438/1000 ∧ b ≤ 875/1000 ∧ a ≤ 875/1000) ∨
    (s ≤ 344/1000 ∧ b ≤ 875/1000 ∧ a ≤ 1000/1000) ∨ s ≤ 235/1000 := by
  have hb : 0 ≤ b := le_trans hs h1
  have hsa : s ≤ a := h1.trans h2
  have sq : s*s ≤ a*b := mul_le_mul hsa h1 hs (le_trans hs hsa)
  have golden : s ≤ 619/1000 := by
    by_contra! h
    nlinarith only [sq,ht,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h.le),h]
  have sub (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b) : s ≤ 1-x*y := by
    have := mul_le_mul hxa hyb hy (le_trans hx hxa)
    linarith
  by_cases b1 : b ≤ 625/1000
  · exact Or.inl ⟨golden,b1,by linarith⟩
  have bg : 625/1000 ≤ b := le_of_lt (lt_of_not_ge b1)
  by_cases a1 : a ≤ 750/1000
  · have := sub (625/1000) (625/1000) (by norm_num) (by norm_num) (le_trans bg h2) bg
    exact Or.inr (Or.inl ⟨by linarith, h2.trans a1, a1⟩)
  have ag : 750/1000 ≤ a := le_of_lt (lt_of_not_ge a1)
  by_cases b2 : b ≤ 750/1000
  · by_cases a2 : a ≤ 875/1000
    · have := sub (750/1000) (625/1000) (by norm_num) (by norm_num) ag bg
      exact Or.inr (Or.inr (Or.inl ⟨by linarith,b2,a2⟩))
    · have := sub (875/1000) (625/1000) (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge a2)) bg
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,b2,by linarith⟩)))
  have bh : 750/1000 ≤ b := le_of_lt (lt_of_not_ge b2)
  by_cases b3 : b ≤ 875/1000
  · by_cases a3 : a ≤ 875/1000
    · have := sub (750/1000) (750/1000) (by norm_num) (by norm_num) ag bh
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,b3,a3⟩))))
    · have := sub (875/1000) (750/1000) (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge a3)) bh
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,b3,by linarith⟩)))))
  have bh' : 875/1000 ≤ b := le_of_lt (lt_of_not_ge b3)
  have := sub (875/1000) (875/1000) (by norm_num) (by norm_num) (le_trans bh' h2) bh'
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

/-- Restore the labels, including ties, without presupposing which Trybula inequality is cheapest. -/
theorem classify (p q z : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (ht : p+q*z ≤ 1) :
    (∃ (A B C : ℕ), (A,B,C) ∈ ([(344,875,1000), (344,1000,875), (438,875,875), (454,750,1000), (454,1000,750), (532,750,875), (532,875,750), (610,750,750), (619,625,1000), (619,1000,625), (625,619,1000), (625,1000,619), (750,454,1000), (750,532,875), (750,610,750), (750,750,610), (750,875,532), (750,1000,454), (875,344,1000), (875,438,875), (875,532,750), (875,750,532), (875,875,438), (875,1000,344), (1000,344,875), (1000,454,750), (1000,619,625), (1000,625,619), (1000,750,454), (1000,875,344)] : List (ℕ × ℕ × ℕ)) ∧ p ≤ (A:ℝ)/1000 ∧ q ≤ (B:ℝ)/1000 ∧ z ≤ (C:ℝ)/1000) ∨
    (p ≤ 235/1000 ∨ q ≤ 235/1000 ∨ z ≤ 235/1000) := by
  by_cases e0 : p ≤ q <;> by_cases e1 : p ≤ z <;> by_cases e2 : q ≤ z
  · rcases ordered p q z hp (by linarith) (by linarith) hz1 (by simpa [mul_comm] using ht) with h|h|h|h|h|h|h
    · exact Or.inl ⟨619,625,1000,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨610,750,750,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨532,750,875,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨454,750,1000,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨438,875,875,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨344,875,1000,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inr (Or.inl h)
  · rcases ordered p z q hp (by linarith) (by linarith) hq1 (by simpa [mul_comm] using ht) with h|h|h|h|h|h|h
    · exact Or.inl ⟨619,1000,625,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨610,750,750,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨532,875,750,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨454,1000,750,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨438,875,875,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨344,1000,875,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inr (Or.inl h)
  · exfalso; linarith
  · rcases ordered z p q hz (by linarith) (by linarith) hq1 (by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (show z ≤ p by linarith)) (sub_nonneg.mpr hq1)]) with h|h|h|h|h|h|h
    · exact Or.inl ⟨625,1000,619,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨750,750,610,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨750,875,532,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨750,1000,454,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨875,875,438,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨875,1000,344,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases ordered q p z hq (by linarith) (by linarith) hz1 (by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (show q ≤ p by linarith)) (sub_nonneg.mpr hz1)]) with h|h|h|h|h|h|h
    · exact Or.inl ⟨625,619,1000,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨750,610,750,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨750,532,875,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨750,454,1000,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨875,438,875,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨875,344,1000,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inr (Or.inr (Or.inl h))
  · exfalso; linarith
  · rcases ordered q z p hq (by linarith) (by linarith) hp1 (by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (show q ≤ p by linarith)) (sub_nonneg.mpr hz1)]) with h|h|h|h|h|h|h
    · exact Or.inl ⟨1000,619,625,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨750,610,750,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨875,532,750,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨1000,454,750,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨875,438,875,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨1000,344,875,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases ordered z q p hz (by linarith) (by linarith) hp1 (by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (show z ≤ p by linarith)) (sub_nonneg.mpr hq1)]) with h|h|h|h|h|h|h
    · exact Or.inl ⟨1000,625,619,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨750,750,610,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨875,750,532,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨1000,750,454,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨875,875,438,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨1000,875,344,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inr (Or.inr (Or.inr h))

end VegaEnvelope

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
/-- Six fixed rational upper triangles (and their relabelings), independent of any unknown edge density. -/
def H1 : Prop :=
  ∀ (w : Fin 11 → ℝ),
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    (1/52 ≤ w 0+w 1 ∧ 1/52 ≤ w 1+w 2 ∧ 1/52 ≤ w 2+w 0) →
    ∀ (A B C : ℕ), (A,B,C) ∈ ([(344,875,1000), (344,1000,875), (438,875,875), (454,750,1000), (454,1000,750), (532,750,875), (532,875,750), (610,750,750), (619,625,1000), (619,1000,625), (625,619,1000), (625,1000,619), (750,454,1000), (750,532,875), (750,610,750), (750,750,610), (750,875,532), (750,1000,454), (875,344,1000), (875,438,875), (875,532,750), (875,750,532), (875,875,438), (875,1000,344), (1000,344,875), (1000,454,750), (1000,619,625), (1000,625,619), (1000,750,454), (1000,875,344)] : List (ℕ × ℕ × ℕ)) →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * ((A:ℝ)/1000 * s 0 * s 1 + (B:ℝ)/1000 * s 1 * s 2 + (C:ℝ)/1000 * s 2 * s 0 +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

/-- The rank-sensitive, parameter-free upper template for the remaining high-high wedge. -/
def H2 : Prop :=
  ∀ (w : Fin 11 → ℝ),
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    (1/52 ≤ w 0+w 1 ∧ 1/52 ≤ w 1+w 2 ∧ 1/52 ≤ w 2+w 0) →
    ∀ (A B C : ℕ), (A,B,C) ∈ ([(235,1000,1000), (1000,235,1000), (1000,1000,235)] : List (ℕ × ℕ × ℕ)) →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * ((A:ℝ)/1000 * s 0 * s 1 + (B:ℝ)/1000 * s 1 * s 2 + (C:ℝ)/1000 * s 2 * s 0 - (235/1000)*min (s 0*s 1) (min (s 1*s 2) (s 2*s 0)) +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro hf hr w p q z hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hp hp1 hq hq1 hz hz1 ht
  have hsumD : p+q+z ≤ 2 := by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hz1)]
  by_cases hn : (w 0+w 1 ≤ 1/52 ∨ w 1+w 2 ≤ 1/52 ∨ w 2+w 0 ≤ 1/52)
  · exact VegaContactMod.contact w p q z hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hn hp hp1 hq hq1 hz hz1 hsumD
  push Not at hn
  have hb : (1/52 ≤ w 0+w 1 ∧ 1/52 ≤ w 1+w 2 ∧ 1/52 ≤ w 2+w 0) := ⟨hn.1.le,hn.2.1.le,hn.2.2.le⟩
  rcases VegaEnvelope.classify p q z hp hp1 hq hq1 hz hz1 ht with ⟨A,B,C,hin,h0,h1,h2⟩|hl
  · obtain ⟨s,hs,hm,he⟩ := hf w hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hb A B C hin
    refine ⟨s,hs,hm,?_⟩
    nlinarith only [he,mul_le_mul_of_nonneg_right h0 (mul_nonneg (hs 0).1 (hs 1).1),
      mul_le_mul_of_nonneg_right h1 (mul_nonneg (hs 1).1 (hs 2).1),
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (hs 2).1 (hs 0).1)]
  rcases hl with h|h|h
  · obtain ⟨s,hs,hm,he⟩ := hr w hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hb 235 1000 1000 (by decide)
    refine ⟨s,hs,hm,?_⟩
    let m : ℝ := min (s 0*s 1) (min (s 1*s 2) (s 2*s 0))
    have m0 : m ≤ s 0*s 1 := min_le_left ..
    have m1 : m ≤ s 1*s 2 := (min_le_right ..).trans (min_le_left ..)
    have m2 : m ≤ s 2*s 0 := (min_le_right ..).trans (min_le_right ..)
    have key := VegaEnvelope.envelope p q z (235/1000) (s 0) (s 1) (s 2) m (by norm_num) h hq1 hz1 (by linarith : p+q+z ≤ 2) (hs 0).1 (hs 1).1 (hs 2).1 m0 m1 m2
    dsimp [m] at key
    norm_num at he
    nlinarith only [he,key]
  · obtain ⟨s,hs,hm,he⟩ := hr w hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hb 1000 235 1000 (by decide)
    refine ⟨s,hs,hm,?_⟩
    let m : ℝ := min (s 0*s 1) (min (s 1*s 2) (s 2*s 0))
    have m0 : m ≤ s 0*s 1 := min_le_left ..
    have m1 : m ≤ s 1*s 2 := (min_le_right ..).trans (min_le_left ..)
    have m2 : m ≤ s 2*s 0 := (min_le_right ..).trans (min_le_right ..)
    have key := VegaEnvelope.envelope q z p (235/1000) (s 1) (s 2) (s 0) m (by norm_num) h hz1 hp1 (by linarith : q+z+p ≤ 2) (hs 1).1 (hs 2).1 (hs 0).1 m1 m2 m0
    dsimp [m] at key
    norm_num at he
    nlinarith only [he,key]
  · obtain ⟨s,hs,hm,he⟩ := hr w hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hb 1000 1000 235 (by decide)
    refine ⟨s,hs,hm,?_⟩
    let m : ℝ := min (s 0*s 1) (min (s 1*s 2) (s 2*s 0))
    have m0 : m ≤ s 0*s 1 := min_le_left ..
    have m1 : m ≤ s 1*s 2 := (min_le_right ..).trans (min_le_left ..)
    have m2 : m ≤ s 2*s 0 := (min_le_right ..).trans (min_le_right ..)
    have key := VegaEnvelope.envelope z p q (235/1000) (s 2) (s 0) (s 1) m (by norm_num) h hp1 hq1 (by linarith : z+p+q ≤ 2) (hs 2).1 (hs 0).1 (hs 1).1 m2 m0 m1
    dsimp [m] at key
    norm_num at he
    nlinarith only [he,key]

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
