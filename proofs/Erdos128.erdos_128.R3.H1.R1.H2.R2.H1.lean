import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2
import Mathlib

/-! Quantitative edit stability at the pentagon. Independent certificate by damred; the local clique-free incidence and the cyclic exact inequalities hold for every finite weighted graph. The exact rounding is a real specialization of @bigdegenenergy’s merged #260573 R1.H2.R2.H2.R2 proof. Related earlier edit-stability theorems: Norin and Yepremyan, arXiv:1311.5818; Ivan Reznikov, Hexagon 2612.03191v1 §8. The sharp extremal constant is for the sparse half: no claim that the edit radius is optimal or that the unrestricted problem is solved. -/

namespace PentagonRoles
open Finset
noncomputable section
abbrev R:=Fin 5
abbrev P:=Fin 10
abbrev Wt:=R→ℝ
/-- `u i` is the share of the pivot in role i used when the full pair is i+1. -/
def occ (u:Wt) : P→Wt := ![![1,0,1,1 - (u 3),0],![1,0,1,0,(u 4)],![0,1,0,1,1 - (u 4)],![(u 0),1,0,1,0],![1 - (u 0),0,1,0,1],![0,(u 1),1,0,1],![1,1 - (u 1),0,1,0],![1,0,(u 2),1,0],![0,1,1 - (u 2),0,1],![0,1,0,(u 3),1]]
def tenQ (u:Wt) : R→Wt := ![![2*(u 0)^2 - 2*(u 0) + 5,(u 0) - (u 1) + 1,-(u 0) + (u 2) + 3,(u 0) - (u 3) + 3,-(u 0) + (u 4) + 1],![(u 0) - (u 1) + 1,2*(u 1)^2 - 2*(u 1) + 5,(u 1) - (u 2) + 1,-(u 1) + (u 3) + 3,(u 1) - (u 4) + 3],![-(u 0) + (u 2) + 3,(u 1) - (u 2) + 1,2*(u 2)^2 - 2*(u 2) + 5,(u 2) - (u 3) + 1,-(u 2) + (u 4) + 3],![(u 0) - (u 3) + 3,-(u 1) + (u 3) + 3,(u 2) - (u 3) + 1,2*(u 3)^2 - 2*(u 3) + 5,(u 3) - (u 4) + 1],![-(u 0) + (u 4) + 1,(u 1) - (u 4) + 3,-(u 2) + (u 4) + 3,(u 3) - (u 4) + 1,2*(u 4)^2 - 2*(u 4) + 5]]
def full (x:Wt) : Wt := ![((x 1) + (x 2))/2,((x 2) + (x 3))/2,((x 3) + (x 4))/2,((x 0) + (x 4))/2,((x 0) + (x 1))/2]
def fractions (x:Wt) : Wt := ![(x 1)/((x 1) + (x 2)),(x 2)/((x 2) + (x 3)),(x 3)/((x 3) + (x 4)),(x 4)/((x 0) + (x 4)),(x 0)/((x 0) + (x 1))]
def gap (x:Wt) : ℝ := ((∑i,x i^2)-1/5)/10
def model (i j:R) : Bool := decide (i+1=j ∨ j+1=i)
set_option maxHeartbeats 6000000 in
theorem frac_box (x:Wt) (hx:∀i,0< x i) (i:R) : 0≤ fractions x i ∧ fractions x i≤1 := by
 fin_cases i
 · change 0≤ x 1/(x 1+x 2) ∧ x 1/(x 1+x 2)≤1
   have A:=hx 1;have B:=hx 2;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
 · change 0≤ x 2/(x 2+x 3) ∧ x 2/(x 2+x 3)≤1
   have A:=hx 2;have B:=hx 3;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
 · change 0≤ x 3/(x 3+x 4) ∧ x 3/(x 3+x 4)≤1
   have A:=hx 3;have B:=hx 4;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
 · change 0≤ x 4/(x 0+x 4) ∧ x 4/(x 0+x 4)≤1
   have A:=hx 4;have B:=hx 0;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
 · change 0≤ x 0/(x 0+x 1) ∧ x 0/(x 0+x 1)≤1
   have A:=hx 0;have B:=hx 1;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
set_option maxHeartbeats 6000000 in
theorem occ_box (u:Wt) (hu:∀ j,0≤ u j ∧ u j≤1) (k:P) (i:R) : 0≤ occ u k i ∧ occ u k i≤1 := by
 fin_cases k <;> fin_cases i
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 - (u 3) ∧ 1 - (u 3)≤1
   exact ⟨sub_nonneg.mpr (hu 3).2,sub_le_self _ (hu 3).1⟩
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤(u 4) ∧ (u 4)≤1
   exact hu 4
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 - (u 4) ∧ 1 - (u 4)≤1
   exact ⟨sub_nonneg.mpr (hu 4).2,sub_le_self _ (hu 4).1⟩
 · change 0≤(u 0) ∧ (u 0)≤1
   exact hu 0
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 - (u 0) ∧ 1 - (u 0)≤1
   exact ⟨sub_nonneg.mpr (hu 0).2,sub_le_self _ (hu 0).1⟩
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤(u 1) ∧ (u 1)≤1
   exact hu 1
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 - (u 1) ∧ 1 - (u 1)≤1
   exact ⟨sub_nonneg.mpr (hu 1).2,sub_le_self _ (hu 1).1⟩
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤(u 2) ∧ (u 2)≤1
   exact hu 2
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤1 - (u 2) ∧ 1 - (u 2)≤1
   exact ⟨sub_nonneg.mpr (hu 2).2,sub_le_self _ (hu 2).1⟩
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤1 ∧ 1≤1
   norm_num
 · change 0≤0 ∧ 0≤1
   norm_num
 · change 0≤(u 3) ∧ (u 3)≤1
   exact hu 3
 · change 0≤1 ∧ 1≤1
   norm_num
set_option maxHeartbeats 6000000 in
theorem moment (u:Wt) (i j:R) : (∑k:P,occ u k i*occ u k j)=tenQ u i j := by
 fin_cases i <;> fin_cases j
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1)+((1)*(1)+((0)*(0)+(((u 0))*((u 0))+((1 - (u 0))*(1 - (u 0))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*(0)+0))))))))))=2*(u 0)^2 - 2*(u 0) + 5
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(0)+((1)*(0)+((0)*(1)+(((u 0))*(1)+((1 - (u 0))*(0)+((0)*((u 1))+((1)*(1 - (u 1))+((1)*(0)+((0)*(1)+((0)*(1)+0))))))))))=(u 0) - (u 1) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1)+((1)*(1)+((0)*(0)+(((u 0))*(0)+((1 - (u 0))*(1)+((0)*(1)+((1)*(0)+((1)*((u 2))+((0)*(1 - (u 2))+((0)*(0)+0))))))))))=-(u 0) + (u 2) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1 - (u 3))+((1)*(0)+((0)*(1)+(((u 0))*(1)+((1 - (u 0))*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*((u 3))+0))))))))))=(u 0) - (u 3) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(0)+((1)*((u 4))+((0)*(1 - (u 4))+(((u 0))*(0)+((1 - (u 0))*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+((0)*(1)+0))))))))))=-(u 0) + (u 4) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1)+((0)*(1)+((1)*(0)+((1)*((u 0))+((0)*(1 - (u 0))+(((u 1))*(0)+((1 - (u 1))*(1)+((0)*(1)+((1)*(0)+((1)*(0)+0))))))))))=(u 0) - (u 1) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 1))*((u 1))+((1 - (u 1))*(1 - (u 1))+((0)*(0)+((1)*(1)+((1)*(1)+0))))))))))=2*(u 1)^2 - 2*(u 1) + 5
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+(((u 1))*(1)+((1 - (u 1))*(0)+((0)*((u 2))+((1)*(1 - (u 2))+((1)*(0)+0))))))))))=(u 1) - (u 2) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1 - (u 3))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 1))*(0)+((1 - (u 1))*(1)+((0)*(1)+((1)*(0)+((1)*((u 3))+0))))))))))=-(u 1) + (u 3) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(0)+((0)*((u 4))+((1)*(1 - (u 4))+((1)*(0)+((0)*(1)+(((u 1))*(1)+((1 - (u 1))*(0)+((0)*(0)+((1)*(1)+((1)*(1)+0))))))))))=(u 1) - (u 4) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1)+((1)*(1)+((0)*(0)+((0)*((u 0))+((1)*(1 - (u 0))+((1)*(0)+((0)*(1)+(((u 2))*(1)+((1 - (u 2))*(0)+((0)*(0)+0))))))))))=-(u 0) + (u 2) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(0)+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*((u 1))+((0)*(1 - (u 1))+(((u 2))*(0)+((1 - (u 2))*(1)+((0)*(1)+0))))))))))=(u 1) - (u 2) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1)+((1)*(1)+((0)*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 2))*((u 2))+((1 - (u 2))*(1 - (u 2))+((0)*(0)+0))))))))))=2*(u 2)^2 - 2*(u 2) + 5
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(1 - (u 3))+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+(((u 2))*(1)+((1 - (u 2))*(0)+((0)*((u 3))+0))))))))))=(u 2) - (u 3) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1)*(0)+((1)*((u 4))+((0)*(1 - (u 4))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 2))*(0)+((1 - (u 2))*(1)+((0)*(1)+0))))))))))=-(u 2) + (u 4) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(1)+((0)*(1)+((1)*(0)+((1)*((u 0))+((0)*(1 - (u 0))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 3))*(0)+0))))))))))=(u 0) - (u 3) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*((u 1))+((1)*(1 - (u 1))+((1)*(0)+((0)*(1)+(((u 3))*(1)+0))))))))))=-(u 1) + (u 3) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*((u 2))+((0)*(1 - (u 2))+(((u 3))*(0)+0))))))))))=(u 2) - (u 3) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(1 - (u 3))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+(((u 3))*((u 3))+0))))))))))=2*(u 3)^2 - 2*(u 3) + 5
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((1 - (u 3))*(0)+((0)*((u 4))+((1)*(1 - (u 4))+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+(((u 3))*(1)+0))))))))))=(u 3) - (u 4) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1)+(((u 4))*(1)+((1 - (u 4))*(0)+((0)*((u 0))+((1)*(1 - (u 0))+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*(0)+0))))))))))=-(u 0) + (u 4) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(0)+(((u 4))*(0)+((1 - (u 4))*(1)+((0)*(1)+((1)*(0)+((1)*((u 1))+((0)*(1 - (u 1))+((0)*(0)+((1)*(1)+((1)*(1)+0))))))))))=(u 1) - (u 4) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1)+(((u 4))*(1)+((1 - (u 4))*(0)+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*((u 2))+((1)*(1 - (u 2))+((1)*(0)+0))))))))))=-(u 2) + (u 4) + 3
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(1 - (u 3))+(((u 4))*(0)+((1 - (u 4))*(1)+((0)*(1)+((1)*(0)+((1)*(0)+((0)*(1)+((0)*(1)+((1)*(0)+((1)*((u 3))+0))))))))))=(u 3) - (u 4) + 1
   ring
 · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change ((0)*(0)+(((u 4))*((u 4))+((1 - (u 4))*(1 - (u 4))+((0)*(0)+((1)*(1)+((1)*(1)+((0)*(0)+((0)*(0)+((1)*(1)+((1)*(1)+0))))))))))=2*(u 4)^2 - 2*(u 4) + 5
   ring
set_option maxHeartbeats 6000000 in
theorem mass (x:Wt) (hx:∀i,0< x i) (hT:∑i,x i=1) (k:P) : ∑i,full x i*occ (fractions x) k i=1/2 := by
 have T : x 0+(x 1+(x 2+(x 3+(x 4+0))))=1 := by rw[Fin.sum_univ_five] at hT;linarith only[hT]
 fin_cases k
 · have e:0< (x 0) + (x 4) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1)+((((x 2) + (x 3))/2)*(0)+((((x 3) + (x 4))/2)*(1)+((((x 0) + (x 4))/2)*(1 - ((x 4)/((x 0) + (x 4))))+((((x 0) + (x 1))/2)*(0)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 0) + (x 4))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 0) + (x 1) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1)+((((x 2) + (x 3))/2)*(0)+((((x 3) + (x 4))/2)*(1)+((((x 0) + (x 4))/2)*(0)+((((x 0) + (x 1))/2)*(((x 0)/((x 0) + (x 1))))+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 0) + (x 1))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 0) + (x 1) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(0)+((((x 2) + (x 3))/2)*(1)+((((x 3) + (x 4))/2)*(0)+((((x 0) + (x 4))/2)*(1)+((((x 0) + (x 1))/2)*(1 - ((x 0)/((x 0) + (x 1))))+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 0) + (x 1))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 1) + (x 2) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(((x 1)/((x 1) + (x 2))))+((((x 2) + (x 3))/2)*(1)+((((x 3) + (x 4))/2)*(0)+((((x 0) + (x 4))/2)*(1)+((((x 0) + (x 1))/2)*(0)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 1) + (x 2))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 1) + (x 2) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1 - ((x 1)/((x 1) + (x 2))))+((((x 2) + (x 3))/2)*(0)+((((x 3) + (x 4))/2)*(1)+((((x 0) + (x 4))/2)*(0)+((((x 0) + (x 1))/2)*(1)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 1) + (x 2))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 2) + (x 3) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(0)+((((x 2) + (x 3))/2)*(((x 2)/((x 2) + (x 3))))+((((x 3) + (x 4))/2)*(1)+((((x 0) + (x 4))/2)*(0)+((((x 0) + (x 1))/2)*(1)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 2) + (x 3))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 2) + (x 3) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1)+((((x 2) + (x 3))/2)*(1 - ((x 2)/((x 2) + (x 3))))+((((x 3) + (x 4))/2)*(0)+((((x 0) + (x 4))/2)*(1)+((((x 0) + (x 1))/2)*(0)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 2) + (x 3))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 3) + (x 4) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(1)+((((x 2) + (x 3))/2)*(0)+((((x 3) + (x 4))/2)*(((x 3)/((x 3) + (x 4))))+((((x 0) + (x 4))/2)*(1)+((((x 0) + (x 1))/2)*(0)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 3) + (x 4))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 3) + (x 4) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(0)+((((x 2) + (x 3))/2)*(1)+((((x 3) + (x 4))/2)*(1 - ((x 3)/((x 3) + (x 4))))+((((x 0) + (x 4))/2)*(0)+((((x 0) + (x 1))/2)*(1)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 3) + (x 4))) T
   field_simp [e.ne']; nlinarith only[T,ee]
 · have e:0< (x 0) + (x 4) := by exact add_pos (hx _) (hx _)
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
   change (((x 1) + (x 2))/2)*(0)+((((x 2) + (x 3))/2)*(1)+((((x 3) + (x 4))/2)*(0)+((((x 0) + (x 4))/2)*(((x 4)/((x 0) + (x 4))))+((((x 0) + (x 1))/2)*(1)+(0)))))=1/2
   have ee:=congrArg (fun q:ℝ=>q*((x 0) + (x 4))) T
   field_simp [e.ne']; nlinarith only[T,ee]
end
end PentagonRoles

/- Exact quartic minima underlying the maximum discordant-degree stability
set_option maxHeartbeats 6000000 in
lemma for arbitrary five-role triangle-free graphs. All coefficients are rational;
`ring` verifies each identity and every term on its right is nonnegative. -/
namespace PentagonQuartic
set_option maxHeartbeats 6000000 in
theorem equal_role (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) : 0≤(510*(a^2+b^2+c^2+d^2+e^2)-102*(a+b+c+d+e)^2)*(b+c)^2+255*(d+a)*(a+b+c+d+e)*(b+c)^2+255*((c+d)*b+(a+b)*c)*(a+b+c+d+e)*(b+c)-20*(a+b+c+d+e)^2*(4*(b+c)^2+b^2+c^2) := by
 let S : ℝ := 765*(a*a*b*b) +
  2805*(a*a*b*c) +
  1550*(a*a*c*c) +
  1042*(a*b*b*c) +
  298*(a*b*b*d) +
  1306*(a*b*c*c) +
  1604*(a*b*c*d) +
  40*(a*c*c*c) +
  894*(a*c*c*d) +
  212*(a*c*c*e) +
  126*(b*b*b*b) +
  389*(b*b*b*c) +
  212*(b*b*b*d) +
  348*(b*b*c*c) +
  1306*(b*b*c*d) +
  1424*(b*b*d*d) +
  636*(b*b*d*e) +
  346*(b*c*c*c) +
  624*(b*c*c*d) +
  350*(b*c*c*e) +
  2842*(b*c*d*d) +
  74*(b*c*d*e) +
  1031*(b*c*e*e) +
  891*(c*c*d*d) +
  212*(b*b*((1)*a+(1)*d+(-1)*e)^2) +
  63*(b*b*((1)*a+(-1)*b+(1)*e)^2) +
  86*(b*b*((1)*a+(-1)*b+(-1)*c)^2) +
  341*(b*b*((1)*b+(1)*c+(-1)*e)^2) +
  37*(b*c*((1)*a+(-1)*b+(1)*e)^2) +
  244*(b*c*((1)*b+(1)*c+(-1)*e)^2) +
  86*(c*c*((1)*a+(1)*c+(-1)*d)^2) +
  467*(c*c*((1)*b+(1)*c+(-1)*e)^2) +
  86*(c*c*((1)*b+(1)*d+(-1)*e)^2) +
  63*(c*c*((1)*c+(-1)*d+(1)*e)^2)
 have pos : 0≤ S := by dsimp[S];positivity
 have eq : 2*((510*(a^2+b^2+c^2+d^2+e^2)-102*(a+b+c+d+e)^2)*(b+c)^2+255*(d+a)*(a+b+c+d+e)*(b+c)^2+255*((c+d)*b+(a+b)*c)*(a+b+c+d+e)*(b+c)-20*(a+b+c+d+e)^2*(4*(b+c)^2+b^2+c^2))=S := by dsimp[S];ring
 linarith only [pos,eq]
set_option maxHeartbeats 6000000 in
theorem equal_role_rate (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) (tot:(a+b+c+d+e)=1) (hA:0<(b+c)) : 2/51*((4+(b/(b+c))^2+(c/(b+c))^2)/10)≤((a^2+b^2+c^2+d^2+e^2)-1/5)/10+(d+a+((c+d)*b+(a+b)*c)/(b+c))/20 := by
 have raw:=equal_role a b c d e ha hb hc hd he
 rw [tot] at raw
 have iden : 5100*(b+c)^2*((((a^2+b^2+c^2+d^2+e^2)-1/5)/10+(d+a+((c+d)*b+(a+b)*c)/(b+c))/20)-2/51*((4+(b/(b+c))^2+(c/(b+c))^2)/10))=(510*(a^2+b^2+c^2+d^2+e^2)-102*1^2)*(b+c)^2+255*(d+a)*1*(b+c)^2+255*((c+d)*b+(a+b)*c)*1*(b+c)-20*1^2*(4*(b+c)^2+b^2+c^2) := by
  field_simp [ne_of_gt hA];ring
 by_contra! h
 have hneg:=mul_neg_of_pos_of_neg (show 0<5100*(b+c)^2 by positivity) (sub_neg.mpr h)
 linarith only [raw,iden,hneg]
set_option maxHeartbeats 6000000 in
theorem nonadjacent (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) : 0≤(510*(a^2+b^2+c^2+d^2+e^2)-102*(a+b+c+d+e)^2)*(b+c)*(d+e)+255*d*(a+b+c+d+e)*(b+c)*(d+e)+255*(c+d)*b*(a+b+c+d+e)*(d+e)-20*(a+b+c+d+e)^2*(2*(b+c)*(d+e)+d*(b+c)+c*(d+e)) := by
 let S : ℝ := 8540014138488*(a*b*d*d) +
  1637774162292*(b*b*b*d) +
  8540014138488*(b*b*d*d) +
  15243466096656*(b*c*d*d) +
  39394258767864*(b*d*d*d) +
  44131224733620*(b*d*d*e) +
  1342008800430*(b*d*((1)*a+(1)*b+(-1)*e)^2) +
  5855996537628*(b*d*((1)*a+(-1)*c+(1)*e)^2) +
  8031771767766*(b*d*((1)*a+(-1)*b+(-1)*e)^2) +
  748313862960*(b*d*((1)*a+(-1)*b+(-1)*c)^2) +
  1285473591672*(b*d*((1)*b+(1)*c+(-1)*e)^2) +
  2932748783664*(b*d*((1)*b+(-1)*e)^2) +
  7927997856867*(b*e*((1)*a+(-1)*e)^2) +
  4106838182130*(b*e*((1)*a+(-1)*c)^2) +
  1267995359676*(b*e*((1)*a+(-1)*b+(1)*d)^2) +
  2185338543540*(b*e*((1)*a+(-1)*b+(-1)*c)^2) +
  3453333903216*(b*e*((1)*b+(-1)*d+(-1)*e)^2) +
  4106838182130*(b*e*((1)*c+(-1)*e)^2) +
  990800227102*(c*d*((1)*a+(-1)*e)^2) +
  5448617801144*(c*d*((1)*a+(-1)*d+(-1)*e)^2) +
  4135941283376*(c*d*((1)*a+(-1)*c+(1)*d)^2) +
  919820082319*(c*d*((1)*a+(-1)*c)^2) +
  3336082400394*(c*d*((1)*a+(-1)*b+(-1)*c)^2) +
  1346918962548*(c*d*((1)*b+(1)*c+(-1)*e)^2) +
  3141163845366*(c*d*((1)*b+(-1)*c+(1)*e)^2) +
  1278766856360*(c*d*((1)*c+(1)*d+(-1)*e)^2) +
  865630602628*(c*d*((1)*c+(-1)*e)^2) +
  8746673232606*(c*e*((1)*a+(-1)*e)^2) +
  4687631326572*(c*e*((1)*a+(-1)*c)^2) +
  2191269235020*(c*e*((1)*b+(1)*c+(-1)*e)^2) +
  1404866184372*(c*e*((1)*b+(-1)*d)^2) +
  156646398888*(c*e*((1)*a+(1)*c+(-8)*d+(1)*e)^2) +
  10931968416*(b*e*((4)*a+(-25)*b+(4)*c+(4)*e)^2) +
  193062238656*(c*d*((1)*a+(-8)*d+(2)*e)^2) +
  1273739501916*(c*e*((1)*b+(-1)*c+(2)*d)^2) +
  206853449796*(c*e*((2)*b+(3)*c+(1)*d+(-4)*e)^2) +
  49331624883*(b*e*((5)*a+(-8)*b+(-6)*c+(5)*e)^2) +
  35485845633*(c*d*((1)*a+(1)*c+(10)*d+(-4)*e)^2) +
  103532630103*(c*e*((3)*a+(-4)*b+(-8)*d+(-1)*e)^2) +
  340881631764*(c*e*((2)*a+(1)*b+(-4)*c+(2)*e)^2) +
  35301735*(c*e*((51)*a+(30)*b+(-100)*c+(-4)*d+(55)*e)^2)
 have pos : 0≤ S := by dsimp[S];positivity
 have eq : 45914054508*((510*(a^2+b^2+c^2+d^2+e^2)-102*(a+b+c+d+e)^2)*(b+c)*(d+e)+255*d*(a+b+c+d+e)*(b+c)*(d+e)+255*(c+d)*b*(a+b+c+d+e)*(d+e)-20*(a+b+c+d+e)^2*(2*(b+c)*(d+e)+d*(b+c)+c*(d+e)))=S := by dsimp[S];ring
 linarith only [pos,eq]
set_option maxHeartbeats 6000000 in
theorem nonadjacent_rate (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) (tot:(a+b+c+d+e)=1) (hA:0<(b+c)) (hB:0<(d+e)) : 2/51*((2+d/(d+e)+c/(b+c))/10)≤((a^2+b^2+c^2+d^2+e^2)-1/5)/10+(d+(c+d)*b/(b+c))/20 := by
 have raw:=nonadjacent a b c d e ha hb hc hd he
 rw [tot] at raw
 have iden : 5100*(b+c)*(d+e)*((((a^2+b^2+c^2+d^2+e^2)-1/5)/10+(d+(c+d)*b/(b+c))/20)-2/51*((2+d/(d+e)+c/(b+c))/10))=(510*(a^2+b^2+c^2+d^2+e^2)-102*1^2)*(b+c)*(d+e)+255*d*1*(b+c)*(d+e)+255*(c+d)*b*1*(d+e)-20*1^2*(2*(b+c)*(d+e)+d*(b+c)+c*(d+e)) := by
  field_simp [ne_of_gt hA,ne_of_gt hB];ring
 by_contra! h
 have hneg:=mul_neg_of_pos_of_neg (show 0<5100*(b+c)*(d+e) by positivity) (sub_neg.mpr h)
 linarith only [raw,iden,hneg]
end PentagonQuartic

namespace PentagonCoordinate
open Finset PentagonRoles
noncomputable section
def margin (v:Wt) (i:R) := 1-2*(v i+v (i+2))
set_option maxHeartbeats 6000000 in
theorem normalize (v:Wt) (hv:∑i,v i=1) : ∑i,margin v i=1 ∧ full (margin v)=v := by
 have h : ((v 0)+(((v 1)+(((v 2)+(((v 3)+(((v 4)+(0))))))))))=1 := by rw[Fin.sum_univ_five] at hv;linarith only[hv]
 constructor
 · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((1-2*((v 0)+(v 2)))+(((1-2*((v 1)+(v 3)))+(((1-2*((v 2)+(v 4)))+(((1-2*((v 3)+(v 0)))+(((1-2*((v 4)+(v 1)))+(0))))))))))=1;linarith only[h]
 · funext i;fin_cases i
   · change ((1-2*((v 1)+(v 3)))+(1-2*((v 2)+(v 4))))/2=(v 0);linarith only[h]
   · change ((1-2*((v 2)+(v 4)))+(1-2*((v 3)+(v 0))))/2=(v 1);linarith only[h]
   · change ((1-2*((v 3)+(v 0)))+(1-2*((v 4)+(v 1))))/2=(v 2);linarith only[h]
   · change ((1-2*((v 0)+(v 2)))+(1-2*((v 4)+(v 1))))/2=(v 3);linarith only[h]
   · change ((1-2*((v 0)+(v 2)))+(1-2*((v 1)+(v 3))))/2=(v 4);linarith only[h]
set_option maxHeartbeats 6000000 in
theorem gap_nonneg (x:Wt) (h:∑i,x i=1) : 0≤ gap x := by
 have T : ((x 0)+(((x 1)+(((x 2)+(((x 3)+(((x 4)+(0))))))))))=1 := by rw[Fin.sum_univ_five] at h;linarith only[h]
 unfold gap;rw [Fin.sum_univ_five];have sq:=congrArg (fun z:ℝ=>z^2) T
 nlinarith only[sq,sq_nonneg ((x 0)-(x 1)),sq_nonneg ((x 0)-(x 2)),sq_nonneg ((x 0)-(x 3)),sq_nonneg ((x 0)-(x 4)),sq_nonneg ((x 1)-(x 2)),sq_nonneg ((x 1)-(x 3)),sq_nonneg ((x 1)-(x 4)),sq_nonneg ((x 2)-(x 3)),sq_nonneg ((x 2)-(x 4)),sq_nonneg ((x 3)-(x 4))]
set_option maxHeartbeats 6000000 in
theorem wu (x:Wt) (hx:∀i,0< x i) (i:R) : full x i*fractions x i=x (i+1)/2 := by
 fin_cases i
 · change (((x 1)+(x 2))/2)*((x 1)/((x 1)+(x 2)))=(x 1)/2
   have t:0<((x 1)+(x 2)):=add_pos (hx _) (hx _);field_simp [t.ne']
 · change (((x 2)+(x 3))/2)*((x 2)/((x 2)+(x 3)))=(x 2)/2
   have t:0<((x 2)+(x 3)):=add_pos (hx _) (hx _);field_simp [t.ne']
 · change (((x 3)+(x 4))/2)*((x 3)/((x 3)+(x 4)))=(x 3)/2
   have t:0<((x 3)+(x 4)):=add_pos (hx _) (hx _);field_simp [t.ne']
 · change (((x 0)+(x 4))/2)*((x 4)/((x 0)+(x 4)))=(x 4)/2
   have t:0<((x 0)+(x 4)):=add_pos (hx _) (hx _);field_simp [t.ne']
 · change (((x 0)+(x 1))/2)*((x 0)/((x 0)+(x 1)))=(x 0)/2
   have t:0<((x 0)+(x 1)):=add_pos (hx _) (hx _);field_simp [t.ne']
def ideal (x:Wt):ℝ:=∑i,full x i*(∑j,full x j*(if model i j then tenQ (fractions x) i j/10 else 0))
set_option maxHeartbeats 6000000 in
theorem expected (x:Wt) (hx:∀i,0< x i) (h:∑i,x i=1) : ideal x+gap x/2=1/25 := by
 have eq:ideal x=((full x 0)*(full x 1)+(full x 1)*(full x 2)+(full x 2)*(full x 3)+(full x 3)*(full x 4)+(full x 4)*(full x 0)+(full x 0)*(fractions x 0)*((full x 1)-(full x 4))+(full x 1)*(fractions x 1)*((full x 2)-(full x 0))+(full x 2)*(fractions x 2)*((full x 3)-(full x 1))+(full x 3)*(fractions x 3)*((full x 4)-(full x 2))+(full x 4)*(fractions x 4)*((full x 0)-(full x 3)))/5 := by
  unfold ideal;simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change ((full x 0)*((full x 0)*0+(((full x 1)*(((fractions x 0) - (fractions x 1) + 1)/10)+(((full x 2)*0+(((full x 3)*0+(((full x 4)*((-(fractions x 0) + (fractions x 4) + 1)/10)+(0))))))))))+(((full x 1)*((full x 0)*(((fractions x 0) - (fractions x 1) + 1)/10)+(((full x 1)*0+(((full x 2)*(((fractions x 1) - (fractions x 2) + 1)/10)+(((full x 3)*0+(((full x 4)*0+(0))))))))))+(((full x 2)*((full x 0)*0+(((full x 1)*(((fractions x 1) - (fractions x 2) + 1)/10)+(((full x 2)*0+(((full x 3)*(((fractions x 2) - (fractions x 3) + 1)/10)+(((full x 4)*0+(0))))))))))+(((full x 3)*((full x 0)*0+(((full x 1)*0+(((full x 2)*(((fractions x 2) - (fractions x 3) + 1)/10)+(((full x 3)*0+(((full x 4)*(((fractions x 3) - (fractions x 4) + 1)/10)+(0))))))))))+(((full x 4)*((full x 0)*((-(fractions x 0) + (fractions x 4) + 1)/10)+(((full x 1)*0+(((full x 2)*0+(((full x 3)*(((fractions x 3) - (fractions x 4) + 1)/10)+(((full x 4)*0+(0))))))))))+(0))))))))))=_
  ring
 rw [eq,wu x hx 0,wu x hx 1,wu x hx 2,wu x hx 3,wu x hx 4]
 unfold gap;simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
 have TT : ((x 0)+(((x 1)+(((x 2)+(((x 3)+(((x 4)+(0))))))))))=1 := by rw[Fin.sum_univ_five] at h;linarith only[h]
 have sq:=congrArg (fun z:ℝ=>z^2) TT
 change ((((x 1)+(x 2))/2)*(((x 2)+(x 3))/2)+(((x 2)+(x 3))/2)*(((x 3)+(x 4))/2)+(((x 3)+(x 4))/2)*(((x 0)+(x 4))/2)+(((x 0)+(x 4))/2)*(((x 0)+(x 1))/2)+(((x 0)+(x 1))/2)*(((x 1)+(x 2))/2)+(x 1)/2*((((x 2)+(x 3))/2)-(((x 0)+(x 1))/2))+(x 2)/2*((((x 3)+(x 4))/2)-(((x 1)+(x 2))/2))+(x 3)/2*((((x 0)+(x 4))/2)-(((x 2)+(x 3))/2))+(x 4)/2*((((x 0)+(x 1))/2)-(((x 3)+(x 4))/2))+(x 0)/2*((((x 1)+(x 2))/2)-(((x 0)+(x 4))/2)))/5+((((x 0)^2+(((x 1)^2+(((x 2)^2+(((x 3)^2+(((x 4)^2+(0))))))))))-1/5)/10)/2=1/25
 nlinarith only[sq]
end
end PentagonCoordinate

namespace PentagonRoleRate
open Finset PentagonRoles
noncomputable section
def score (x:Wt) (i j:R):ℝ:=tenQ (fractions x) i j/10
def common (x:Wt) (t s j:R):ℝ:=if model t j && model s j then min (score x t j) (score x s j) else 0
set_option maxHeartbeats 6000000 in
theorem threshold (x:Wt) (hx:∀i,0< x i) (hs:∑i,x i=1) (t s:R) (hn:model t s=false) :
 2/51*score x t s≤ gap x+(∑j,full x j*common x t s j) := by
 have tm:((x 0)+((x 1)+((x 2)+((x 3)+((x 4)+0)))))=1:=by rw[Fin.sum_univ_five] at hs;linarith only[hs]
 have addpos (i j:R):0< x i+x j:=add_pos (hx i) (hx j)
 fin_cases t <;> fin_cases s
 · change (2/51:ℝ)*score x 0 0 ≤ gap x + (∑j,full x j*common x 0 0 j)
   have eg: (∑j,full x j*common x 0 0 j)=((full x 1)*(score x 0 1)+(full x 4)*(score x 0 4)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*(min (score x 0 1) (score x 0 1))+((full x 2)*0+((full x 3)*0+((full x 4)*(min (score x 0 4) (score x 0 4))+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 0) (x 1) (x 2) (x 3) (x 4) (hx 0).le (hx 1).le (hx 2).le (hx 3).le (hx 4).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 0 0)=((4+((x 1)/((x 1)+(x 2)))^2+((x 2)/((x 1)+(x 2)))^2)/10) := by
    change ((2*((x 1)/((x 1)+(x 2)))^2-2*((x 1)/((x 1)+(x 2)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 1)*(score x 0 1)+(full x 4)*(score x 0 4))=((x 3)+(x 0)+(((x 2)+(x 3))*(x 1)+((x 0)+(x 1))*(x 2))/((x 1)+(x 2)))/20 := by
    change ((((x 2)+(x 3))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)+(((x 0)+(x 1))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 0 2 ≤ gap x + (∑j,full x j*common x 0 2 j)
   have eg: (∑j,full x j*common x 0 2 j)=(full x 1)*min (score x 0 1) (score x 2 1) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*(min (score x 0 1) (score x 2 1))+((full x 2)*0+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 0 1)≤(score x 2 1)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 0) (x 1) (x 2) (x 3) (x 4) (hx 0).le (hx 1).le (hx 2).le (hx 3).le (hx 4).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 0 2)=((2+(x 3)/((x 3)+(x 4))+(x 2)/((x 1)+(x 2)))/10) := by
      change ((-((x 1)/((x 1)+(x 2)))+((x 3)/((x 3)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 1)*(score x 0 1)=((x 3)+((x 2)+(x 3))*(x 1)/((x 1)+(x 2)))/20 := by
      change (((x 2)+(x 3))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 0) (x 4) (x 3) (x 2) (x 1) (hx 0).le (hx 4).le (hx 3).le (hx 2).le (hx 1).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 0 2)=((2+(x 2)/((x 2)+(x 1))+(x 3)/((x 4)+(x 3)))/10) := by
      change ((-((x 1)/((x 1)+(x 2)))+((x 3)/((x 3)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 1)*(score x 2 1)=((x 2)+((x 3)+(x 2))*(x 4)/((x 4)+(x 3)))/20 := by
      change (((x 2)+(x 3))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 4)^2+(x 3)^2+(x 2)^2+(x 1)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 0 3 ≤ gap x + (∑j,full x j*common x 0 3 j)
   have eg: (∑j,full x j*common x 0 3 j)=(full x 4)*min (score x 0 4) (score x 3 4) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*0+((full x 3)*0+((full x 4)*(min (score x 0 4) (score x 3 4))+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 0 4)≤(score x 3 4)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 3) (x 2) (x 1) (x 0) (x 4) (hx 3).le (hx 2).le (hx 1).le (hx 0).le (hx 4).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 0 3)=((2+(x 0)/((x 0)+(x 4))+(x 1)/((x 2)+(x 1)))/10) := by
      change ((((x 1)/((x 1)+(x 2)))-((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 4)*(score x 0 4)=((x 0)+((x 1)+(x 0))*(x 2)/((x 2)+(x 1)))/20 := by
      change (((x 0)+(x 1))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 2)^2+(x 1)^2+(x 0)^2+(x 4)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 3) (x 4) (x 0) (x 1) (x 2) (hx 3).le (hx 4).le (hx 0).le (hx 1).le (hx 2).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 0 3)=((2+(x 1)/((x 1)+(x 2))+(x 0)/((x 4)+(x 0)))/10) := by
      change ((((x 1)/((x 1)+(x 2)))-((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 4)*(score x 3 4)=((x 1)+((x 0)+(x 1))*(x 4)/((x 4)+(x 0)))/20 := by
      change (((x 0)+(x 1))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 1 1 ≤ gap x + (∑j,full x j*common x 1 1 j)
   have eg: (∑j,full x j*common x 1 1 j)=((full x 0)*(score x 1 0)+(full x 2)*(score x 1 2)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*(min (score x 1 0) (score x 1 0))+((full x 1)*0+((full x 2)*(min (score x 1 2) (score x 1 2))+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 1) (x 2) (x 3) (x 4) (x 0) (hx 1).le (hx 2).le (hx 3).le (hx 4).le (hx 0).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 1 1)=((4+((x 2)/((x 2)+(x 3)))^2+((x 3)/((x 2)+(x 3)))^2)/10) := by
    change ((2*((x 2)/((x 2)+(x 3)))^2-2*((x 2)/((x 2)+(x 3)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 0)*(score x 1 0)+(full x 2)*(score x 1 2))=((x 4)+(x 1)+(((x 3)+(x 4))*(x 2)+((x 1)+(x 2))*(x 3))/((x 2)+(x 3)))/20 := by
    change ((((x 1)+(x 2))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)+(((x 3)+(x 4))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 1 3 ≤ gap x + (∑j,full x j*common x 1 3 j)
   have eg: (∑j,full x j*common x 1 3 j)=(full x 2)*min (score x 1 2) (score x 3 2) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*(min (score x 1 2) (score x 3 2))+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 1 2)≤(score x 3 2)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 1) (x 2) (x 3) (x 4) (x 0) (hx 1).le (hx 2).le (hx 3).le (hx 4).le (hx 0).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 1 3)=((2+(x 4)/((x 4)+(x 0))+(x 3)/((x 2)+(x 3)))/10) := by
      change ((-((x 2)/((x 2)+(x 3)))+((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 2)*(score x 1 2)=((x 4)+((x 3)+(x 4))*(x 2)/((x 2)+(x 3)))/20 := by
      change (((x 3)+(x 4))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 1) (x 0) (x 4) (x 3) (x 2) (hx 1).le (hx 0).le (hx 4).le (hx 3).le (hx 2).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 1 3)=((2+(x 3)/((x 3)+(x 2))+(x 4)/((x 0)+(x 4)))/10) := by
      change ((-((x 2)/((x 2)+(x 3)))+((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 2)*(score x 3 2)=((x 3)+((x 4)+(x 3))*(x 0)/((x 0)+(x 4)))/20 := by
      change (((x 3)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 0)^2+(x 4)^2+(x 3)^2+(x 2)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 1 4 ≤ gap x + (∑j,full x j*common x 1 4 j)
   have eg: (∑j,full x j*common x 1 4 j)=(full x 0)*min (score x 1 0) (score x 4 0) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*(min (score x 1 0) (score x 4 0))+((full x 1)*0+((full x 2)*0+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 1 0)≤(score x 4 0)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 4) (x 3) (x 2) (x 1) (x 0) (hx 4).le (hx 3).le (hx 2).le (hx 1).le (hx 0).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 1 4)=((2+(x 1)/((x 1)+(x 0))+(x 2)/((x 3)+(x 2)))/10) := by
      change ((((x 2)/((x 2)+(x 3)))-((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 0)*(score x 1 0)=((x 1)+((x 2)+(x 1))*(x 3)/((x 3)+(x 2)))/20 := by
      change (((x 1)+(x 2))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 3)^2+(x 2)^2+(x 1)^2+(x 0)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 4) (x 0) (x 1) (x 2) (x 3) (hx 4).le (hx 0).le (hx 1).le (hx 2).le (hx 3).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 1 4)=((2+(x 2)/((x 2)+(x 3))+(x 1)/((x 0)+(x 1)))/10) := by
      change ((((x 2)/((x 2)+(x 3)))-((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 0)*(score x 4 0)=((x 2)+((x 1)+(x 2))*(x 0)/((x 0)+(x 1)))/20 := by
      change (((x 1)+(x 2))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 2 0 ≤ gap x + (∑j,full x j*common x 2 0 j)
   have eg: (∑j,full x j*common x 2 0 j)=(full x 1)*min (score x 2 1) (score x 0 1) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*(min (score x 2 1) (score x 0 1))+((full x 2)*0+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 2 1)≤(score x 0 1)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 0) (x 4) (x 3) (x 2) (x 1) (hx 0).le (hx 4).le (hx 3).le (hx 2).le (hx 1).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 2 0)=((2+(x 2)/((x 2)+(x 1))+(x 3)/((x 4)+(x 3)))/10) := by
      change ((-((x 1)/((x 1)+(x 2)))+((x 3)/((x 3)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 1)*(score x 2 1)=((x 2)+((x 3)+(x 2))*(x 4)/((x 4)+(x 3)))/20 := by
      change (((x 2)+(x 3))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 4)^2+(x 3)^2+(x 2)^2+(x 1)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 0) (x 1) (x 2) (x 3) (x 4) (hx 0).le (hx 1).le (hx 2).le (hx 3).le (hx 4).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 2 0)=((2+(x 3)/((x 3)+(x 4))+(x 2)/((x 1)+(x 2)))/10) := by
      change ((-((x 1)/((x 1)+(x 2)))+((x 3)/((x 3)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 1)*(score x 0 1)=((x 3)+((x 2)+(x 3))*(x 1)/((x 1)+(x 2)))/20 := by
      change (((x 2)+(x 3))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 2 2 ≤ gap x + (∑j,full x j*common x 2 2 j)
   have eg: (∑j,full x j*common x 2 2 j)=((full x 1)*(score x 2 1)+(full x 3)*(score x 2 3)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*(min (score x 2 1) (score x 2 1))+((full x 2)*0+((full x 3)*(min (score x 2 3) (score x 2 3))+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 2) (x 3) (x 4) (x 0) (x 1) (hx 2).le (hx 3).le (hx 4).le (hx 0).le (hx 1).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 2 2)=((4+((x 3)/((x 3)+(x 4)))^2+((x 4)/((x 3)+(x 4)))^2)/10) := by
    change ((2*((x 3)/((x 3)+(x 4)))^2-2*((x 3)/((x 3)+(x 4)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 1)*(score x 2 1)+(full x 3)*(score x 2 3))=((x 0)+(x 2)+(((x 4)+(x 0))*(x 3)+((x 2)+(x 3))*(x 4))/((x 3)+(x 4)))/20 := by
    change ((((x 2)+(x 3))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)+(((x 0)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 2 4 ≤ gap x + (∑j,full x j*common x 2 4 j)
   have eg: (∑j,full x j*common x 2 4 j)=(full x 3)*min (score x 2 3) (score x 4 3) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*0+((full x 3)*(min (score x 2 3) (score x 4 3))+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 2 3)≤(score x 4 3)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 2) (x 3) (x 4) (x 0) (x 1) (hx 2).le (hx 3).le (hx 4).le (hx 0).le (hx 1).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 2 4)=((2+(x 0)/((x 0)+(x 1))+(x 4)/((x 3)+(x 4)))/10) := by
      change ((-((x 3)/((x 3)+(x 4)))+((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 3)*(score x 2 3)=((x 0)+((x 4)+(x 0))*(x 3)/((x 3)+(x 4)))/20 := by
      change (((x 0)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 2) (x 1) (x 0) (x 4) (x 3) (hx 2).le (hx 1).le (hx 0).le (hx 4).le (hx 3).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 2 4)=((2+(x 4)/((x 4)+(x 3))+(x 0)/((x 1)+(x 0)))/10) := by
      change ((-((x 3)/((x 3)+(x 4)))+((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 3)*(score x 4 3)=((x 4)+((x 0)+(x 4))*(x 1)/((x 1)+(x 0)))/20 := by
      change (((x 0)+(x 4))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 1)^2+(x 0)^2+(x 4)^2+(x 3)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 3 0 ≤ gap x + (∑j,full x j*common x 3 0 j)
   have eg: (∑j,full x j*common x 3 0 j)=(full x 4)*min (score x 3 4) (score x 0 4) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*0+((full x 3)*0+((full x 4)*(min (score x 3 4) (score x 0 4))+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 3 4)≤(score x 0 4)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 3) (x 4) (x 0) (x 1) (x 2) (hx 3).le (hx 4).le (hx 0).le (hx 1).le (hx 2).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 3 0)=((2+(x 1)/((x 1)+(x 2))+(x 0)/((x 4)+(x 0)))/10) := by
      change ((((x 1)/((x 1)+(x 2)))-((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 4)*(score x 3 4)=((x 1)+((x 0)+(x 1))*(x 4)/((x 4)+(x 0)))/20 := by
      change (((x 0)+(x 1))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 3) (x 2) (x 1) (x 0) (x 4) (hx 3).le (hx 2).le (hx 1).le (hx 0).le (hx 4).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 3 0)=((2+(x 0)/((x 0)+(x 4))+(x 1)/((x 2)+(x 1)))/10) := by
      change ((((x 1)/((x 1)+(x 2)))-((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 4)*(score x 0 4)=((x 0)+((x 1)+(x 0))*(x 2)/((x 2)+(x 1)))/20 := by
      change (((x 0)+(x 1))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 2)^2+(x 1)^2+(x 0)^2+(x 4)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 3 1 ≤ gap x + (∑j,full x j*common x 3 1 j)
   have eg: (∑j,full x j*common x 3 1 j)=(full x 2)*min (score x 3 2) (score x 1 2) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*(min (score x 3 2) (score x 1 2))+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 3 2)≤(score x 1 2)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 1) (x 0) (x 4) (x 3) (x 2) (hx 1).le (hx 0).le (hx 4).le (hx 3).le (hx 2).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 3 1)=((2+(x 3)/((x 3)+(x 2))+(x 4)/((x 0)+(x 4)))/10) := by
      change ((-((x 2)/((x 2)+(x 3)))+((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 2)*(score x 3 2)=((x 3)+((x 4)+(x 3))*(x 0)/((x 0)+(x 4)))/20 := by
      change (((x 3)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 0)^2+(x 4)^2+(x 3)^2+(x 2)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 1) (x 2) (x 3) (x 4) (x 0) (hx 1).le (hx 2).le (hx 3).le (hx 4).le (hx 0).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 3 1)=((2+(x 4)/((x 4)+(x 0))+(x 3)/((x 2)+(x 3)))/10) := by
      change ((-((x 2)/((x 2)+(x 3)))+((x 4)/((x 0)+(x 4)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 2)*(score x 1 2)=((x 4)+((x 3)+(x 4))*(x 2)/((x 2)+(x 3)))/20 := by
      change (((x 3)+(x 4))/2)*((((x 2)/((x 2)+(x 3)))-((x 3)/((x 3)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 3 3 ≤ gap x + (∑j,full x j*common x 3 3 j)
   have eg: (∑j,full x j*common x 3 3 j)=((full x 2)*(score x 3 2)+(full x 4)*(score x 3 4)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*(min (score x 3 2) (score x 3 2))+((full x 3)*0+((full x 4)*(min (score x 3 4) (score x 3 4))+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 3) (x 4) (x 0) (x 1) (x 2) (hx 3).le (hx 4).le (hx 0).le (hx 1).le (hx 2).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 3 3)=((4+((x 4)/((x 4)+(x 0)))^2+((x 0)/((x 4)+(x 0)))^2)/10) := by
    change ((2*((x 4)/((x 0)+(x 4)))^2-2*((x 4)/((x 0)+(x 4)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 2)*(score x 3 2)+(full x 4)*(score x 3 4))=((x 1)+(x 3)+(((x 0)+(x 1))*(x 4)+((x 3)+(x 4))*(x 0))/((x 4)+(x 0)))/20 := by
    change ((((x 3)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)+(((x 0)+(x 1))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 4 1 ≤ gap x + (∑j,full x j*common x 4 1 j)
   have eg: (∑j,full x j*common x 4 1 j)=(full x 0)*min (score x 4 0) (score x 1 0) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*(min (score x 4 0) (score x 1 0))+((full x 1)*0+((full x 2)*0+((full x 3)*0+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 4 0)≤(score x 1 0)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 4) (x 0) (x 1) (x 2) (x 3) (hx 4).le (hx 0).le (hx 1).le (hx 2).le (hx 3).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 4 1)=((2+(x 2)/((x 2)+(x 3))+(x 1)/((x 0)+(x 1)))/10) := by
      change ((((x 2)/((x 2)+(x 3)))-((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 0)*(score x 4 0)=((x 2)+((x 1)+(x 2))*(x 0)/((x 0)+(x 1)))/20 := by
      change (((x 1)+(x 2))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 4) (x 3) (x 2) (x 1) (x 0) (hx 4).le (hx 3).le (hx 2).le (hx 1).le (hx 0).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 4 1)=((2+(x 1)/((x 1)+(x 0))+(x 2)/((x 3)+(x 2)))/10) := by
      change ((((x 2)/((x 2)+(x 3)))-((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 0)*(score x 1 0)=((x 1)+((x 2)+(x 1))*(x 3)/((x 3)+(x 2)))/20 := by
      change (((x 1)+(x 2))/2)*((((x 1)/((x 1)+(x 2)))-((x 2)/((x 2)+(x 3)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 3)^2+(x 2)^2+(x 1)^2+(x 0)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · change (2/51:ℝ)*score x 4 2 ≤ gap x + (∑j,full x j*common x 4 2 j)
   have eg: (∑j,full x j*common x 4 2 j)=(full x 3)*min (score x 4 3) (score x 2 3) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*0+((full x 1)*0+((full x 2)*0+((full x 3)*(min (score x 4 3) (score x 2 3))+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   by_cases hm:(score x 4 3)≤(score x 2 3)
   · rw [min_eq_left hm]
     have p0:=PentagonQuartic.nonadjacent_rate (x 2) (x 1) (x 0) (x 4) (x 3) (hx 2).le (hx 1).le (hx 0).le (hx 4).le (hx 3).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 4 2)=((2+(x 4)/((x 4)+(x 3))+(x 0)/((x 1)+(x 0)))/10) := by
      change ((-((x 3)/((x 3)+(x 4)))+((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 3)*(score x 4 3)=((x 4)+((x 0)+(x 4))*(x 1)/((x 1)+(x 0)))/20 := by
      change (((x 0)+(x 4))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 1)^2+(x 0)^2+(x 4)^2+(x 3)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
   · rw [min_eq_right (le_of_not_ge hm)]
     have p0:=PentagonQuartic.nonadjacent_rate (x 2) (x 3) (x 4) (x 0) (x 1) (hx 2).le (hx 3).le (hx 4).le (hx 0).le (hx 1).le (by linarith only[tm]) (addpos _ _) (addpos _ _)
     have l : (score x 4 2)=((2+(x 0)/((x 0)+(x 1))+(x 4)/((x 3)+(x 4)))/10) := by
      change ((-((x 3)/((x 3)+(x 4)))+((x 0)/((x 0)+(x 1)))+3)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have k : (full x 3)*(score x 2 3)=((x 0)+((x 4)+(x 0))*(x 3)/((x 3)+(x 4)))/20 := by
      change (((x 0)+(x 4))/2)*((((x 3)/((x 3)+(x 4)))-((x 4)/((x 0)+(x 4)))+1)/10)=_
      field_simp [fun i j=>(addpos i j).ne'];ring
     have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 2)^2+(x 3)^2+(x 4)^2+(x 0)^2+(x 1)^2)-1/5)/10) := by ring
     rw[l,k,g0];exact p0
 · exact Bool.noConfusion (show true=false from hn)
 · change (2/51:ℝ)*score x 4 4 ≤ gap x + (∑j,full x j*common x 4 4 j)
   have eg: (∑j,full x j*common x 4 4 j)=((full x 0)*(score x 4 0)+(full x 3)*(score x 4 3)) := by
    simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change ((full x 0)*(min (score x 4 0) (score x 4 0))+((full x 1)*0+((full x 2)*0+((full x 3)*(min (score x 4 3) (score x 4 3))+((full x 4)*0+0)))))=_
    simp
   rw[eg]
   have gg:gap x=((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10) := by unfold gap;simp only[Fin.sum_univ_succ,Fin.sum_univ_zero];change ((((x 0)^2+((x 1)^2+((x 2)^2+((x 3)^2+((x 4)^2+0)))))-1/5)/10) = _;ring
   rw[gg]
   have p0:=PentagonQuartic.equal_role_rate (x 4) (x 0) (x 1) (x 2) (x 3) (hx 4).le (hx 0).le (hx 1).le (hx 2).le (hx 3).le (by linarith only[tm]) (addpos _ _)
   have l : (score x 4 4)=((4+((x 0)/((x 0)+(x 1)))^2+((x 1)/((x 0)+(x 1)))^2)/10) := by
    change ((2*((x 0)/((x 0)+(x 1)))^2-2*((x 0)/((x 0)+(x 1)))+5)/10)=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have k : ((full x 0)*(score x 4 0)+(full x 3)*(score x 4 3))=((x 2)+(x 4)+(((x 1)+(x 2))*(x 0)+((x 4)+(x 0))*(x 1))/((x 0)+(x 1)))/20 := by
    change ((((x 1)+(x 2))/2)*((-((x 1)/((x 1)+(x 2)))+((x 0)/((x 0)+(x 1)))+1)/10)+(((x 0)+(x 4))/2)*((((x 4)/((x 0)+(x 4)))-((x 0)/((x 0)+(x 1)))+1)/10))=_
    field_simp [fun i j=>(addpos i j).ne'];ring
   have g0:((((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2)-1/5)/10)=((((x 4)^2+(x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2)-1/5)/10) := by ring
   rw[l,k,g0];exact p0
end
end PentagonRoleRate

/- Weighted finite incidence accounting for the five-role edit-stability theorem.
Each undirected missing model edge is available from either endpoint; each endpoint
contributes only its bounded discordant-neighbour mass. -/
namespace PentagonCharge
open Finset
variable {V:Type} [Fintype V]
noncomputable def avg (w f : V → ℝ) : ℝ := ∑i,w i*f i
noncomputable def pair (w : V→ℝ) (F : V→V→ℝ) : ℝ := avg w fun i=>avg w (F i)
set_option maxHeartbeats 6000000 in
theorem mono (w : V→ℝ) (hw:∀i,0≤ w i) {f g:V→ℝ} (h:∀i,f i≤ g i) : avg w f≤ avg w g :=
 sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (h i) (hw i)
set_option maxHeartbeats 6000000 in
theorem zero (w:V→ℝ) : avg w (fun _=>0)=0 := by simp[avg]
set_option maxHeartbeats 6000000 in
theorem pos (w : V→ℝ) (hw:∀i,0≤ w i) {f:V→ℝ} (h:∀i,0≤ f i) : 0≤ avg w f := by
 exact sum_nonneg fun i _=>mul_nonneg (hw i) (h i)
set_option maxHeartbeats 6000000 in
theorem add (w f g: V→ℝ) : avg w (fun i=>f i+g i)=avg w f+avg w g := by simp[avg,mul_add,sum_add_distrib]
set_option maxHeartbeats 6000000 in
theorem con (w f:V→ℝ) (c:ℝ) : avg w (fun j=> c*f j)=c*avg w f := by
 unfold avg;rw [mul_sum];apply sum_congr rfl;intros;ring
set_option maxHeartbeats 6000000 in
theorem swap (w:V→ℝ) (F:V→V→ℝ) : pair w F=pair w (fun i j=>F j i) := by
 unfold pair avg;simp_rw[mul_sum];rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intros;ring
set_option maxHeartbeats 6000000 in
theorem pmono (w : V→ℝ) (hw:∀i,0≤ w i) {F G:V→V→ℝ} (h:∀i j,F i j≤ G i j) : pair w F≤ pair w G :=
 mono w hw fun i=>mono w hw (fun j=>h i j)
set_option maxHeartbeats 6000000 in
theorem padd (w:V→ℝ)(F G:V→V→ℝ) : pair w (fun i j=>F i j+G i j)=pair w F+pair w G := by
 unfold pair;simp only [add]
set_option maxHeartbeats 6000000 in
/-- Nonnegative M is the expected missing model-edge score. B is the symmetric
bad relation's 0/1 indicator. C is the common-role charge for a bad pair.
Triangle-freeness is exactly what gives the displayed pointwise charge premise. -/
theorem charge (w : V→ℝ) (B M:V→V→ℝ) (C:V→V→V→ℝ) (L:ℝ) (hw:∀i,0≤ w i)
 (hs:∀i j,B i j=B j i) (hm:∀i j,0≤ M i j) (hL:∀i,avg w (B i)≤ L)
 (hc:∀i j k,B i j*C i j k≤ B i j*(M i k+M j k)) :
 pair w (fun i j=>B i j*avg w (C i j)) ≤ 2*L*pair w M := by
 let d:=fun i=>avg w (M i)
 have eq (i j:V) : B i j*avg w (C i j)≤ B i j*(d i+d j) := by
  calc
   _ = avg w (fun k=>B i j*C i j k) := (con w (C i j) (B i j)).symm
   _ ≤ avg w (fun k=>B i j*(M i k+M j k)) := mono w hw (hc i j)
   _ = B i j*avg w (fun k=>M i k+M j k) := con w _ _
   _ = _ := by rw [add]
 have flip:=swap w (fun i j=>B i j*d j)
 have rev : pair w (fun i j=>B i j*d j)=pair w (fun i j=>B i j*d i) := by
  rw [flip];congr 1;funext i j;rw [hs j i]
 have e (i:V) : avg w (fun j=>B i j*d i)=d i*avg w (B i) := by
  simpa only[mul_comm] using con w (B i) (d i)
 have ee : pair w (fun i j=>B i j*d i)≤ L*pair w M := by
  unfold pair;simp only[e];rw [←con]
  apply mono w hw;intro i;exact (mul_le_mul_of_nonneg_left (hL i) (pos w hw (hm i))).trans_eq (mul_comm _ _)
 calc
 _ ≤ pair w (fun i j=>B i j*(d i+d j)) := pmono w hw eq
 _ = 2*pair w (fun i j=>B i j*d i) := by simp only[mul_add,padd,rev];ring
 _ ≤ 2*(L*pair w M) := mul_le_mul_of_nonneg_left ee (by norm_num)
 _ = _ := by ring
end PentagonCharge

namespace PentagonEstimate
open Finset PentagonCharge
noncomputable section
variable {V:Type} [Fintype V]
set_option maxHeartbeats 6000000 in
theorem cavg (w:V→ℝ) (hw:∑i,w i=1) (c:ℝ) : avg w (fun _=>c)=c := by
 unfold avg;rw[←sum_mul,hw,one_mul]
set_option maxHeartbeats 6000000 in
theorem cp (w:V→ℝ)(c:ℝ)(f:V→V→ℝ) : pair w (fun i j=>c*f i j)=c*pair w f := by
 unfold pair;simp only [con]
set_option maxHeartbeats 6000000 in
/-- The factor 2 accounts for a missing edge being charged at either endpoint, not for double-counting directed edge mass. -/
theorem improvement (w:V→ℝ) (hw:∀i,0≤ w i) (h1:∑i,w i=1) (B M:V→V→ℝ)
 (F:V→V→V→ℝ) (Q:V→V→ℝ) (L gap:ℝ) (hp:0< L) (hg:0≤ gap)
 (hB:∀i j,0≤ B i j) (hs:∀i j,B i j=B j i) (hm:∀i j,0≤ M i j)
 (hl:∀i,avg w (B i)≤ L) (hc:∀i j k,B i j*F i j k ≤ B i j*(M i k+M j k))
 (hr:∀i j,B i j ≠ 0 → 2*L*Q i j≤ gap+avg w (F i j)) :
 pair w (fun i j=>B i j*Q i j)-pair w M≤ gap/2 := by
 have p:=charge w B M F L hw hs hm hl hc
 have b: pair w B≤ L := (mono w hw hl).trans_eq (cavg w h1 L)
 have r (i j:V) : 2*L*(B i j*Q i j)≤ gap*B i j+B i j*avg w (F i j) := by
  by_cases z:B i j=0
  · simp [z]
  · have hh:=mul_le_mul_of_nonneg_left (hr i j z) (hB i j)
    linarith only[hh]
 have rr:=pmono w hw r
 rw [cp,padd,cp] at rr
 have bs:=mul_le_mul_of_nonneg_left b hg
 by_contra! no
 have dd:=mul_pos hp (sub_pos.mpr no)
 nlinarith only[rr,p,bs,dd]
omit [Fintype V] in
set_option maxHeartbeats 6000000 in
/-- The contribution common to two model neighbourhoods is paid by a genuinely missing graph edge: otherwise those three vertices make a triangle. -/
theorem point_charge (G:SimpleGraph V) (ht:G.CliqueFree 3)(E:V→V→Prop)(Q:V→V→ℝ)(hq:∀i j,0≤ Q i j)
 (i j k:V) [DecidableRel G.Adj] [DecidableRel E] :
 let B:ℝ:=if G.Adj i j ∧ ¬E i j then 1 else 0
 let C:ℝ:=if E i k ∧ E j k then min (Q i k) (Q j k) else 0
 let M:=fun a b=>if E a b ∧ ¬G.Adj a b then Q a b else 0
 B*C ≤ B*(M i k+M j k) := by
 classical
 dsimp only
 by_cases e:G.Adj i j ∧ ¬E i j
 · rw[if_pos e,one_mul,one_mul]
   by_cases f:E i k ∧ E j k
   · rw[if_pos f]
     by_cases a:G.Adj i k
     · have no : ¬G.Adj j k := fun b=>ht {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e.1,a,b⟩)
       rw[if_neg (fun p:E i k ∧ ¬G.Adj i k=>p.2 a),if_pos ⟨f.2,no⟩,zero_add]
       exact min_le_right (Q i k) (Q j k)
     · rw[if_pos ⟨f.1,a⟩]
       have non : 0≤(if E j k ∧ ¬G.Adj j k then Q j k else 0) := by split <;> first | exact hq _ _ | exact le_rfl
       exact (min_le_left (Q i k) (Q j k)).trans (le_add_of_nonneg_right non)
   · rw[if_neg f]
     apply add_nonneg
     · split <;> first | exact hq _ _ | exact le_rfl
     · split <;> first | exact hq _ _ | exact le_rfl
 · rw[if_neg e,zero_mul,zero_mul]

end
end PentagonEstimate

namespace PentagonGrouping
open Finset
noncomputable section
open scoped Classical
variable {V K:Type} [Fintype V] [Fintype K]
/-- Total mass of a colour, including uneven and empty fibres. -/
noncomputable def amount (w:V→ℝ) (c:V→K) (k:K) : ℝ := by classical exact ∑v,if c v=k then w v else 0
set_option maxHeartbeats 6000000 in
theorem group (w:V→ℝ) (c:V→K)(f:K→ℝ) : (∑v,w v*f (c v))=∑k,amount w c k*f k := by
 classical
 symm;calc
 _ = ∑k,∑v,(if c v=k then w v else 0)*f k := by simp[amount,sum_mul]
 _ = ∑v,∑k,(if c v=k then w v else 0)*f k := sum_comm
 _ = _ := by apply sum_congr rfl;intro v _;simp [ite_mul]
set_option maxHeartbeats 6000000 in
theorem amount_sum (w:V→ℝ)(c:V→K) : ∑k,amount w c k=∑v,w v := by
 simpa only[mul_one] using (group w c (fun _=>1)).symm
omit [Fintype K] in
set_option maxHeartbeats 6000000 in
theorem amount_pos (w:V→ℝ)(hw:∀v,0≤ w v)(c:V→K)(k:K) : 0≤ amount w c k := by
 classical
 unfold amount;apply sum_nonneg;intros;split <;> simp [hw]
set_option maxHeartbeats 6000000 in
theorem pair_group (w:V→ℝ)(c:V→K)(H:K→K→ℝ) :
 (∑u,w u*(∑v,w v*H (c u) (c v)))=∑i,amount w c i*(∑j,amount w c j*H i j) := by
 simp_rw [group w c (H _)];exact group w c (fun i=>∑j,amount w c j*H i j)
set_option maxHeartbeats 6000000 in
theorem sum_both (w:V→ℝ)(c:V→K)(A:K→Prop) :
 (∑u,if A (c u) then w u else 0) = ∑i,if A i then amount w c i else 0 := by
 classical
 simpa only[mul_ite,mul_one,mul_zero] using group w c (fun j=>if A j then 1 else 0)
/-- Only neighbours of a fixed vertex are weighted; their five pairwise cyclic products
count missing model edges because a triangle prohibits any adjacency between them. -/
noncomputable def nb (G:SimpleGraph V)(u:V)(w:V→ℝ):V→ℝ := by classical exact fun v=>if G.Adj u v then w v else 0
noncomputable def missing (G:SimpleGraph V)(c:V→K)(E:K→K→Prop)(w:V→ℝ) : ℝ := by
 classical
 exact ∑u,∑v,if E (c u) (c v) ∧ ¬G.Adj u v then w u*w v else 0
set_option maxHeartbeats 6000000 in
theorem nb_pairs (G:SimpleGraph V) (ht:G.CliqueFree 3) (c:V→K)(E:K→K→Prop)(w:V→ℝ)(hw:∀i,0≤ w i)(u:V) :
 (∑i,∑j,if E i j then amount (nb G u w) c i * amount (nb G u w) c j else 0) ≤ missing G c E w := by
 classical
 have eq:=pair_group (nb G u w) c (fun i j=>if E i j then (1:ℝ) else 0)
 simp only[mul_ite,mul_one,mul_zero,mul_sum] at eq
 rw[←eq];unfold missing;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 by_cases e:E (c i) (c j)
 · by_cases hi:G.Adj u i <;> by_cases hj:G.Adj u j
   · have no : ¬G.Adj i j := fun z=>(ht {u,i,j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hi,hj,z⟩)).elim
     simp [nb,e,hi,hj,no]
   · by_cases h:G.Adj i j <;> simp [nb,e,hi,hj,h,hw,mul_nonneg]
   · by_cases h:G.Adj i j <;> simp [nb,e,hi,hj,h,hw,mul_nonneg]
   · by_cases h:G.Adj i j <;> simp [nb,e,hi,hj,h,hw,mul_nonneg]
 · simp [e]
end
end PentagonGrouping

namespace PentagonGraph
open Finset PentagonRoles PentagonCharge PentagonRoleRate
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
/-- The expected *ordered* adjacency cost in an actual finite graph. -/
def cost (G:SimpleGraph V) (w y:V→ℝ):ℝ:=pair w fun i j=>if G.Adj i j then y i*y j else 0
def sparse (G:SimpleGraph V) (w:V→ℝ):Prop:=∃y:V→ℝ,(∀i,0≤ y i ∧ y i≤1) ∧ avg w y=1/2 ∧ cost G w y≤1/25
def bnd (G:SimpleGraph V)(c:V→R) (i j:V):ℝ:=if G.Adj i j ∧ model (c i) (c j)=false then 1 else 0
omit [Fintype V] in
set_option maxHeartbeats 6000000 in
lemma b0 (G:SimpleGraph V)(c:V→R)(i j:V): 0≤ bnd G c i j:=by unfold bnd;split <;> norm_num
set_option maxHeartbeats 6000000 in
lemma model_sym (i j:R):model i j=model j i:=by simp [model,or_comm]
omit [Fintype V] in
set_option maxHeartbeats 6000000 in
lemma bs (G:SimpleGraph V)(c:V→R)(i j:V):bnd G c i j=bnd G c j i:=by
 unfold bnd;rw[G.adj_comm i j,model_sym (c i) (c j)]
set_option maxHeartbeats 6000000 in
lemma qpos (x:Wt)(hx:∀i,0< x i)(i j:R):0≤ score x i j := by
 unfold score;rw[←PentagonRoles.moment];apply div_nonneg _ (by norm_num)
 exact sum_nonneg fun k _=>mul_nonneg (occ_box _ (frac_box x hx) k i).1 (occ_box _ (frac_box x hx) k j).1
set_option maxHeartbeats 6000000 in
lemma sumavg {A:Type} [Fintype A] (w:V→ℝ)(f:A→V→ℝ) :
 (∑k,avg w (f k))=avg w (fun v=>∑k,f k v) := by unfold avg;simp_rw[mul_sum];rw[sum_comm]
set_option maxHeartbeats 6000000 in
lemma sumpair {A:Type} [Fintype A] (w:V→ℝ)(f:A→V→V→ℝ):
 (∑k,pair w (f k))=pair w (fun u v=>∑k,f k u v):=by unfold pair;rw[sumavg];simp only[sumavg]
set_option maxHeartbeats 6000000 in
lemma cost_sum (G:SimpleGraph V)(w:V→ℝ)(c:V→R)(x:Wt) :
 (∑k:P,cost G w (fun i=>occ (fractions x) k (c i)))=
 10*pair w (fun i j=>if G.Adj i j then score x (c i) (c j) else 0) := by
 unfold cost;rw[sumpair,←PentagonEstimate.cp];congr 1;funext i j
 by_cases e:G.Adj i j
 · simp only[e,if_true,PentagonRoles.moment,score];ring
 · simp [e]
set_option maxHeartbeats 6000000 in
lemma policies (G:SimpleGraph V)(w:V→ℝ)(c:V→R)(x:Wt)(hx:∀i,0< x i)(hs:∑i,x i=1)
 (hwgt:PentagonGrouping.amount w c=full x)
 (hh:pair w (fun i j=>if G.Adj i j then score x (c i) (c j) else 0)≤1/25):sparse G w := by
 have sm:=cost_sum G w c x
 have good:∃k:P,cost G w (fun i=>occ (fractions x) k (c i))≤1/25 := by
  by_contra! h
  have t:=sum_lt_sum_of_nonempty (s:=univ) (univ_nonempty : (univ:Finset P).Nonempty) (fun i _=>h i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  linarith only[t,sm,hh]
 obtain ⟨k,hk⟩:=good
 refine ⟨_,fun i=>occ_box _ (frac_box x hx) k (c i),?_,hk⟩
 unfold avg;rw[PentagonGrouping.group w c _,hwgt];exact mass x hx hs k
set_option maxHeartbeats 6000000 in
lemma charge_fees (G:SimpleGraph V)(ht:G.CliqueFree 3)(w:V→ℝ)(hw:∀i,0≤ w i)(h1:∑i,w i=1)(c:V→R)
 (x:Wt)(hx:∀i,0< x i)(htot:∑i,x i=1)(hwgt:PentagonGrouping.amount w c=full x)
 (hb:∀i,avg w (bnd G c i)≤1/51):sparse G w := by
 let Q:=fun i j=>score x (c i) (c j)
 let E:=fun i j=>model (c i) (c j)=true
 let M:=fun i j=>if E i j ∧ ¬G.Adj i j then Q i j else 0
 let F:=fun i j k=>common x (c i) (c j) (c k)
 let I:=fun i j=>if E i j then Q i j else 0
 let A:=fun i j=>if G.Adj i j then Q i j else 0
 have hp (i j:V):0≤ M i j:=by dsimp only[M];split <;> first | exact qpos x hx _ _ | exact le_rfl
 have point (i j k:V):bnd G c i j*F i j k≤ bnd G c i j*(M i k+M j k):=by
  simpa only[bnd,F,common,M,E,Q,Bool.and_eq_true,Bool.not_eq_true] using
    PentagonEstimate.point_charge G ht E Q (fun _ _=>qpos x hx _ _) i j k
 have hfee (i j:V)(bad:bnd G c i j≠0):2*(1/51)*Q i j≤ gap x+avg w (F i j):=by
  have e:model (c i) (c j)=false := by
   by_contra hn
   simp [bnd,hn] at bad
  have gr:avg w (F i j)=∑k,full x k*common x (c i) (c j) k := by unfold avg;dsimp only [F];rw[PentagonGrouping.group w c _,hwgt]
  rw[gr];simpa only[div_eq_mul_inv,one_mul] using threshold x hx htot (c i) (c j) e
 have imp:=PentagonEstimate.improvement w hw h1 (bnd G c) M F Q (1/51) (gap x) (by norm_num)
   (PentagonCoordinate.gap_nonneg x htot) (b0 G c) (bs G c) hp hb point hfee
 have account (i j:V):A i j+M i j=I i j+bnd G c i j*Q i j := by
  dsimp only[A,M,I,bnd,E];by_cases h:model (c i) (c j) = true <;> by_cases g:G.Adj i j <;> simp [h,g,Bool.eq_false_iff]
 have av : pair w A+pair w M=pair w I+pair w (fun i j=>bnd G c i j*Q i j) := by
  rw[←padd,←padd];congr 1;funext i j;exact account i j
 have id:pair w I=PentagonCoordinate.ideal x := by
  unfold pair avg;dsimp only[I,E,Q];rw[PentagonGrouping.pair_group w c (fun i j=>if model i j=true then score x i j else 0),hwgt];rfl
 have ee:=PentagonCoordinate.expected x hx htot
 apply policies G w c x hx htot hwgt
 change pair w A≤1/25
 linarith only[imp,av,id,ee]
end
end PentagonGraph

namespace PentagonHeavy
open Finset PentagonRoles PentagonGraph PentagonCharge
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
set_option maxHeartbeats 6000000 in
private theorem ne2(t:R):t≠t+2:=by fin_cases t <;> decide
set_option maxHeartbeats 6000000 in
private theorem anti (t i j:R)(e:i=t ∨ i=t+2)(f:j=t ∨ j=t+2):model i j=false:=by
 exact (show ∀ t i j:R,(i=t ∨ i=t+2)→(j=t ∨ j=t+2)→model i j=false from by decide) t i j e f
set_option maxHeartbeats 6000000 in
/-- A heavy independent model-pair needs no division by a zero pivot. The same choice
works with either a global edge-deletion budget or a pointwise error-degree budget. -/
theorem select (G:SimpleGraph V)(w:V→ℝ)(hw:∀i,0≤ w i)(c:V→R)(t:R)
 (h:1/2≤ PentagonGrouping.amount w c t+PentagonGrouping.amount w c (t+2)) :
 ∃y:V→ℝ,(∀i,0≤ y i ∧ y i≤1) ∧avg w y=1/2 ∧cost G w y≤ pair w (bnd G c) ∧
  (∀L:ℝ,(∀i,avg w (bnd G c i)≤ L)→cost G w y≤ L/2) := by
 let d:=fun i=>if c i=t ∨ c i=t+2 then (1:ℝ) else 0
 let m:=PentagonGrouping.amount w c t+PentagonGrouping.amount w c (t+2)
 have hm:0< m:=lt_of_lt_of_le (by norm_num) h
 have he (i:V):w i*d i=(if c i=t then w i else 0)+(if c i=t+2 then w i else 0):=by
  dsimp only[d];by_cases a:c i=t
  · have no:c i≠t+2:=fun e=>ne2 t (a.symm.trans e)
    rw[if_pos (Or.inl a),if_pos a,if_neg no,mul_one,add_zero]
  · by_cases b:c i=t+2
    · rw[if_pos (Or.inr b),if_neg a,if_pos b,mul_one,zero_add]
    · rw[if_neg (not_or.mpr ⟨a,b⟩),if_neg a,if_neg b,mul_zero,add_zero]
 have av : avg w d=m := by
  unfold avg;simp only[he,sum_add_distrib];unfold m PentagonGrouping.amount
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split <;> simp_all
 let k:ℝ:=(1/2)/m
 have hk0:0≤ k:=div_nonneg (by norm_num) hm.le
 have hk1:k≤1:=(div_le_one hm).mpr h
 let y:=fun i=>k*d i
 have box (i:V):0≤ y i ∧ y i≤1:=by
  dsimp only [y,d];split
  · simpa only[mul_one] using (show 0≤ k ∧ k≤1 from ⟨hk0,hk1⟩)
  · norm_num
 have sm : avg w y=1/2 := by change avg w (fun i=>k*d i)=1/2;rw[con,av];dsimp[k];field_simp
 have bp (i j:V):(if G.Adj i j then y i*y j else 0)≤ y i*bnd G c i j:=by
  by_cases a:c i=t∨c i=t+2 <;> by_cases b:c j=t∨c j=t+2
  · have ne:=anti t _ _ a b
    by_cases e:G.Adj i j
    · simp only[e,bnd,ne,true_and,if_true,mul_one];exact mul_le_of_le_one_right (box i).1 (box j).2
    · simp [e,bnd]
  · have z:y j=0:=by simp [y,d,b]
    simp only[z,mul_zero,ite_self]
    exact mul_nonneg (box i).1 (b0 G c i j)
  · have z:y i=0:=by simp [y,d,a]
    simp[z]
  · have z:y i=0:=by simp [y,d,a]
    simp[z]
 refine ⟨y,box,sm,?_,?_⟩
 · exact pmono w hw fun i j=>(bp i j).trans (mul_le_of_le_one_left (b0 G c i j) (box i).2)
 · intro L hl
   have e:=pmono w hw bp
   have bound:pair w (fun i j=>y i*bnd G c i j)≤ L/2:=by
    unfold pair;simp only[con];calc
     _ ≤ avg w (fun i=>L*y i) := mono w hw fun i=>(mul_le_mul_of_nonneg_left (hl i) (box i).1).trans_eq (mul_comm _ _)
     _ = L/2 := by rw[con,sm];ring
   exact e.trans bound

set_option maxHeartbeats 6000000 in
theorem local_sparse (G:SimpleGraph V)(ht:G.CliqueFree 3)(w:V→ℝ)(hw:∀i,0≤ w i)(h1:∑i,w i=1)(c:V→R)
 (hb:∀i,avg w (bnd G c i)≤1/51):sparse G w := by
 let v:=PentagonGrouping.amount w c
 by_cases e:∃t:R,1/2≤ v t+v (t+2)
 · obtain ⟨t,h⟩:=e;obtain ⟨y,box,sm,_,hy⟩:=select G w hw c t h
   exact ⟨y,box,sm,(hy _ hb).trans (by norm_num)⟩
 · push Not at e
   have s:∑j,v j=1:=(PentagonGrouping.amount_sum w c).trans h1
   let x:=PentagonCoordinate.margin v
   have pos(j:R):0< x j:=by dsimp[x,PentagonCoordinate.margin];linarith only[e j]
   have tt:=PentagonCoordinate.normalize v s
   exact charge_fees G ht w hw h1 c x pos tt.1 tt.2.symm hb
end
end PentagonHeavy

namespace PentagonFee
open Finset PentagonRoles PentagonRoleRate
noncomputable section
set_option maxHeartbeats 6000000 in
private theorem scalar (a b:ℝ)(h:0≤ a)(h2:a≤1)(h3:0≤ b)(h4:b≤1):
 2*a^2-2*a+5≤5 ∧ a-b+3≤5 ∧ -a+b+3≤5 := by
 have k:=mul_nonneg h (sub_nonneg.mpr h2);constructor <;> first | nlinarith only[k] | constructor <;> linarith
set_option maxHeartbeats 6000000 in
/-- In a bad role pair, the expected occupancy of its edge is at most one half. -/
theorem bad_upper (x:Wt)(hx:∀i,0< x i)(i j:R)(e:model i j=false):score x i j≤1/2 := by
 have lo (i:R):=frac_box x hx i
 fin_cases i <;> fin_cases j
 · change (2*(fractions x 0)^2-2*(fractions x 0)+5)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 0) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (-(fractions x 0)+(fractions x 2)+3)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 2) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change ((fractions x 0)-(fractions x 3)+3)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · exact Bool.noConfusion (show true=false from e)
 · change (2*(fractions x 1)^2-2*(fractions x 1)+5)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 1) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (-(fractions x 1)+(fractions x 3)+3)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change ((fractions x 1)-(fractions x 4)+3)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change (-(fractions x 0)+(fractions x 2)+3)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 2) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (2*(fractions x 2)^2-2*(fractions x 2)+5)/10≤1/2
   have r:=scalar (fractions x 2) (fractions x 2) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (-(fractions x 2)+(fractions x 4)+3)/10≤1/2
   have r:=scalar (fractions x 2) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change ((fractions x 0)-(fractions x 3)+3)/10≤1/2
   have r:=scalar (fractions x 0) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change (-(fractions x 1)+(fractions x 3)+3)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (2*(fractions x 3)^2-2*(fractions x 3)+5)/10≤1/2
   have r:=scalar (fractions x 3) (fractions x 3) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · exact Bool.noConfusion (show true=false from e)
 · change ((fractions x 1)-(fractions x 4)+3)/10≤1/2
   have r:=scalar (fractions x 1) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · change (-(fractions x 2)+(fractions x 4)+3)/10≤1/2
   have r:=scalar (fractions x 2) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
 · exact Bool.noConfusion (show true=false from e)
 · change (2*(fractions x 4)^2-2*(fractions x 4)+5)/10≤1/2
   have r:=scalar (fractions x 4) (fractions x 4) (lo _).1 (lo _).2 (lo _).1 (lo _).2
   linarith only[r.1,r.2.1,r.2.2]
set_option maxHeartbeats 6000000 in
/-- A tiny variance forces all adjacent role-pair charges above 1/12, uniformly. -/
theorem model_lower (x:Wt)(hx:∀i,0< x i)(hs:∑i,x i=1)(hg:gap x≤1/20000)(i j:R)(h:model i j=true):1/12≤ score x i j:=by
 have tm:((x 0)+((x 1)+((x 2)+((x 3)+((x 4)+0)))))=1:=by rw[Fin.sum_univ_five] at hs;linarith only[hs]
 have vs : (∑t,(x t-1/5)^2)=10*gap x := by unfold gap;rw[Fin.sum_univ_five,Fin.sum_univ_five];nlinarith only[tm]
 have box (t:R):1/6≤ x t ∧ x t≤7/30 := by
  have st:=single_le_sum (f:=fun a:R=>(x a-1/5)^2) (fun a _=>sq_nonneg _) (mem_univ t)
  rw[vs] at st
  constructor
  · by_contra! no;have z:=mul_pos (sub_pos.mpr no) (show 0<7/30-x t by linarith);nlinarith only [z,st,hg]
  · by_contra! no;have z:=mul_pos (sub_pos.mpr no) (show 0< x t-1/6 by linarith);nlinarith only [z,st,hg]
 have uf (t:R):5/12≤ fractions x t ∧ fractions x t≤7/12:=by
  fin_cases t
  · change 5/12≤(x 1)/((x 1)+(x 2)) ∧ (x 1)/((x 1)+(x 2))≤7/12
    have zz:0<((x 1)+(x 2)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 1).1,(box 1).2,(box 2).1,(box 2).2]
  · change 5/12≤(x 2)/((x 2)+(x 3)) ∧ (x 2)/((x 2)+(x 3))≤7/12
    have zz:0<((x 2)+(x 3)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 2).1,(box 2).2,(box 3).1,(box 3).2]
  · change 5/12≤(x 3)/((x 3)+(x 4)) ∧ (x 3)/((x 3)+(x 4))≤7/12
    have zz:0<((x 3)+(x 4)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 3).1,(box 3).2,(box 4).1,(box 4).2]
  · change 5/12≤(x 4)/((x 0)+(x 4)) ∧ (x 4)/((x 0)+(x 4))≤7/12
    have zz:0<((x 0)+(x 4)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 4).1,(box 4).2,(box 0).1,(box 0).2]
  · change 5/12≤(x 0)/((x 0)+(x 1)) ∧ (x 0)/((x 0)+(x 1))≤7/12
    have zz:0<((x 0)+(x 1)):=add_pos (hx _) (hx _)
    rw[le_div_iff₀ zz,div_le_iff₀ zz];constructor <;> linarith only[(box 0).1,(box 0).2,(box 1).1,(box 1).2]
 fin_cases i <;> fin_cases j
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 0)-(fractions x 1)+1)/10;linarith only[(uf 0).1,(uf 0).2,(uf 1).1,(uf 1).2]
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤(-(fractions x 0)+(fractions x 4)+1)/10;linarith only[(uf 0).1,(uf 0).2,(uf 4).1,(uf 4).2]
 · change 1/12≤((fractions x 0)-(fractions x 1)+1)/10;linarith only[(uf 0).1,(uf 0).2,(uf 1).1,(uf 1).2]
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 1)-(fractions x 2)+1)/10;linarith only[(uf 1).1,(uf 1).2,(uf 2).1,(uf 2).2]
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 1)-(fractions x 2)+1)/10;linarith only[(uf 1).1,(uf 1).2,(uf 2).1,(uf 2).2]
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 2)-(fractions x 3)+1)/10;linarith only[(uf 2).1,(uf 2).2,(uf 3).1,(uf 3).2]
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 2)-(fractions x 3)+1)/10;linarith only[(uf 2).1,(uf 2).2,(uf 3).1,(uf 3).2]
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 3)-(fractions x 4)+1)/10;linarith only[(uf 3).1,(uf 3).2,(uf 4).1,(uf 4).2]
 · change 1/12≤(-(fractions x 0)+(fractions x 4)+1)/10;linarith only[(uf 0).1,(uf 0).2,(uf 4).1,(uf 4).2]
 · exact Bool.noConfusion (show false=true from h)
 · exact Bool.noConfusion (show false=true from h)
 · change 1/12≤((fractions x 3)-(fractions x 4)+1)/10;linarith only[(uf 3).1,(uf 3).2,(uf 4).1,(uf 4).2]
 · exact Bool.noConfusion (show false=true from h)
end
end PentagonFee

namespace PentagonCover
set_option maxHeartbeats 6000000 in
/-- Sharp weighted vertex-cover constant of C5, used after placing the largest
independent pair into roles 0,2 and reflecting so A≥ B. -/
theorem sharp (u v T A B : ℝ) (ht:0≤ T) (hb:0≤ B) (hAB:B≤ A) (hub:B≤ u) (hva:A≤ v) (huv:T+A≤ u+v) :
 5*(T+A+B)^2 ≤ 9*(u*(T+B)+v*(T+A)+A*B) := by
 by_cases h:T≤ B
 · have e:=mul_nonneg (sub_nonneg.mpr hAB) (show 0≤2*A+B by linarith)
   have b:=mul_nonneg (sub_nonneg.mpr h) (show 0≤ A+B+5*(B+T) by linarith)
   nlinarith only [e,b,mul_nonneg (sub_nonneg.mpr hub) (show 0≤ T+B by linarith),mul_nonneg (sub_nonneg.mpr hva) (show 0≤ T+A by linarith)]
 · have t:0≤ T-B:=by linarith
   have c:0≤ A-B:=sub_nonneg.mpr hAB
   have base:=mul_nonneg (sub_nonneg.mpr huv) (show 0≤ T+B by linarith)
   nlinarith only [base,mul_nonneg (sub_nonneg.mpr hva) c,mul_nonneg hb (add_nonneg t c),sq_nonneg ((T-B)-(A-B)),sq_nonneg (T-B),sq_nonneg (A-B),mul_nonneg t c]
end PentagonCover

namespace PentagonCover
open Finset
set_option maxHeartbeats 6000000 in
/-- The five possible model roles: at least one of their two neighbour-role sets
leaves at most (3/√5) times the square root of the total cyclic cross-weight. -/
theorem best_role (a b c d e : ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d) (he:0≤ e) :
 ∃ j:Fin 5, 5*(![a+c+d,b+d+e,c+e+a,d+a+b,e+b+c] j)^2≤9*(a*b+b*c+c*d+d*e+e*a) := by
 let u:Fin 5→ℝ:=![a+c,b+d,c+e,d+a,e+b]
 obtain ⟨i,_,hm⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) u univ_nonempty
 fin_cases i
 · refine ⟨1,?_⟩
   change 5*(b+d+e)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (1:Fin 5) (mem_univ _)
   change b+d≤ a+c at m1
   have m2:=hm (2:Fin 5) (mem_univ _)
   change c+e≤ a+c at m2
   have m3:=hm (3:Fin 5) (mem_univ _)
   change d+a≤ a+c at m3
   have m4:=hm (4:Fin 5) (mem_univ _)
   change e+b≤ a+c at m4
   by_cases hh:e≤ d
   · have hh0:=sharp a c b d e hb he hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp c a b e d hb hd (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
 · refine ⟨2,?_⟩
   change 5*(c+e+a)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (2:Fin 5) (mem_univ _)
   change c+e≤ b+d at m1
   have m2:=hm (3:Fin 5) (mem_univ _)
   change d+a≤ b+d at m2
   have m3:=hm (4:Fin 5) (mem_univ _)
   change e+b≤ b+d at m3
   have m4:=hm (0:Fin 5) (mem_univ _)
   change a+c≤ b+d at m4
   by_cases hh:a≤ e
   · have hh0:=sharp b d c e a hc ha hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp d b c a e hc he (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
 · refine ⟨3,?_⟩
   change 5*(d+a+b)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (3:Fin 5) (mem_univ _)
   change d+a≤ c+e at m1
   have m2:=hm (4:Fin 5) (mem_univ _)
   change e+b≤ c+e at m2
   have m3:=hm (0:Fin 5) (mem_univ _)
   change a+c≤ c+e at m3
   have m4:=hm (1:Fin 5) (mem_univ _)
   change b+d≤ c+e at m4
   by_cases hh:b≤ a
   · have hh0:=sharp c e d a b hd hb hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp e c d b a hd ha (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
 · refine ⟨4,?_⟩
   change 5*(e+b+c)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (4:Fin 5) (mem_univ _)
   change e+b≤ d+a at m1
   have m2:=hm (0:Fin 5) (mem_univ _)
   change a+c≤ d+a at m2
   have m3:=hm (1:Fin 5) (mem_univ _)
   change b+d≤ d+a at m3
   have m4:=hm (2:Fin 5) (mem_univ _)
   change c+e≤ d+a at m4
   by_cases hh:c≤ b
   · have hh0:=sharp d a e b c he hc hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp a d e c b he hb (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
 · refine ⟨0,?_⟩
   change 5*(a+c+d)^2≤9*(a*b+b*c+c*d+d*e+e*a)
   have m1:=hm (0:Fin 5) (mem_univ _)
   change a+c≤ e+b at m1
   have m2:=hm (1:Fin 5) (mem_univ _)
   change b+d≤ e+b at m2
   have m3:=hm (2:Fin 5) (mem_univ _)
   change c+e≤ e+b at m3
   have m4:=hm (3:Fin 5) (mem_univ _)
   change d+a≤ e+b at m4
   by_cases hh:d≤ c
   · have hh0:=sharp e b a c d ha hd hh (by linarith only[m2]) (by linarith only[m3]) (by linarith only[m1])
     nlinarith only[hh0]
   · have hh0:=sharp b e a d c ha hc (le_of_not_ge hh) (by linarith only[m3]) (by linarith only[m2]) (by linarith only[m4])
     nlinarith only[hh0]
end PentagonCover

namespace PentagonRecolour
open Finset
noncomputable section
variable {V K : Type} [Fintype V]
/-- Error degree for a proposed colour t of u against the current colours of its neighbours. -/
noncomputable def err (G:SimpleGraph V) (E:K→K→Prop) (w:V→ℝ) (c:V→K) (u:V) (t:K) : ℝ := by
 classical
 exact ∑v,if G.Adj u v ∧ ¬E t (c v) then w v else 0
set_option maxHeartbeats 6000000 in
/-- Reassign only vertices above the defect threshold. A local best-fit colour against
the *old* neighbourhood always suffices; no mutually consistent choice is required. -/
theorem edit_to_degree (G:SimpleGraph V) (E:K→K→Prop) (w:V→ℝ) (hw:∀i,0≤ w i) (c:V→K)
 (R e:ℝ) (hR:0< R) (cover:∀u,∃t,err G E w c u t≤ R) (hm:(∑u,w u*err G E w c u (c u))≤2*e) :
 ∃t:V→K,∀u,err G E w t u (t u)≤ R+(2*e)/R := by
 classical
 let D:=fun u=>err G E w c u (c u)
 let H:=fun u=>R< D u
 let T:=∑u,if H u then w u else 0
 let t:=fun u=>if H u then (cover u).choose else c u
 have hd(u:V):0≤ D u:=by dsimp[D,err];apply sum_nonneg;intros;split <;> simp[hw]
 have av:T*R≤2*e:=by
  refine le_trans ?_ hm;unfold T;rw[sum_mul];apply sum_le_sum;intro u _
  by_cases h:H u
  · simp only[h,if_true];exact mul_le_mul_of_nonneg_left (le_of_lt h) (hw u)
  · simp only[h,if_false,zero_mul];exact mul_nonneg (hw u) (hd u)
 have hT:T≤2*e/R:=(le_div_iff₀ hR).mpr av
 refine ⟨t,fun u=>?_⟩
 have pre:err G E w c u (t u)≤ R:=by
  by_cases h:H u
  · simpa only[t,h,if_true] using (cover u).choose_spec
  · simpa only[t,h,if_false] using (le_of_not_gt h)
 have diff:err G E w t u (t u)≤ err G E w c u (t u)+T := by
  unfold err T;rw[←sum_add_distrib];apply sum_le_sum;intro v _
  by_cases hh:H v
  · simp only[hh,if_true];split <;> split <;> linarith only[hw v]
  · have eq:t v=c v:=by simp [t,hh]
    simp [hh,eq]
 linarith only [diff,pre,hT]
set_option maxHeartbeats 6000000 in
/-- Final exact conversion of global edit mass to the local maximum error degree. -/
theorem constant (e R : ℝ) (he:e≤1/40000) (h:0< R) (hr:5*R^2=54*e) : R+2*e/R≤1/51 := by
 have eq : R+2*e/R = (32/27:ℝ)*R := by field_simp; nlinarith only[hr]
 rw[eq]; by_contra! hbad
 have q : 0< (32/27*R-1/51)*(32/27*R+1/51) := mul_pos (sub_pos.mpr hbad) (by linarith)
 nlinarith only[he,hr,q]
end
end PentagonRecolour

namespace PentagonBestFit
open Finset PentagonRoles
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
set_option maxHeartbeats 6000000 in
/-- Against the original assignment each vertex has a cyclic role whose uncovered
neighbour mass is at most the sharp weighted pentagon-cover radius. -/
theorem fit (G:SimpleGraph V)(ht:G.CliqueFree 3)(w:V→ℝ)(hw:∀i,0≤ w i)(c:V→R)(u:V):
 ∃t:R,10*(PentagonRecolour.err G (fun i j:R=>model i j=true) w c u t)^2≤
 9*PentagonGrouping.missing G c (fun i j:R=>model i j=true) w := by
 let a:=PentagonGrouping.amount (PentagonGrouping.nb G u w) c
 have hp (i:R):0≤ a i:=by
  apply PentagonGrouping.amount_pos;intro v;dsimp only[PentagonGrouping.nb];split <;> first | exact hw _ | exact le_rfl
 let edge:=a 0*a 1+a 1*a 2+a 2*a 3+a 3*a 4+a 4*a 0
 have box := PentagonGrouping.nb_pairs G ht c (fun i j:R=>model i j=true) w hw u
 have edges:2*edge≤ PentagonGrouping.missing G c (fun i j:R=>model i j=true) w := by
  calc
   2*edge = ∑ i:R,∑j:R,if model i j=true then a i*a j else 0 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    change 2*edge=(0+(a 0*a 1+(0+(0+(a 0*a 4+0)))))+((a 1*a 0+(0+(a 1*a 2+(0+(0+0)))))+((0+(a 2*a 1+(0+(a 2*a 3+(0+0)))))+((0+(0+(a 3*a 2+(0+(a 3*a 4+0)))))+((a 4*a 0+(0+(0+(a 4*a 3+(0+0)))))+0))))
    dsimp[edge];ring
   _ ≤ _ := by
    refine le_trans (le_of_eq ?_) box
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    by_cases h:model i j=true <;> simp [h,a]
 have rows (t:R):PentagonRecolour.err G (fun i j:R=>model i j=true) w c u t =
  ∑j:R,if ¬model t j=true then a j else 0 := by
  have q:=PentagonGrouping.sum_both (PentagonGrouping.nb G u w) c (fun j=>¬model t j=true)
  calc
   _ = ∑v,@ite ℝ (¬model t (c v)=true) (Classical.propDecidable _) (PentagonGrouping.nb G u w v) 0 := by
    unfold PentagonRecolour.err
    apply sum_congr rfl;intro v _
    by_cases g:G.Adj u v <;> by_cases e:model t (c v)=true <;> simp [PentagonGrouping.nb,g,e]
   _ = ∑j:R,@ite ℝ (¬model t j=true) (Classical.propDecidable _) (PentagonGrouping.amount (PentagonGrouping.nb G u w) c j) 0 := q
   _ = _ := by
    apply sum_congr rfl;intro j _
    by_cases h:¬model t j=true
    · rw[if_pos h,if_pos h]
    · rw[if_neg h,if_neg h]
 have rr:=PentagonCover.best_role (a 0) (a 1) (a 2) (a 3) (a 4) (hp _) (hp _) (hp _) (hp _) (hp _)
 obtain ⟨t,h⟩:=rr;refine ⟨t,?_⟩;rw[rows]
 have tb:(∑j:R,if ¬model t j=true then a j else 0)=
  ![a 0+a 2+a 3,a 1+a 3+a 4,a 2+a 4+a 0,a 3+a 0+a 1,a 4+a 1+a 2] t := by
  fin_cases t
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (a 0+(0+(a 2+(a 3+(0+0)))))=a 0+a 2+a 3
    ring
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (0+(a 1+(0+(a 3+(a 4+0)))))=a 1+a 3+a 4
    ring
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (a 0+(0+(a 2+(0+(a 4+0)))))=a 2+a 4+a 0
    ring
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (a 0+(a 1+(0+(a 3+(0+0)))))=a 3+a 0+a 1
    ring
  · simp only[Fin.sum_univ_succ,Fin.sum_univ_zero]
    change (0+(a 1+(a 2+(0+(a 4+0)))))=a 4+a 1+a 2
    ring
 rw[tb];unfold edge at edges;nlinarith only[h,edges]
end
end PentagonBestFit

namespace PentagonGlobal
open Finset PentagonRoles PentagonGraph PentagonCharge PentagonRoleRate
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
set_option maxHeartbeats 6000000 in
/-- The undiscounted ordered mass of model adjacencies missing in G, expressed as a double integral. -/
private theorem missing_pair (G:SimpleGraph V)(w:V→ℝ)(c:V→R):
 PentagonGrouping.missing G c (fun i j:R=>model i j=true) w=
 pair w (fun i j=>if model (c i) (c j)=true ∧ ¬G.Adj i j then (1:ℝ) else 0):=by
 unfold PentagonGrouping.missing pair avg;simp only[mul_ite,mul_one,mul_zero,mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases g:model (c i) (c j)=true ∧ ¬G.Adj i j <;> simp [g]
set_option maxHeartbeats 6000000 in
/-- A vertex's old weighted error degree or any new one has exactly the same normalization as the ordered edge-deletion budget. -/
private theorem err_eq (G:SimpleGraph V)(w:V→ℝ)(c:V→R)(i:V):
 PentagonRecolour.err G (fun i j:R=>model i j=true) w c i (c i)=avg w (bnd G c i) := by
 unfold PentagonRecolour.err avg bnd;simp only [mul_ite,mul_one,mul_zero,Bool.not_eq_true]
set_option maxHeartbeats 6000000 in
/-- Main weighted theorem: a bounded total weight of deleted edges is sufficient; neither local concentration nor the number of absent model edges is assumed. -/
theorem of_deletions (G:SimpleGraph V)(ht:G.CliqueFree 3)(w:V→ℝ)(hw:∀i,0≤ w i)(h1:∑i,w i=1)(c:V→R)
 (hed:pair w (bnd G c)≤1/20000):sparse G w := by
 by_contra no
 let e:=pair w (bnd G c)/2
 have he:e≤1/40000:=by dsimp[e];linarith only [hed]
 let v:=PentagonGrouping.amount w c
 by_cases hv:∃t:R,1/2≤ v t+v (t+2)
 · obtain ⟨t,h⟩:=hv;obtain ⟨y,box,sm,hk,_⟩:=PentagonHeavy.select G w hw c t h
   exact no ⟨y,box,sm,hk.trans (hed.trans (by norm_num))⟩
 push Not at hv
 let x:=PentagonCoordinate.margin v
 have hx(i:R):0< x i:=by dsimp[x,PentagonCoordinate.margin];linarith only[hv i]
 have vt:∑j,v j=1:=(PentagonGrouping.amount_sum w c).trans h1
 obtain ⟨hs,xt⟩:=PentagonCoordinate.normalize v vt
 have hwgt:PentagonGrouping.amount w c=full x:=xt.symm
 let E:=fun i j:R=>model i j=true
 let Q:=fun i j=>score x (c i) (c j)
 let M:=fun i j=>if E (c i) (c j) ∧ ¬G.Adj i j then Q i j else 0
 let m:=PentagonGrouping.missing G c E w
 let A:=fun i j=>if G.Adj i j then Q i j else 0
 let I:=fun i j=>if E (c i) (c j) then Q i j else 0
 have bad : 1/25< pair w A := lt_of_not_ge (fun z=>no (policies G w c x hx hs hwgt z))
 have agg : pair w A+pair w M=PentagonCoordinate.ideal x+pair w (fun i j=>bnd G c i j*Q i j):=by
  have p:pair w I=PentagonCoordinate.ideal x:=by unfold pair avg;dsimp only[I,E,Q];rw[PentagonGrouping.pair_group w c (fun i j=>if model i j=true then score x i j else 0),hwgt];rfl
  rw[←p,←padd,←padd];congr 1;funext i j;dsimp only[A,M,I,E,bnd];by_cases h:model (c i) (c j)=true <;> by_cases g:G.Adj i j <;> simp [g,h,Bool.eq_false_iff]
 have qb:pair w (fun i j=>bnd G c i j*Q i j)≤ e:=by
  have h (i j:V):bnd G c i j*Q i j≤(1/2)*bnd G c i j:=by
   by_cases e:G.Adj i j ∧ model (c i) (c j)=false
   · have z:bnd G c i j=1:=if_pos e
     rw[z,one_mul,mul_one];exact PentagonFee.bad_upper x hx (c i) (c j) e.2
   · simp [bnd,e]
  have t:=pmono w hw h;rw[PentagonEstimate.cp] at t;dsimp[e];linarith only[t]
 have posM:0≤ pair w M:=by apply pos w hw;intro i;apply pos w hw;intro j;dsimp only[M];split <;> first | exact qpos x hx _ _ | exact le_rfl
 have ee:=PentagonCoordinate.expected x hx hs
 have gapNN:=PentagonCoordinate.gap_nonneg x hs
 have pg:gap x<2*e:=by linarith only[bad,agg,ee,qb,posM]
 have ep:0< e:=by linarith only[pg,gapNN]
 have fee:(1/12)*m≤ pair w M:=by
  dsimp only[m,E];rw[missing_pair,←PentagonEstimate.cp];apply pmono w hw;intro i j
  change (1/12)*(if E (c i) (c j) ∧ ¬G.Adj i j then 1 else 0)≤ M i j
  by_cases g:E (c i) (c j) ∧ ¬G.Adj i j
  · have qm:M i j=Q i j:=if_pos g
    rw[qm,if_pos g,mul_one];exact PentagonFee.model_lower x hx hs (by linarith only[he,pg]) _ _ g.1
  · simp [M,g]
 have mb:m<12*e:=by linarith only[bad,agg,ee,qb,fee,gapNN]
 let R0:=Real.sqrt (54*e/5)
 have Rp:0< R0:=Real.sqrt_pos.mpr (by positivity)
 have Rs:5*R0^2=54*e:=by dsimp[R0];rw[Real.sq_sqrt (by positivity)];ring
 have cover (u:V):∃t:R,PentagonRecolour.err G E w c u t≤ R0:=by
  obtain ⟨t,h⟩:=PentagonBestFit.fit G ht w hw c u;refine ⟨t,?_⟩
  change 10*(PentagonRecolour.err G E w c u t)^2≤9*m at h
  by_contra! hbad
  have zz:=mul_pos (sub_pos.mpr hbad) (show 0< PentagonRecolour.err G E w c u t+R0 by linarith)
  nlinarith only[h,mb,Rs,zz]
 have ht0:(∑i,w i*PentagonRecolour.err G E w c i (c i))≤2*e := by
  dsimp only[E];simp only[err_eq];change pair w (bnd G c)≤2*(pair w (bnd G c)/2);linarith
 obtain ⟨t,ht⟩:=PentagonRecolour.edit_to_degree G E w hw c R0 e Rp cover ht0
 have limit:=PentagonRecolour.constant e R0 he Rp Rs
 exact no (PentagonHeavy.local_sparse G ‹G.CliqueFree 3› w hw h1 t (fun i=>(err_eq G w t i).ge.trans ((ht i).trans limit)))
end
end PentagonGlobal

/- Real specialization of the public, merged rational pipage-rounding argument in
Erdos128.erdos_128.R1.H2.R2.H2.R2, §§1–2. The graph rounding argument is prior work;
we change the scalar domain to allow direct use of arbitrary real occupancy certificates. -/
namespace PentagonRealRound
open Finset SimpleGraph
set_option maxHeartbeats 6000000 in
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩


set_option maxHeartbeats 6000000 in
private lemma induce_empty_edgeSet_ncard {V : Type} (G : SimpleGraph V) :
    (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
  have : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v => exact u.2.elim
  rw [this, Set.ncard_empty]

set_option maxHeartbeats 6000000 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
/-- Exact finite-`n` zero-loss real fractional sparse-half rounding theorem. -/
theorem fractional_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp; omega, ?_⟩
    rw [induce_empty_edgeSet_ncard]; simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hSk]; omega, ?_⟩
    have h2 := two_mul_induce_edgeSet_ncard G S
    have h25q : 25 * ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      linarith [hSQ, hy_edge, hedge]
    have h25n : 25 * (∑ u ∈ S, #(S.filter (G.Adj u))) ≤ n ^ 2 := by exact_mod_cast h25q
    omega

end PentagonRealRound

/- Convert the fractional stability theorem to the floor-half bound in a finite graph. -/
namespace PentagonFinite
open Finset PentagonRoles PentagonGraph PentagonCharge
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V]
/-- Ordered bad edges: exactly twice the number of unordered graph edges which have to be deleted to respect this particular five-role assignment. -/
def ordered (G:SimpleGraph V)(c:V→R):ℕ:=by
 classical
 exact ∑i,((univ:Finset V).filter fun j=>G.Adj i j ∧ model (c i) (c j)=false).card
set_option maxHeartbeats 6000000 in
private theorem degree_total (G:SimpleGraph V)(c:V→R):
 (∑i:V,∑j:V,bnd G c i j)=(ordered G c:ℝ) := by
 classical
 unfold ordered;push_cast;apply sum_congr rfl;intro i _
 unfold bnd;simp
set_option maxHeartbeats 6000000 in
private theorem scale (s:ℝ) (F:V→V→ℝ):pair (fun _=>s) F=s^2*(∑i,∑j,F i j):=by
 unfold pair avg;simp_rw[←mul_sum];ring
set_option maxHeartbeats 6000000 in
/-- Integer formulation, valid without a parity, density, degree, nonempty-order or regularity assumption. -/
theorem sparse_half (G:SimpleGraph V)(ht:G.CliqueFree 3)(c:V→R)
 (ho:20000*ordered G c≤ Fintype.card V^2):
 ∃S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤ Fintype.card V^2 := by
 classical
 let n:=Fintype.card V
 by_cases hn:0< n
 · let N:ℝ:=n
   have hN:0< N:=by dsimp only[N]; exact_mod_cast hn
   let w:=fun _:V=>(1:ℝ)/N
   have ht1:(∑i,w i)=1:=by dsimp only[w];rw[sum_const,card_univ,nsmul_eq_mul];change N*(1/N)=1;field_simp
   have eq (z:ℝ):(1/N)^2*z = z/N^2:=by field_simp
   have budget:pair w (bnd G c)≤1/20000:=by
    change pair (fun _:V=>1/N) (bnd G c)≤1/20000
    rw[scale,degree_total,eq]
    apply (div_le_div_iff₀ (sq_pos_of_pos hN) (by norm_num : (0:ℝ)<20000)).mpr
    have oo:(20000:ℝ)*ordered G c≤ N^2:=by dsimp only[N,n]; exact_mod_cast ho
    linarith only[oo]
   obtain ⟨y,box,sm,hcost⟩:=PentagonGlobal.of_deletions G ht w (fun _=>by dsimp [w];positivity) ht1 c budget
   change (∑i,(1/N)*y i)=(1/2:ℝ) at sm
   rw[←mul_sum] at sm;field_simp [hN.ne'] at sm
   have kbound:((n/2:ℕ):ℝ)≤ N/2:=by
    apply (le_div_iff₀ (by norm_num:(0:ℝ)<2)).mpr
    dsimp only[N];exact_mod_cast (Nat.div_mul_le_self n 2)
   apply PentagonRealRound.fractional_sparse_half G y box
   · change ((n/2:ℕ):ℝ)≤ _;linarith only[kbound,sm]
   · unfold cost at hcost;change pair (fun _:V=>1/N) _≤1/25 at hcost
     rw[scale,eq] at hcost
     have he:=(div_le_div_iff₀ (sq_pos_of_pos hN) (by norm_num : (0:ℝ)<25)).mp hcost
     change _≤ N^2;linarith only[he]
 · have hz:Fintype.card V=0:=by change n=0;omega
   have : IsEmpty V:=Fintype.card_eq_zero_iff.mp hz
   refine ⟨∅,by simp,?_⟩
   rw[Set.eq_empty_of_isEmpty (G.induce (∅:Set V)).edgeSet,Set.ncard_empty,Nat.mul_zero]
   exact Nat.zero_le _
end
end PentagonFinite

namespace PentagonFinite
open Finset PentagonRoles
/-- Each exceptional unordered edge is counted at most twice by the ordered defect budget. -/
theorem ordered_le_edits {V:Type} [Fintype V] (G:SimpleGraph V) (c:V→Fin 5)
 (F:Finset (Sym2 V)) (cov:∀u v, G.Adj u v → s(u,v) ∈ F ∨ c u + 1 = c v ∨ c v + 1 = c u) : ordered G c ≤ 2*F.card := by
 classical
 let B : SimpleGraph V :=
  { Adj:=fun i j=>G.Adj i j ∧ model (c i) (c j)=false
    symm.symm i j h :=⟨h.1.symm,(PentagonGraph.model_sym _ _).trans h.2⟩
    loopless.irrefl i h :=G.loopless.irrefl i h.1 }
 have sub : B.edgeSet⊆(F:Set (Sym2 V)) := by
  intro t
  induction t using Sym2.ind with
  | _ u v =>
   intro h
   change G.Adj u v ∧ model (c u) (c v)=false at h
   rcases cov _ _ h.1 with f|cc
   · exact f
   · have good:model (c u) (c v)=true := by simpa only[model,decide_eq_true_eq] using cc
     exact False.elim ((by decide : true ≠ false) (good.symm.trans h.2))
 have eq : ordered G c=∑v,B.degree v := by
  unfold ordered;apply sum_congr rfl;intro i _
  rw[←SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
 have hand : ∑v,B.degree v=2*B.edgeSet.ncard := by
  rw[SimpleGraph.sum_degrees_eq_twice_card_edges];congr 1;rw[Set.ncard_eq_toFinset_card'];rfl
 have small:=Set.ncard_le_ncard sub (Set.toFinite _)
 rw[Set.ncard_coe_finset] at small
 exact eq.le.trans (hand.le.trans (Nat.mul_le_mul_left 2 small))
end PentagonFinite

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2.H1 := by
 intro V _ G φ F s ht _ hf hb _ _
 apply PentagonFinite.sparse_half G ht φ
 have h:=PentagonFinite.ordered_le_edits G φ F hf
 omega
