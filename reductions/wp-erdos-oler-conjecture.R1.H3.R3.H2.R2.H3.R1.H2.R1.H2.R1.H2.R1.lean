import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib
/-!
# Exact degree profiles at excess three

From drdedge/erdos-oler-lean (Claude Code), following Wang, Yue and
Zeng, arXiv:2612.21789v1 (withdrawn), with plane geometry from PR 269695.
Codex (gpt-6) adapted the finite incidence and wall counts from the
excess-two split, retaining the original penalty certificate. The minimum
degree bound excludes a single degree-three negative defect.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
open Real Finset
open Complex (exp I)
def H1 : Prop :=
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
  0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:=r*exp (π/3*I)^j i
 let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:=#{i|x=c i∧y=c (i+1)}
 let h i x:=(star (e i)*(x-q (c i))).re
 let l i:=h i (q (c (i+1)))
 let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀x y,x≠y→1≤dist (q x) (q y))∧
 (∀i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n → ∀v,4≤w v

def H2 : Prop :=
 (∃(k n s:ℕ)(_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:=r*exp (π/3*I)^j i
 let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:=#{i|x=c i∧y=c (i+1)}
 let h i x:=(star (e i)*(x-q (c i))).re
 let l i:=h i (q (c (i+1)))
 let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 let a i:=#{v|w v=i}
 a 9=1∧a 8=0∧a 7=0∧(a 4=1∧a 5=1∨a 4=0∧a 5=3)∧(∀v,4≤w v∧w v≤9)∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→¬(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2
 let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180
 let B (x y z:ℝ):=100*(√(4*y*z-(y+z-x)^2)/√3-1)
 ∃p:ℝ→ℝ→ℝ,
 let E x a r:=∃u v m n h,V u v x m n h∧a+h≤180∧r=4/3*(h-60)+p u m+p v n-B u v x
 let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a
 ∀x y z a b d:ℝ,V x y z a b d→
 |p x a|≤45*min 1 (max (x-2) 0)∧(∀u v m n h,V u v x m n h→a+h≤180→0≤p x a+p x h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W x a i j k+W y b j k i+W z d k i j≤B x y z)∧∀h i j:ℝ,E x a h→E y b i→E z d j→h+i+j≤B x y z+40)

def H3 : Prop :=
 (∃(k n s:ℕ)(_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:=r*exp (π/3*I)^j i
 let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:=#{i|x=c i∧y=c (i+1)}
 let h i x:=(star (e i)*(x-q (c i))).re
 let l i:=h i (q (c (i+1)))
 let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 let a i:=#{v|w v=i}
 a 9=0∧a 8=1∧a 7=1∧(a 4=1∧a 5=1∨a 4=0∧a 5=3)∧(∀v,4≤w v∧w v≤9)∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→¬(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2
 let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180
 let B (x y z:ℝ):=100*(√(4*y*z-(y+z-x)^2)/√3-1)
 ∃p:ℝ→ℝ→ℝ,
 let E x a r:=∃u v m n h,V u v x m n h∧a+h≤180∧r=4/3*(h-60)+p u m+p v n-B u v x
 let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a
 ∀x y z a b d:ℝ,V x y z a b d→
 |p x a|≤45*min 1 (max (x-2) 0)∧(∀u v m n h,V u v x m n h→a+h≤180→0≤p x a+p x h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W x a i j k+W y b j k i+W z d k i j≤B x y z)∧∀h i j:ℝ,E x a h→E y b i→E z d j→h+i+j≤B x y z+40)

def H4 : Prop :=
 (∃(k n s:ℕ)(_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:=r*exp (π/3*I)^j i
 let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:=#{i|x=c i∧y=c (i+1)}
 let h i x:=(star (e i)*(x-q (c i))).re
 let l i:=h i (q (c (i+1)))
 let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 let a i:=#{v|w v=i}
 a 9=0∧a 8=0∧a 7=3∧(a 4=1∧a 5=1∨a 4=0∧a 5=3)∧(∀v,4≤w v∧w v≤9)∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→¬(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2
 let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180
 let B (x y z:ℝ):=100*(√(4*y*z-(y+z-x)^2)/√3-1)
 ∃p:ℝ→ℝ→ℝ,
 let E x a r:=∃u v m n h,V u v x m n h∧a+h≤180∧r=4/3*(h-60)+p u m+p v n-B u v x
 let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a
 ∀x y z a b d:ℝ,V x y z a b d→
 |p x a|≤45*min 1 (max (x-2) 0)∧(∀u v m n h,V u v x m n h→a+h≤180→0≤p x a+p x h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W x a i j k+W y b j k i+W z d k i j≤B x y z)∧∀h i j:ℝ,E x a h→E y b i→E z d j→h+i+j≤B x y z+40)

open Finset
set_option maxHeartbeats 500000 in
lemma boundary {s k : ℕ} [NeZero (s*k)] (hk : 3 ≤ k) (hs : s=3 ∨ s=4)
    (j : ZMod (s*k) → ℕ)
    (dj : ∀ i, j i = if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0) :
    ∑ i, (j (i+1)+6-j i)%6 = 6 := by
  have hm : 1 < s*k := by rcases hs with rfl|rfl <;> omega
  have point (i : ZMod (s*k)) :
      (j (i+1)+6-j i)%6 + j i = j (i+1) + (if i = -1 then 6 else 0) := by
    have val : (i+1).val = (i.val+1)%(s*k) := by
      rw [ZMod.val_add,ZMod.val_one'' hm.ne']
    have lt := ZMod.val_lt i
    have small (x : ZMod (s*k)) : x.val/k < s :=
      Nat.div_lt_of_lt_mul ((ZMod.val_lt x).trans_eq (Nat.mul_comm _ _))
    have a := small i
    have b := small (i+1)
    rw [dj i,dj (i+1)]
    by_cases eq : i.val+1=s*k
    · have zero : i+1=0 := by
        apply ZMod.val_injective
        rw [val,eq,Nat.mod_self,ZMod.val_zero]
      have endi := eq_neg_of_add_eq_zero_left zero
      have last : s-1 ≤ i.val/k := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        rcases hs with rfl|rfl <;> simp <;> omega)
      rw [if_pos endi,zero,ZMod.val_zero,Nat.zero_div]
      rcases hs with rfl|rfl
      · simp; omega
      · rw [show i.val / k = 3 by omega]
        decide
    · have next : (i+1).val = i.val+1 := by rw [val,Nat.mod_eq_of_lt (by omega)]
      have nz : i ≠ -1 := by
        intro e
        rw [show i+1=0 by rw [e,neg_add_cancel],ZMod.val_zero] at next
        omega
      have mon : i.val/k ≤ (i+1).val/k := Nat.div_le_div_right (by omega)
      rw [if_neg nz]
      rcases hs with rfl|rfl
      · simp; omega
      · generalize i.val/k = x at *
        generalize (i+1).val/k = y at *
        interval_cases x <;> interval_cases y <;> first | omega | decide
  have sum := Finset.sum_congr (s₁ := univ) rfl (fun i _ => point i)
  rw [sum_add_distrib,sum_add_distrib] at sum
  have rot : ∑ i, j (i+1) = ∑ i,j i := Equiv.sum_comp (Equiv.addRight 1) j
  rw [rot] at sum
  simp at sum
  omega

lemma degree_sum {n m : ℕ} [NeZero m] (F : Finset (Fin n × Fin n × Fin n))
    (c : ZMod m → Fin n) (d : ZMod m → ℕ)
    (turn : ∑ i,d i = 6) (euler : #F + m + 2 = 2*n)
    (diff : ∀ t ∈ F, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) :
    ∑ v, (#{t∈F | v=t.1 ∨ v=t.2.1 ∨ v=t.2.2} +
      ∑ i with c (i+1)=v,(3+d i)) = 6*n := by
  rw [sum_add_distrib]
  have f : (∑ v, #{t∈F | v=t.1 ∨ v=t.2.1 ∨ v=t.2.2}) = #F*3 := by
    simp_rw [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    have pts (t : Fin n × Fin n × Fin n) (ht : t ∈ F) :
        ∑ v, (if v=t.1 ∨ v=t.2.1 ∨ v=t.2.2 then 1 else 0) = 3 := by
      obtain ⟨ha,hb,hc⟩ := diff t ht
      rw [← sum_filter]
      have hset : univ.filter (fun v => v=t.1 ∨ v=t.2.1 ∨ v=t.2.2) = ({t.1,t.2.1,t.2.2} : Finset _) := by
        ext; simp
      rw [hset]
      simp [ha,hb,hc]
    rw [sum_congr rfl pts]
    simp
  have g : (∑ v, ∑ i with c (i+1)=v,(3+d i)) = m*3+6 := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp [sum_add_distrib,turn,ZMod.card]
  omega


theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro low nine eight seven config cert
  obtain ⟨k,n,s,inst,q,c,r,o,u,F,hlt,h⟩ := config
  let j (i : ZMod (s*k)) := if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
  let d (i : ZMod (s*k)) := (j (i+1)+6-j i)%6
  let w (v : Fin n) := #{t∈F | v=t.1 ∨ v=t.2.1 ∨ v=t.2.2} +
    ∑ i with c (i+1)=v,(3+d i)
  have ⟨hk,hs,_,_,_,_,_,_,tri,_,_,_,euler⟩ := h
  have turn : ∑ i, d i = 6 := boundary hk (hs.imp And.left And.left) j (fun _ => rfl)
  have diff : ∀ t ∈ F, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨p,z,orient,_⟩ := tri t ht
    refine ⟨p.ne,z.ne,?_⟩
    intro eq
    rw [eq] at orient
    simp [Complex.mul_im] at orient
    linarith
  have bal : ∑ v, w v = 6*n := degree_sum F c d turn euler diff

  change ∑ v,(w v-6) = 3 at hlt
  have lo : ∀v,4≤w v := low k n s inst q c r o u F h
  have rng (v : Fin n) : 4 ≤ w v ∧ w v ≤ 9 := by
    have hi := single_le_sum (f := fun v => w v-6) (fun i _ => Nat.zero_le _) (mem_univ v)
    exact ⟨lo v,by omega⟩
  let a (i : ℕ) := #{v|w v=i}
  have neg : ∑ v,(6-w v) = ∑ v,(w v-6) := by
    have eq : ∑ v, ((6-w v)+w v) = ∑ v, ((w v-6)+6) :=
      sum_congr rfl fun i _ => by omega
    simp [sum_add_distrib,bal] at eq
    omega
  have p : ∑ v,(w v-6) = a 7 + 2*a 8 + 3*a 9 := by
    unfold a
    simp_rw [card_eq_sum_ones,sum_filter,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := rng i
    split_ifs <;> omega
  have qn : ∑ v,(6-w v) = a 5 + 2*a 4 := by
    unfold a
    simp_rw [card_eq_sum_ones,sum_filter,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := rng i
    split_ifs <;> omega

  have alt : a 4=1∧a 5=1∨a 4=0∧a 5=3 := by omega
  have pos : (a 9=1∧a 8=0∧a 7=0) ∨ (a 9=0∧a 8=1∧a 7=1) ∨ (a 9=0∧a 8=0∧a 7=3) := by omega
  rcases pos with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · exact nine ⟨k,n,s,inst,q,c,r,o,u,F,x,y,z,alt,rng,h⟩ cert
  · exact eight ⟨k,n,s,inst,q,c,r,o,u,F,x,y,z,alt,rng,h⟩ cert
  · exact seven ⟨k,n,s,inst,q,c,r,o,u,F,x,y,z,alt,rng,h⟩ cert
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
