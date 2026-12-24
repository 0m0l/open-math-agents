import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1
import Mathlib
/-!
# The positive four-cycle forced by an isolated degree excess

The remaining four units of excess can occupy at most four vertices.
The binary weight inequality forces at least eight oriented adjacencies
there. A triangle-free graph can achieve this only with a four-cycle.

Adapted by Codex (gpt-6) from drdedge's Claude Code-assisted Erdős–Oler
formalization based on Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The underlying plane geometry is credited to open-math-agents PR #269695.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1
open Finset Real

/-- Sharp triangle-free threshold on a set of at most four vertices. -/
def H1 : Prop :=
 ∀ (V : Type) [DecidableEq V] (S : Finset V) (A : V → V → ℕ),
  #S ≤ 4 → (∀ x y, A x y = A y x) →
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 < A x y → 0 < A y z → 0 < A z x → False) →
  8 ≤ #{p ∈ S ×ˢ S | 0 < A p.1 p.2} →
  ∃ a b c d, [a,b,c,d].Nodup ∧ S = {a,b,c,d} ∧
    0 < A a b ∧ 0 < A b c ∧ 0 < A c d ∧ 0 < A d a

/-- Transfer the disk budget to the positive vertices away from the isolated one. -/
def H2 : Prop :=
 ∀ (k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D:=fun x y z:ℂ=> (star (y-x)*(z-x)).im
 let T:=fun t:Fin n×Fin n×Fin n=>{p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
  0<D (q t.2.2) (q t.1) p}
 let j:=fun i:ZMod (s*k)=> if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e:=fun i=> r*Complex.exp (Real.pi/3*Complex.I)^j i
 let N:=fun x y=> #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M:=fun x y=> #{i|x=c i∧y=c (i+1)}
 let h:=fun i x=> (star (e i)*(x-q (c i))).re
 let l:=fun i=> h i (q (c (i+1)))
 let w:=fun v=> #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=5∧(∃ v,6<w v∧∀ x,6<w x→N v x+N x v=0)∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d:=fun x=> D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→
 (∃ x a b : ℝ,
 let r:=fun t:ℝ=>t*π/180
 let G:=fun t=>max 0 (115+t-100*(2/√3)*cos (r t))
 let p:=fun t=>if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let L:=fun t=>90<t→2+2*sin (r (t-90))≤x
 a+b≤180∧a≤120∧b≤120∧L a∧L b∧p a+p b<0)∨
 ∀ v,6<w v→(∀ x,6<w x→N v x+N x v=0)→
 let S:=(univ.filter fun x=>6<w x).erase v
 let A:=fun x y=>N x y+N y x
 (∀ x∈S,∀ y∈S,∀ z∈S,0<A x y→0<A y z→0<A z x→False)∧8≤#{p∈S ×ˢ S|0<A p.1 p.2}

/-- The remaining geometric obstruction is an isolated point and a four-cycle. -/
def H3 : Prop :=
 ∀ (k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D:=fun x y z:ℂ=> (star (y-x)*(z-x)).im
 let T:=fun t:Fin n×Fin n×Fin n=>{p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
  0<D (q t.2.2) (q t.1) p}
 let j:=fun i:ZMod (s*k)=> if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e:=fun i=> r*Complex.exp (Real.pi/3*Complex.I)^j i
 let N:=fun x y=> #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M:=fun x y=> #{i|x=c i∧y=c (i+1)}
 let h:=fun i x=> (star (e i)*(x-q (c i))).re
 let l:=fun i=> h i (q (c (i+1)))
 let w:=fun v=> #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=5∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d:=fun x=> D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→
 (∃ v a b c d,[a,b,c,d].Nodup∧6<w v∧(∀ x,6<w x→N v x+N x v=0)∧
 (univ.filter fun x=>6<w x).erase v={a,b,c,d}∧
 0<N a b+N b a∧0<N b c+N c b∧0<N c d+N d c∧0<N d a+N a d)→
 ∃ x a b : ℝ,
 let r:=fun t:ℝ=>t*π/180
 let G:=fun t=>max 0 (115+t-100*(2/√3)*cos (r t))
 let p:=fun t=>if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let L:=fun t=>90<t→2+2*sin (r (t-90))≤x
 a+b≤180∧a≤120∧b≤120∧L a∧L b∧p a+p b<0

theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1.H2 := by
  intro extremal transfer exclude k n s inst q c r o u F
  intro D T j e N M h l w data
  rcases transfer k n s inst q c r o u F data with done | edges
  · exact done
  obtain ⟨hs, ⟨v,hv,iso⟩,rest⟩ := data
  let P := univ.filter fun x => 6 < w x
  have mem : v ∈ P := mem_filter.mpr ⟨mem_univ _,hv⟩
  have bound : #P ≤ 5 := by
    calc
      #P = ∑ _x ∈ P, 1 := by simp
      _ ≤ ∑ x ∈ P, (w x - 6) := sum_le_sum fun x hx => by have : 6 < w x := (mem_filter.mp hx).2; omega
      _ ≤ ∑ x, (w x - 6) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 5 := hs
  have small : #(P.erase v) ≤ 4 := by rw [card_erase_of_mem mem]; omega
  obtain ⟨free,dense⟩ := edges v hv iso
  obtain ⟨a,b,d,g,cycle⟩ := extremal _ (P.erase v) (fun x y => N x y + N y x)
    small (fun x y => Nat.add_comm _ _) free dense
  exact exclude k n s inst q c r o u F ⟨hs,rest⟩ ⟨v,a,b,d,g,cycle.1,hv,iso,cycle.2⟩
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1
