import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# The positive-defect graph in the degree-eight case
Adapted by Codex (gpt-6) from drdedge's Claude Code formalization of Wang,
Yue and Zeng (arXiv:2612.21789v1, withdrawn), with plane geometry from PR 269695.

The high-degree vertices have positive defect one, except possibly a single
vertex of defect two. The latter uses one extra unit of the total excess.
The weighted five-vertex graph cannot be triangle-free under the required density constraints.
The remaining geometric step produces the weighted obstruction, including
the contour exclusions, without having to settle that graph classification.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1
open Finset Real

def H1 : Prop :=
 ¬∃ (x:Fin 5) (A:Fin 5→Fin 5→Bool),
 (∀ i j,A i j=A j i)∧(∀ i,A i i=false)∧
 (∀ i j k,A i j→A j k→A k i→False)∧
 (∀ l:List (Fin 5),l.Nodup→4*(l.map fun j=>if j=x then 2 else 1).sum≤12+(l.map fun j=>l.countP (A j)).sum)

def H2 : Prop :=
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D:=fun x y z:ℂ=> (star (y-x)*(z-x)).im
 let T:=fun t:Fin n×Fin n×Fin n=>{p | 0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
 0<D (q t.2.2) (q t.1) p}
 let j:=fun i:ZMod (s*k)=> if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e:=fun i=> r*Complex.exp (Real.pi/3*Complex.I)^j i
 let N:=fun x y=> #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M:=fun x y=> #{i|x=c i∧y=c (i+1)}
 let h:=fun i x=> (star (e i)*(x-q (c i))).re
 let l:=fun i=> h i (q (c (i+1)))
 let w:=fun v=> #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
 ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=6∧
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
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧ #F+s*k+2=2*n)→
 ∃ (n:ℕ) (x:Fin n) (A:Fin n→Fin n→Bool),(n=5∨n=6)∧
 (∀ i j,A i j=A j i)∧(∀ i,A i i=false)∧
 (∀ i j k,A i j→A j k→A k i→False)∧
 (∀ l:List (Fin n),l.Nodup→4*(l.map fun j=>if j=x∧n=5 then 2 else 1).sum≤12+(l.map fun j=>l.countP (A j)).sum)∧
 (n=6→¬∃ a b c d e f,[a,b,c,d,e,f].Nodup∧A a b∧A b c∧A c d∧A d e∧A e f∧A f a)

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1.H3 := by
  intro heavy geo k n s inst q c r o u F
  dsimp only
  intro h
  obtain ⟨m,x,A,hm,sym,irr,tri,dens,bad⟩ := geo k n s inst q c r o u F h
  rcases hm with rfl|rfl
  · exact False.elim (heavy ⟨x,A,sym,irr,tri,by simpa using dens⟩)
  refine ⟨A,sym,irr,tri,by simpa using dens,?_⟩
  exact bad rfl
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1
