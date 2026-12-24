import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1
import Mathlib
/-!
# Excess four, from the edge budget to exact degree profiles

The unsupported edge count is used only once. At least two positive
edges force at least three positive vertices. Partitioning four units
over this support leaves either 8,7,7 or four sevens.

Adapted by Codex (gpt-6) from drdedge's Claude Code-assisted Erdős–Oler
formalization based on Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The underlying plane geometry is credited to open-math-agents PR #269695.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1
open Finset Real

/-- The edge budget permits precisely two positive degree profiles. -/
def H1 : Prop :=
 ∀ (n : ℕ) (w : Fin n → ℕ),
  (∑ v, (w v - 6)) = 4 →
  4 ≤ #((univ.filter fun x => 6 < w x).offDiag) →
  (∃ a b d,w a=8∧w b=7∧w d=7∧b≠d) ∨ (∃ a b d e,[a,b,d,e].Nodup∧w a=7∧w b=7∧w d=7∧w e=7)

/-- The binary weight estimate forces at least four oriented positive edges. -/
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
 ((∑ v,(w v-6))=4∧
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
 (∃ x y z a b c i j k:ℝ,
 let r:=fun t:ℝ=>t*π/180
 let L:=fun x y z a=>1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G:=fun t=>max 0 (115+t-100*(2/√3)*cos (r t))
 let p:=fun x t=>if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let f:=fun x t i j k=>i*(60-t)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x t
 L x y z a∧L y z x b∧L z x y c∧a+b+c=180∧j+k-2*i≤2∧k+i-2*j≤2∧i+j-2*k≤2∧
 f x a i j k+f y b j k i+f z c k i j>100*(√(4*y*z-(y+z-x)^2)/√3-1))∨4≤#{p∈(univ.filter fun x=>6<w x).offDiag|0<N p.1 p.2+N p.2 p.1}

/-- The configuration with one double defect. -/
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
 ((∑ v,(w v-6))=4∧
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
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→(∃ a b d,w a=8∧w b=7∧w d=7∧b≠d)→
 ∃ x y z a b c i j k:ℝ,
 let r:=fun t:ℝ=>t*π/180
 let L:=fun x y z a=>1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G:=fun t=>max 0 (115+t-100*(2/√3)*cos (r t))
 let p:=fun x t=>if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let f:=fun x t i j k=>i*(60-t)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x t
 L x y z a∧L y z x b∧L z x y c∧a+b+c=180∧j+k-2*i≤2∧k+i-2*j≤2∧i+j-2*k≤2∧
 f x a i j k+f y b j k i+f z c k i j>100*(√(4*y*z-(y+z-x)^2)/√3-1)

/-- The configuration with four simple defects. -/
def H4 : Prop :=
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
 ((∑ v,(w v-6))=4∧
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
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→(∃ a b d e,[a,b,d,e].Nodup∧w a=7∧w b=7∧w d=7∧w e=7)→
 ∃ x y z a b c i j k:ℝ,
 let r:=fun t:ℝ=>t*π/180
 let L:=fun x y z a=>1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G:=fun t=>max 0 (115+t-100*(2/√3)*cos (r t))
 let p:=fun x t=>if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let f:=fun x t i j k=>i*(60-t)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x t
 L x y z a∧L y z x b∧L z x y c∧a+b+c=180∧j+k-2*i≤2∧k+i-2*j≤2∧i+j-2*k≤2∧
 f x a i j k+f y b j k i+f z c k i j>100*(√(4*y*z-(y+z-x)^2)/√3-1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1.H2 := by
  intro classify transfer double singles k n s inst q c r o u F
  intro D T j e N M h l w data
  rcases transfer k n s inst q c r o u F data with done | dense
  · exact done
  rcases classify n w data.1 (dense.trans (card_filter_le _ _)) with eight | seven
  · exact double k n s inst q c r o u F data eight
  · exact singles k n s inst q c r o u F data seven
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1
