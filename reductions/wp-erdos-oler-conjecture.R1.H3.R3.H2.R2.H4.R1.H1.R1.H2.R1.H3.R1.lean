import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1
import Mathlib
/-!
# Double defect at total positive excess four

The positive vertices must form a three-vertex path, and each negative
vertex has degree four or five and is adjacent to that path. This leaves
two geometries according to the position of the degree-eight vertex.

Adapted by Codex (gpt-6) from drdedge's Claude Code-assisted formalization
based on Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn). The underlying
plane geometry is credited to open-math-agents PR #269695.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H3_R1
open Real Finset
/-- A path of positive defects dominates all negative defects. -/
def H1 : Prop :=
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
  0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:= r*Complex.exp (π/3*Complex.I)^j i
 let N x y:= #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:= #{i|x=c i∧y=c (i+1)}
 let Q:=q ∘ c
 let h i x:=(star (e i)*(x-Q i)).re
 let l i:= h i (Q (i+1))
 let w v:= #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=4∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d x:= D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (Q i) (Q (i+1))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (Q i) (Q (i+1)) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (Q i) (Q (i+1))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→(∃ a b d,w a=8∧w b=7∧w d=7∧b≠d)→(∃ x y z a b c i j k:ℝ,
 let r (t:ℝ):=t*π/180
 let L x y z a:=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G t:=max 0 (115+t-100*(2/√3)*cos (r t))
 let p x t:=if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let f x t i j k:=i*(60-t)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x t
 L x y z a∧L y z x b∧L z x y c∧a+b+c=180∧j+k-2*i≤2∧k+i-2*j≤2∧i+j-2*k≤2∧
 f x a i j k+f y b j k i+f z c k i j>100*(√(4*y*z-(y+z-x)^2)/√3-1))∨
 let A x y:=0<N x y+N y x
 ∃ a b d,w a=8∧w b=7∧w d=7∧b≠d∧((A a b∧A a d∧¬A b d)∨(A a b∧A b d∧¬A a d))∧∀ x,w x<6→4≤w x∧(A a x∨w x=5∧(A d x∨A a d∧A b x))

/-- The double defect is the middle vertex of the path. -/
def H2 : Prop :=
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
  0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:= r*Complex.exp (π/3*Complex.I)^j i
 let N x y:= #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:= #{i|x=c i∧y=c (i+1)}
 let Q:=q ∘ c
 let h i x:=(star (e i)*(x-Q i)).re
 let l i:= h i (Q (i+1))
 let w v:= #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=4∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d x:= D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (Q i) (Q (i+1))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (Q i) (Q (i+1)) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (Q i) (Q (i+1))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→(let A x y:=0<N x y+N y x
 ∃ a b d,w a=8∧w b=7∧w d=7∧b≠d∧A a b∧A a d∧¬A b d∧∀ x,w x<6→4≤w x∧(A a x∨w x=5∧(A d x∨A a d∧A b x)))→∃ x y z a b c i j k:ℝ,
 let r (t:ℝ):=t*π/180
 let L x y z a:=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G t:=max 0 (115+t-100*(2/√3)*cos (r t))
 let p x t:=if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let f x t i j k:=i*(60-t)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x t
 L x y z a∧L y z x b∧L z x y c∧a+b+c=180∧j+k-2*i≤2∧k+i-2*j≤2∧i+j-2*k≤2∧
 f x a i j k+f y b j k i+f z c k i j>100*(√(4*y*z-(y+z-x)^2)/√3-1)

/-- The double defect is an endpoint of the path. -/
def H3 : Prop :=
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
  0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:= r*Complex.exp (π/3*Complex.I)^j i
 let N x y:= #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:= #{i|x=c i∧y=c (i+1)}
 let Q:=q ∘ c
 let h i x:=(star (e i)*(x-Q i)).re
 let l i:= h i (Q (i+1))
 let w v:= #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=4∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d x:= D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (Q i) (Q (i+1))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (Q i) (Q (i+1)) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (Q i) (Q (i+1))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→(let A x y:=0<N x y+N y x
 ∃ a b d,w a=8∧w b=7∧w d=7∧b≠d∧A a b∧A b d∧¬A a d∧∀ x,w x<6→4≤w x∧(A a x∨w x=5∧(A d x∨A a d∧A b x)))→∃ x y z a b c i j k:ℝ,
 let r (t:ℝ):=t*π/180
 let L x y z a:=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G t:=max 0 (115+t-100*(2/√3)*cos (r t))
 let p x t:=if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let f x t i j k:=i*(60-t)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x t
 L x y z a∧L y z x b∧L z x y c∧a+b+c=180∧j+k-2*i≤2∧k+i-2*j≤2∧i+j-2*k≤2∧
 f x a i j k+f y b j k i+f z c k i j>100*(√(4*y*z-(y+z-x)^2)/√3-1)

theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1.H3 := by
  intro classify middle endpoint k n s inst q c r o u F D T j e N M h l w data profile
  rcases classify k n s inst q c r o u F data profile with done | shape
  · exact done
  obtain ⟨a,b,d,ha,hb,hd,ne,edges,cov⟩ := shape
  rcases edges with ⟨ab,ad,bd⟩ | ⟨ab,bd,ad⟩
  · exact middle k n s inst q c r o u F data ⟨a,b,d,ha,hb,hd,ne,ab,ad,bd,cov⟩
  · exact endpoint k n s inst q c r o u F data ⟨a,b,d,ha,hb,hd,ne,ab,bd,ad,cov⟩
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H3_R1
