import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1
import Mathlib
/-!
# The binary face envelope and the positive graph

A face has eight possible binary markings. The empty and full markings have
the same contribution. Each of the three vertices determines two other
contributions, according to whether it is the unique marked or unmarked
vertex. Maximizing these seven expressions eliminates the choice of weights
from the local estimate. Transfer gives a graph on all positive vertices,
before removing the isolated vertex.

Adapted by Codex (gpt-6) from drdedge's Claude Code-assisted Erdős–Oler
formalization based on Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The underlying plane geometry is credited to open-math-agents PR #269695.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1
open Real Finset
/-- The largest possible face contribution over the eight binary markings. -/
def H1 : Prop :=
 ∀ x y z a b c:ℝ,
 let r:=fun t:ℝ=>t*π/180
 let L:=fun x y z a=>1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G:=fun t=>max 0 (115+t-100*(2/√3)*cos (r t))
 let p:=fun x t=>if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let h:=fun x:ℝ=>15*min (x-1) 1
 let s:=h x+h y+h z
 let m:=fun x t=>max (60-t+h x) (t-60+s-2*h x)
 L x y z a→L y z x b→L z x y c→a+b+c=180→
 max s (max (m x a) (max (m y b) (m z c)))+p x a+p y b+p z c≤100*(√(4*y*z-(y+z-x)^2)/√3-1)

/-- The envelope forces a global triangle-free graph of at least four edges. -/
def H2 : Prop :=
 (∀ x y z a b c:ℝ,
 let r (t:ℝ):=t*π/180
 let L x y z a:=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G t:=max 0 (115+t-100*(2/√3)*cos (r t))
 let p x t:=if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let h (x:ℝ):=15*min (x-1) 1
 let s:=h x+h y+h z
 let m x t:=max (60-t+h x) (t-60+s-2*h x)
 L x y z a→L y z x b→L z x y c→a+b+c=180→
 max s (max (m x a) (max (m y b) (m z c)))+p x a+p y b+p z c≤100*(√(4*y*z-(y+z-x)^2)/√3-1))→
 ∀(k n s:ℕ)(_:NeZero (s*k))(q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)
 (o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:=r*Complex.exp (π/3*Complex.I)^j i
 let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:=#{i|x=c i∧y=c (i+1)}
 let Q:=q∘c
 let h i x:=(star (e i)*(x-Q i)).re
 let l i:=h i (Q (i+1))
 let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=5∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (Q i) (Q (i+1))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (Q i) (Q (i+1)) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (Q i) (Q (i+1))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→
 let S:=univ.filter fun x=>6<w x
 let A x y:=0<N x y+N y x
 8≤#{p∈S ×ˢ S|A p.1 p.2}∧∀ x∈S,∀ y∈S,∀ z∈S,A x y→A y z→¬A z x

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1.H2 := by
  intro envelope transfer k n s inst q c r o u F D T j e N M h l w
  rintro ⟨ex,_,data⟩
  right
  intro v hv iso S A
  obtain ⟨dense,free⟩ := transfer envelope k n s inst q c r o u F ⟨ex,data⟩
  constructor
  · intro x hx y hy z hz
    exact free x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
  · refine dense.trans (card_le_card ?_)
    rintro ⟨x,y⟩ hh
    obtain ⟨hh,hxy⟩ := mem_filter.mp hh
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    change 0 < N x y + N y x at hxy
    have xhi : 6 < w x := (mem_filter.mp hx).2
    have yhi : 6 < w y := (mem_filter.mp hy).2
    have xv : x ≠ v := fun h => by subst x; exact (Nat.ne_of_gt hxy) (iso y yhi)
    have yv : y ≠ v := fun h => by subst y; exact (Nat.ne_of_gt hxy) ((Nat.add_comm _ _).trans (iso x xhi))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨xv,hx⟩,mem_erase.mpr ⟨yv,hy⟩⟩,hxy⟩
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1
