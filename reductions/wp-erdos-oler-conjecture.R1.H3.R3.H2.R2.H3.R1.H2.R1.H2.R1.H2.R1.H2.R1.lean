import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
/-!
# One point of degree nine: which negative points go with it

From drdedge/erdos-oler-lean (Claude Code), following Wang, Yue and Zeng,
arXiv:2612.21789v1 (withdrawn), with plane geometry from PR 269695.
Claude Code (claude-opus-5-6) split the parent into its two degree profiles.
With one point of degree four and one of degree five the glued surface cannot
exist at all, so that part is stated without the penalty certificate.
With three points of degree five, the certificate forces each of them to be
joined to the point of degree nine. Once they are all joined to it the glued
surface again cannot exist, so the last part is stated without the certificate.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Real Finset
open Complex (exp I)
def H1 : Prop :=
 ¬(∃(k n s:ℕ)(_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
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
 a 9=1∧a 8=0∧a 7=0∧a 4=1∧a 5=1∧(∀v,4≤w v∧w v≤9)∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)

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
 a 9=1∧a 8=0∧a 7=0∧a 4=0∧a 5=3∧(∀v,4≤w v∧w v≤9)∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n∧∃x y,w x=9∧w y=5∧N x y+N y x=0)→¬(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2
 let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180
 let B (x y z:ℝ):=100*(√(4*y*z-(y+z-x)^2)/√3-1)
 ∃p:ℝ→ℝ→ℝ,
 let E x a r:=∃u v m n h,V u v x m n h∧a+h≤180∧r=4/3*(h-60)+p u m+p v n-B u v x
 let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a
 ∀x y z a b d:ℝ,V x y z a b d→
 |p x a|≤45*min 1 (max (x-2) 0)∧(∀u v m n h,V u v x m n h→a+h≤180→0≤p x a+p x h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W x a i j k+W y b j k i+W z d k i j≤B x y z)∧∀h i j:ℝ,E x a h→E y b i→E z d j→h+i+j≤B x y z+40)

def H3 : Prop :=
 ¬(∃(k n s:ℕ)(_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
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
 a 9=1∧a 8=0∧a 7=0∧a 4=0∧a 5=3∧(∀v,4≤w v∧w v≤9)∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n∧∀x y,w x=9→w y=5→N x y+N y x≠0)

theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro mixed near star ⟨k,n,s,inst,q,c,r,o,u,F,x,y,z,alt,h⟩ cert
  rcases alt with ⟨a,b⟩|⟨a,b⟩
  · exact mixed ⟨k,n,s,inst,q,c,r,o,u,F,x,y,z,a,b,h⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := h
    exact star ⟨k,n,s,inst,q,c,r,o,u,F,x,y,z,a,b,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,
      fun v t hv ht no => near ⟨k,n,s,inst,q,c,r,o,u,F,x,y,z,a,b,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,v,t,hv,ht,no⟩ cert⟩
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
