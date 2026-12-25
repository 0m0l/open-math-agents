import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Erdős–Oler, one vertex of degree eight and two of degree five

First the penalty joins the point of degree eight to one of the points of degree five.
This edge alone then places four consecutive triangles between the two edges from the
degree-eight point to those of degree five; no length or angle is needed for that.
Last, such a fan is excluded by its lengths and angles.

Mathematical source: drdedge/erdos-oler-lean, following Wang, Yue and Zeng,
arXiv:2612.21789v1 (withdrawn). Prepared with AI assistance (Claude Code).
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
open Real Finset
open Complex (exp I)

def H1 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let a i:=#{v|w v=i};let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;a 8=1∧a 5=2∧#{v|w v≠6}=3∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2;let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180;let B x y z:=100*(√(4*y*z-(y+z-x)^2)/√3-1);∃p:ℝ→ℝ→ℝ,let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a;∀u v z m n e:ℝ,V u v z m n e→|p u m|≤45*min 1 (max (u-2) 0)∧(∀r t f g h,V r t u f g h→m+h≤180→0≤p u m+p u h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W u m i j k+W v n j k i+W z e k i j≤B u v z))→∃x a y,w x=8∧w a=5∧(G x a y∨G a x y)

def H2 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let a i:=#{v|w v=i};let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;a 8=1∧a 5=2∧#{v|w v≠6}=3∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(∃x a y,w x=8∧w a=5∧(G x a y∨G a x y))→∃x a b d e g,w x=8∧w a=5∧w g=5∧a≠g∧#{v|w v≠6}=3∧G x a b∧G x b d∧G x d e∧G x e g

def H3 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(∃x a b d e g,w x=8∧w a=5∧w g=5∧a≠g∧#{v|w v≠6}=3∧G x a b∧G x b d∧G x d e∧G x e g)→¬(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2;let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180;let B x y z:=100*(√(4*y*z-(y+z-x)^2)/√3-1);∃p:ℝ→ℝ→ℝ,let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a;∀u v z m n e:ℝ,V u v z m n e→|p u m|≤45*min 1 (max (u-2) 0)∧(∀r t f g h,V r t u f g h→m+h≤180→0≤p u m+p u h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W u m i j k+W v n j k i+W z e k i j≤B u v z)∧∀b d D:ℝ,((∃x y a,V x y z a b d∧d+e≤180∧D=B x y z-p x a+15*min (x-1) 1)∨b=60∧d=120∧D=110*(√z-1))→5/3*(e-60)+(if min d e>60 then 2/3 else 0)*(b+m-120)+p v n+p u m≤D+B u v z)

theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  rintro edge fan metric ⟨k,n,s,inst,q,c,r,o,u,F,a,b,g,h⟩ cert
  have ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,cover,euler⟩ := h
  have cover' : ∀ v, ∃ x y, (v,x,y)∈F∨(x,y,v)∈F∨(y,v,x)∈F := by
    intro v
    obtain ⟨⟨x,y,z⟩,ht,e⟩ := cover v
    rcases e with rfl|rfl|rfl
    · exact ⟨y,z,Or.inl ht⟩
    · exact ⟨z,x,Or.inr (Or.inr ht)⟩
    · exact ⟨x,y,Or.inr (Or.inl ht)⟩
  have h := And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h8 (And.intro h9 (And.intro h10 (And.intro h11 (And.intro cover' euler)))))))))))
  have weak := cert
  obtain ⟨p,hp⟩ := weak
  have hb := edge k n s q c r o u F ⟨a,b,g,h⟩
    ⟨p,fun u v z m n e t => ⟨(hp u v z m n e t).1,(hp u v z m n e t).2.1,(hp u v z m n e t).2.2.1⟩⟩
  exact metric k n s q c r o u F h (fan k n s q c r o u F ⟨a,b,g,h⟩ hb) cert

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
