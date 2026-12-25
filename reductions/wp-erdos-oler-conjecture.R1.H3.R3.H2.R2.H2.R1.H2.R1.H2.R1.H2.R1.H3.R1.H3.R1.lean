import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Erdős–Oler, excluding a fan with a point of degree eight

The step is divided so that the plane geometry, the triangulation and the penalty
are used apart. First the configuration gives angles for its triangles, a budget for
their areas and links, and an angle sum for every test function that is flat enough
along the walls; no penalty occurs here. Next the triangulation around the fan carries
test functions with given values next to the point of degree eight. Last, the penalty
excludes such a test function; only the finite list of triangles is used.

Mathematical source: drdedge/erdos-oler-lean, following Wang, Yue and Zeng,
arXiv:2612.21789v1 (withdrawn). Prepared with AI assistance (Claude Code).
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
open Real Finset
open Complex (exp I)

def H1 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→let d x y:=dist (q x) (q y);let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2;let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180;let B x y z:=100*(√(4*y*z-(y+z-x)^2)/√3-1);∃(g:Fin n→Fin n→Fin n→ℝ)(H:ℝ),(∀x y z,G x y z→V (d y z^2) (d z x^2) (d x y^2) (g x y z) (g y z x) (g z x y))∧(∀x y z t,G x y z→G y x t→ g z x y+g t y x≤180)∧(∀i,d (c i) (c (i+1))-1≤2*(2-√3)*H)∧∑t∈F,B (d t.1 t.2.1^2) (d t.2.1 t.2.2^2) (d t.2.2 t.1^2)+100*∑i,(d (c i) (c (i+1))-1)+200*(√3-1)*H<200∧∀f:Fin n→ℝ,(∀i,u i≠0→max (f (c i)-f (c (i-1))) 0+max (f (c i)-f (c (i+1))) 0≤7/3)→60*∑v,f v*(w v-6:ℝ)≤∑t∈F,(f t.1*(60-g t.1 t.2.1 t.2.2)+f t.2.1*(60-g t.2.1 t.2.2 t.1)+f t.2.2*(60-g t.2.2 t.1 t.2.1))+140*H

def H2 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(∃x a b d e g,w x=8∧w a=5∧w g=5∧a≠g∧#{v|w v≠6}=3∧G x a b∧G x b d∧G x d e∧G x e g)→∃(X:Fin n)(v:Fin 8→Fin n)(S:Finset (Fin 8)),v.Injective∧S∈[univ,{0,1,2,3},{0,1,2,3,4},{0,1,2,3,7}]∧(∀i∈S,G X (v i) (v (i+1)))∧(∀y z,G X y z→∃i∈S,y=v i∧z=v (i+1))∧∀a:Fin 4→ℝ,(∀i,a i=1∨a i=5/3)→∃f:Fin n→ℝ,let R:Fin 8→ℝ:=![0,a 0,5/3,a 1,0,a 2,5/3,a 3];f X=5/3∧(∀i∈S,f (v i)=R i∧f (v (i+1))=R (i+1)∧∀z,G (v (i+1)) (v i) z→R i+R (i+1)-2*f z≤ if i∈[0,3,4,7] then 1 else 0)∧(∀x y z,x≠X→y≠X→z≠X→G x y z→f x+f y-2*f z≤2∧∀t,t≠X→G y x t→f x+f y-f z-f t≤1)∧(∀i,u i≠0→max (f (c i)-f (c (i-1))) 0+max (f (c i)-f (c (i+1))) 0≤7/3)∧60*∑v,f v*(w v-6:ℝ)=200

def H3 : Prop :=
 ∀(m n:ℕ)[NeZero m](q:Fin n→ℂ)(c:ZMod m→Fin n)(F:Finset (Fin n×Fin n×Fin n))(g:Fin n→Fin n→Fin n→ℝ)(H:ℝ),let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;let d x y:=dist (q x) (q y);let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2;let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180;let B x y z:=100*(√(4*y*z-(y+z-x)^2)/√3-1);(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀x y z,G x y z→V (d y z^2) (d z x^2) (d x y^2) (g x y z) (g y z x) (g z x y))∧(∀x y z t,G x y z→G y x t→ g z x y+g t y x≤180)∧(∀i,1≤d (c i) (c (i+1))∧d (c i) (c (i+1))-1≤2*(2-√3)*H)∧∑t∈F,B (d t.1 t.2.1^2) (d t.2.1 t.2.2^2) (d t.2.2 t.1^2)+100*∑i,(d (c i) (c (i+1))-1)+200*(√3-1)*H<200→(∃(X:Fin n)(v:Fin 8→Fin n)(S:Finset (Fin 8)),v.Injective∧S∈[univ,{0,1,2,3},{0,1,2,3,4},{0,1,2,3,7}]∧(∀i∈S,G X (v i) (v (i+1)))∧(∀y z,G X y z→∃i∈S,y=v i∧z=v (i+1))∧∀a:Fin 4→ℝ,(∀i,a i=1∨a i=5/3)→∃f:Fin n→ℝ,let R:Fin 8→ℝ:=![0,a 0,5/3,a 1,0,a 2,5/3,a 3];f X=5/3∧(∀i∈S,f (v i)=R i∧f (v (i+1))=R (i+1)∧∀z,G (v (i+1)) (v i) z→R i+R (i+1)-2*f z≤ if i∈[0,3,4,7] then 1 else 0)∧(∀x y z,x≠X→y≠X→z≠X→G x y z→f x+f y-2*f z≤2∧∀t,t≠X→G y x t→f x+f y-f z-f t≤1)∧200≤∑t∈F,(f t.1*(60-g t.1 t.2.1 t.2.2)+f t.2.1*(60-g t.2.1 t.2.2 t.1)+f t.2.2*(60-g t.2.2 t.1 t.2.1))+140*H)→¬(∃p:ℝ→ℝ→ℝ,let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a;∀u v z m n e:ℝ,V u v z m n e→|p u m|≤45*min 1 (max (u-2) 0)∧(∀r t f g h,V r t u f g h→m+h≤180→0≤p u m+p u h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W u m i j k+W v n j k i+W z e k i j≤B u v z)∧∀b d D:ℝ,((∃x y a,V x y z a b d∧d+e≤180∧D=B x y z-p x a+15*min (x-1) 1)∨b=60∧d=120∧D=110*(√z-1))→5/3*(e-60)+(if min d e>60 then 2/3 else 0)*(b+m-120)+p v n+p u m≤D+B u v z)

theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro ledger test excl k n s inst q c r o u F D T j e N M h l w G config fan cert
  obtain ⟨g,H,face,pair,link,area,sum⟩ := ledger k n s q c r o u F config
  obtain ⟨X,v,S,inj,shape,star,all,fam⟩ := test k n s q c r o u F config fan
  have edges := config.2.2.2.2.2.2.2.2.2.2.1
  have one : ∀ i, 1 ≤ dist (q (c i)) (q (c (i+1))) := fun i => by
    refine config.2.2.2.2.1 _ _ fun hc => ?_
    have hl := (config.2.2.2.2.2.1 i).2.2.2.2.2.1
    simp only [l, h, ← hc, sub_self, mul_zero, Complex.zero_re, lt_irrefl] at hl
  refine excl (s*k) n q c F g H ⟨edges,face,pair,fun i => ⟨one i,link i⟩,area⟩ ⟨X,v,S,inj,shape,star,all,?_⟩ cert
  intro a ha
  obtain ⟨f,hX,hrim,htri,hwall,hsum⟩ := fam a ha
  exact ⟨f,hX,hrim,htri,hsum ▸ sum f hwall⟩

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
