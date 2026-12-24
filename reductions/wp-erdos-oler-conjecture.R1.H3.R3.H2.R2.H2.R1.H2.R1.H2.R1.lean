import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Erdős–Oler – an intrinsic edge penalty for interior and wall pairs

Adapted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
The original argument follows Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The disk geometry also draws on open-math-agents PR 269695.
Decomposition and adapter proofs by Codex (gpt-6). No new result is claimed.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1
open Real Finset
open Complex (exp I)

/-- The explicit local patch estimate supplies a penalty obeying all disk laws. -/
def H1 : Prop :=
 (let c:=fun t:ℝ=>cos (t*π/180)
 let s:=fun t:ℝ=>sin (t*π/180)
 let L:=fun x y z a:ℝ=>1≤x∧0<a∧x=y+z-2*√(y*z)*c a∧x<4*s a^2
 let V:=fun x y z a b d=>L x y z a∧L y z x b∧L z x y d∧a+b+d=180
 let G:=fun t=>max 0 (115+t-100*(2/√3)*c t)
 let p:=fun x t=>if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let B:=fun x y z:ℝ=>100*(√(4*y*z-(y+z-x)^2)/√3-1)
 ∀ z u v m n e b d D:ℝ,V u v z m n e→
 ((∃x y a,V x y z a b d∧d+e≤180∧D=B x y z-p x a+15*min (x-1) 1)∨b=60∧d=120∧D=110*(√z-1))→
 5/3*(e-60)+(if min d e>60 then 2/3 else 0)*(b+m-120)+p v n+p u m≤D+B u v z) →
 (let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2
 let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180
 let B (x y z:ℝ):=100*(√(4*y*z-(y+z-x)^2)/√3-1)
 ∃p:ℝ→ℝ→ℝ,
 let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a
 ∀u v z m n e:ℝ,V u v z m n e→
 |p u m|≤45*min 1 (max (u-2) 0)∧
 (∀r t f g h,V r t u f g h→m+h≤180→0≤p u m+p u h)∧
 (∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W u m i j k+W v n j k i+W z e k i j≤B u v z)∧
 ∀b d D:ℝ,
 ((∃x y a,V x y z a b d∧d+e≤180∧D=B x y z-p x a+15*min (x-1) 1)∨b=60∧d=120∧D=110*(√z-1))→
 5/3*(e-60)+(if min d e>60 then 2/3 else 0)*(b+m-120)+p v n+p u m≤D+B u v z)

/-- No feasible disk admits a penalty satisfying all four local laws. -/
def H2 : Prop :=
 (∃(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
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
 ∑ v,(w v-6)<3∧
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
 (∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n) →
 ¬ (let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2
 let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180
 let B (x y z:ℝ):=100*(√(4*y*z-(y+z-x)^2)/√3-1)
 ∃p:ℝ→ℝ→ℝ,
 let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a
 ∀u v z m n e:ℝ,V u v z m n e→
 |p u m|≤45*min 1 (max (u-2) 0)∧
 (∀r t f g h,V r t u f g h→m+h≤180→0≤p u m+p u h)∧
 (∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W u m i j k+W v n j k i+W z e k i j≤B u v z)∧
 ∀b d D:ℝ,
 ((∃x y a,V x y z a b d∧d+e≤180∧D=B x y z-p x a+15*min (x-1) 1)∨b=60∧d=120∧D=110*(√z-1))→
 5/3*(e-60)+(if min d e>60 then 2/3 else 0)*(b+m-120)+p v n+p u m≤D+B u v z)

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro transfer obstruction config estimate
  exact obstruction config (transfer estimate)

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1
