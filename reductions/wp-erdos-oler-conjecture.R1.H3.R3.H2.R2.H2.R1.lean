import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2
import Mathlib

/-!
# Erdős–Oler – separate the quad estimate from the disk argument

Adapted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
The mathematical source is Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The disk setup incorporates work from open-math-agents PR #269695.
Split prepared by Codex (gpt-6). No new result is claimed.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1

open Finset OMA.S_wp_erdos_oler_conjecture Real

/-- The real-variable estimate used in the vacancy argument. -/
def H1 : Prop :=
  let c := fun t : ℝ => Real.cos (t * Real.pi / 180)
  let s := fun t : ℝ => Real.sin (t * Real.pi / 180)
  let V := fun x y z a b d : ℝ =>
    1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧ a+b+d = 180 ∧
    x = y+z-2*Real.sqrt (y*z)*c a ∧ y = z+x-2*Real.sqrt (z*x)*c b ∧
    z = x+y-2*Real.sqrt (x*y)*c d ∧ x < 4*s a^2 ∧ y < 4*s b^2 ∧ z < 4*s d^2
  let g := fun t : ℝ => max 0 (115+t-100*(2/Real.sqrt 3)*c t)
  let p := fun x t : ℝ => if t > 90 then -g (t-90) else
    g (min (90-t) (Real.arcsin (min 1 (max (x-2) 0)/2)*180/Real.pi))
  let B := fun x y z : ℝ => Real.sqrt (4*y*z-(y+z-x)^2)/Real.sqrt 3
  ∀ x y z a b d u v m n e : ℝ, V x y z a b d → V u v z m n e → d+e ≤ 180 →
    5/3*(e-60)+(if min d e > 60 then 2/3 else 0)*(b+m-120)+p x a-15*min (x-1) 1+
      p v n+p u m ≤ 100*((B x y z-1)+(B u v z-1))

/-- A configuration in the forbidden excess range would violate that estimate. -/
def H2 : Prop :=
 (∃(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D:=fun x y z:ℂ=>(star (y-x)*(z-x)).im
 let T:=fun t:Fin n×Fin n×Fin n=>{p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
  0<D (q t.2.2) (q t.1) p}
 let j:=fun i:ZMod (s*k)=>if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e:=fun i=>r*Complex.exp (π/3*Complex.I)^j i
 let N:=fun x y=>#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M:=fun x y=>#{i|x=c i∧y=c (i+1)}
 let h:=fun i x=>(star (e i)*(x-q (c i))).re
 let l:=fun i=>h i (q (c (i+1)))
 let w:=fun v=>#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ∑ v,(w v-6)<3∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀x y,x≠y→1≤dist (q x) (q y))∧
 (∀i,let d:=fun x=>D (o i) (o i+e i) (q x)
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
 ¬ (let c:=fun t:ℝ=>cos (t*π/180)
  let s:=fun t:ℝ=>sin (t*π/180)
  let L:=fun x y z a:ℝ=>1≤x∧0<a∧x=y+z-2*√(y*z)*c a∧x<4*s a^2
  let V:=fun x y z a b d=>L x y z a∧L y z x b∧L z x y d∧a+b+d=180
  let g:=fun t:ℝ=>max 0 (115+t-100*(2/√3)*c t)
  let p:=fun x t:ℝ=>if t>90 then -g (t-90) else
    g (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
  let B:=fun x y z:ℝ=>√(4*y*z-(y+z-x)^2)/√3
  ∀ x y z a b d u v m n e:ℝ,V x y z a b d→V u v z m n e→d+e≤180→
    5/3*(e-60)+(if min d e>60 then 2/3 else 0)*(b+m-120)+p x a-15*min (x-1) 1+
      p v n+p u m≤100*((B x y z-1)+(B u v z-1)))

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2.H2 := by
  intro bound obstruction config
  exact obstruction config (by
    intro C S L V G P B0 x y z a b d u v m n e A B h
    rcases A with ⟨⟨hx,ha,hxa,hxs⟩,⟨hy,hb,hyb,hys⟩,⟨hz,hd,hzd,hzs⟩,hs⟩
    rcases B with ⟨⟨hu,hm,hum,hus⟩,⟨hv,hn,hvn,hvs⟩,⟨_,he,hze,hzs'⟩,hs'⟩
    exact bound x y z a b d u v m n e
      ⟨hx,hy,hz,ha,hb,hd,hs,hxa,hyb,hzd,hxs,hys,hzs⟩
      ⟨hu,hv,hz,hm,hn,he,hs',hum,hvn,hze,hus,hvs,hzs'⟩ h)

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1
