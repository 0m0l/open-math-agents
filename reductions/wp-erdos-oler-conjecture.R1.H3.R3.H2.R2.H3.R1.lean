import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2
import Mathlib

/-!
# Erdős–Oler – separate the central estimate from the disk argument

Adapted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
The mathematical source is Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The disk setup incorporates work from open-math-agents PR #269695.
Split prepared by Codex (gpt-6). No new result is claimed.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1

open Finset OMA.S_wp_erdos_oler_conjecture Real

/-- The real-variable estimate used in the vacancy argument. -/
def H1 : Prop :=
  let s := fun t : ℝ => Real.sin (t * Real.pi / 180)
  let c := fun t : ℝ => Real.cos (t * Real.pi / 180) / s t
  let f := fun a x : ℝ =>
    let t := min 120 (min (180-a) (2*(Real.arcsin (Real.sqrt x/2)*180/Real.pi)))
    4/3*(t-60)-100*(2/Real.sqrt 3*s t-1)
  ∀ a b d x y z : ℝ, a+b+d = 180 → a ∈ Set.Icc 30 120 → b ∈ Set.Icc 30 120 →
    d ∈ Set.Icc 30 120 → x ∈ Set.Icc 1 (4*s a^2) → y ∈ Set.Icc 1 (4*s b^2) →
    z ∈ Set.Icc 1 (4*s d^2) →
    f a x+f b y+f d z ≤ 100*(1/Real.sqrt 3*(x*c a+y*c b+z*c d)-1)+40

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
 ∑ v,(w v-6)=3∧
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
 ¬ (let s:=fun t:ℝ=>sin (t*π/180)
  let c:=fun t:ℝ=>cos (t*π/180)/s t
  let f:=fun a x:ℝ=>
    let t:=min 120 (min (180-a) (2*(arcsin (√x/2)*180/π)))
    4/3*(t-60)-100*(2/√3*s t-1)
  ∀ a b d x y z:ℝ,a+b+d=180→a∈Set.Icc 30 120→b∈Set.Icc 30 120→
    d∈Set.Icc 30 120→x∈Set.Icc 1 (4*s a^2)→y∈Set.Icc 1 (4*s b^2)→
    z∈Set.Icc 1 (4*s d^2)→
    f a x+f b y+f d z≤100*(1/√3*(x*c a+y*c b+z*c d)-1)+40)

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2.H3 := by
  intro bound obstruction config
  exact obstruction config bound

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1
