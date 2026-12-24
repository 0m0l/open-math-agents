import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1
import Mathlib

/-!
# Separate the global disk budget from the six-vertex obstruction

Adapted from drdedge's Claude Code formalization of Wang, Yue and Zeng
(arXiv:2612.21789v1, withdrawn), including the plane geometry credited to
open-math-agents PR #269695. Decomposition by Codex (gpt-6).
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1
open Finset Real

/-- Half weights on the positive defects give the sharp integral cutoff. -/
def H1 : Prop :=
 ∀ (V : Type) (C : Finset V) (δ : V → ℤ),
   (∀ a : V → ℝ, (∀ v, 0 ≤ a v ∧ a v ≤ 1/2) →
      60 * ∑ v ∈ C, a v * (δ v : ℝ) < 200) → (∑ v ∈ C, max (δ v) 0) ≤ 6

/-- Transfer a high-excess tiling to its weighted finite core. -/
def H2 : Prop :=
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D:=fun x y z:ℂ=> (star (y-x)*(z-x)).im
 let T:=fun t:Fin n×Fin n×Fin n=>{p | 0<  D (q t.1) (q t.2.1) p∧0<  D (q t.2.1) (q t.2.2) p∧
  0<  D (q t.2.2) (q t.1) p}
 let j:=fun i:ZMod (s*k)=> if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e:=fun i=> r*Complex.exp (Real.pi/3*Complex.I)^j i
 let N:=fun x y=> #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M:=fun x y=> #{i|x=c i∧y=c (i+1)}
 let h:=fun i x=> (star (e i)*(x-q (c i))).re
 let l:=fun i=> h i (q (c (i+1)))
 let w:=fun v=> #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 (6< ∑ v,(w v-6)∧
 3≤ k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤ dist (q x) (q y))∧
 (∀ i,let d:=fun x=> D (o i) (o i+e i) (q x)
  0≤ u i∧u i< 1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0< l i∧dist (q (c i)) (q (c (i+1)))< √3∧∀ x,0≤ d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤ 0∨l i≤ h i (q x)∨0<  D (q (c i)) (q (c (i+1))) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)< 2*n∧
 (∀ t∈F,t.1< t.2.1∧t.1< t.2.2∧0<  D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R< 1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤ dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤ 1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧ #F+s*k+2=2*n)→
 ∃ (V : Type) (C : Finset V) (δ : V → ℤ),
   (6 < ∑ v ∈ C, max (δ v) 0) ∧ (∀ a : V → ℝ, (∀ v, 0 ≤ a v ∧ a v ≤ 1/2) →
      60 * ∑ v ∈ C, a v * (δ v : ℝ) < 200)

/-- Only the equality case needs a forbidden six-vertex graph. -/
def H3 : Prop :=
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D:=fun x y z:ℂ=> (star (y-x)*(z-x)).im
 let T:=fun t:Fin n×Fin n×Fin n=>{p | 0<  D (q t.1) (q t.2.1) p∧0<  D (q t.2.1) (q t.2.2) p∧
  0<  D (q t.2.2) (q t.1) p}
 let j:=fun i:ZMod (s*k)=> if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e:=fun i=> r*Complex.exp (Real.pi/3*Complex.I)^j i
 let N:=fun x y=> #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M:=fun x y=> #{i|x=c i∧y=c (i+1)}
 let h:=fun i x=> (star (e i)*(x-q (c i))).re
 let l:=fun i=> h i (q (c (i+1)))
 let w:=fun v=> #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=6∧
 3≤ k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤ dist (q x) (q y))∧
 (∀ i,let d:=fun x=> D (o i) (o i+e i) (q x)
  0≤ u i∧u i< 1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0< l i∧dist (q (c i)) (q (c (i+1)))< √3∧∀ x,0≤ d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤ 0∨l i≤ h i (q x)∨0<  D (q (c i)) (q (c (i+1))) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)< 2*n∧
 (∀ t∈F,t.1< t.2.1∧t.1< t.2.2∧0<  D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R< 1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤ dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤ 1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧ #F+s*k+2=2*n)→
 ∃ A:Fin 6→Fin 6→Bool,
 (∀ i j,A i j=A j i)∧(∀ i,A i i=false)∧
 (∀ i j k,A i j→A j k→A k i→False)∧
 (∀ l:List (Fin 6),l.Nodup→4*(l.map fun _=>1).sum≤12+(l.map fun i=>l.countP (A i)).sum)∧
 ¬(∃ a b c d e f : Fin 6,[a,b,c,d,e,f].Nodup ∧
  A a b∧A b c∧A c d∧A d e∧A e f∧A f a)

theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1.H2 := by
  intro cut transfer eqCase k n s inst q c r o u F
  dsimp only
  rintro ⟨high,data⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt high) with eq | gt
  · exact eqCase k n s inst q c r o u F ⟨eq.symm,data⟩
  · obtain ⟨V,C,δ,large,budget⟩ := transfer k n s inst q c r o u F ⟨gt,data⟩
    exact False.elim ((not_lt_of_ge (cut V C δ budget)) large)
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1
