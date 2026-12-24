import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# A local angle and area test for the disk budget

Adapted by Codex (gpt-6) from drdedge's Claude Code formalization of Wang,
Yue and Zeng (arXiv:2612.21789v1, withdrawn), with plane geometry from
open-math-agents PR #269695. Angles are in degrees, x is squared length.
The permutation f cycles the three corners of each face. The involution r
pairs interior edges and fixes boundary edges.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1
open Finset Real

/-- Summing the positive angle deficits costs at most the area surplus
and the indicated boundary penalties. -/
def H1 : Prop :=
 ∀ (m:ℕ) (f r:Fin m→Fin m) (x a:Fin m→ℝ),
 let B:=fun i=>√(4*x (f i)*x (f (f i))-(x (f i)+x (f (f i))-x i)^2)/√3
 (∀ i,let j:=f i; let k:=f j; f k=i∧r (r i)=i∧x (r i)=x i∧(r i=i∨a i+a (r i)≤180)∧
      a i+a j+a k=180∧1≤x i∧0<a i∧x i=x j+x k-2*√(x j*x k)*cos (a i*π/180)∧x i<4*sin (a i*π/180)^2)→
 ∑ i,(max (60-a i) 0/2-100*(B i-1)/3-if r i=i then 45*min 1 (max (x i-2) 0) else 0) ≤ 0

/-- Transfer a high-excess configuration to its finite array of corners. -/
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
 ∃ (m:ℕ) (f r:Fin m→Fin m) (x a:Fin m→ℝ),
 let B:=fun i=>√(4*x (f i)*x (f (f i))-(x (f i)+x (f (f i))-x i)^2)/√3
 (∀ i,let j:=f i; let k:=f j; f k=i∧r (r i)=i∧x (r i)=x i∧(r i=i∨a i+a (r i)≤180)∧
      a i+a j+a k=180∧1≤x i∧0<a i∧x i=x j+x k-2*√(x j*x k)*cos (a i*π/180)∧x i<4*sin (a i*π/180)^2)∧
 30*((∑ v,(w v-6):ℕ):ℝ)<200+∑ i,(max (60-a i) 0/2-100*(B i-1)/3-if r i=i then 45*min 1 (max (x i-2) 0) else 0)

lemma finiteCore {n : ℕ} (e : Fin n → ℕ) (high : 6 < ∑ v, e v)
    (low : 30*((∑ v, e v : ℕ):ℝ) < 200) :
    ∃ (V : Type) (C : Finset V) (δ : V → ℤ), (6 < ∑ v ∈ C, max (δ v) 0) ∧
    (∀ a : V → ℝ, (∀ v, 0 ≤ a v ∧ a v ≤ 1/2) →
      60 * ∑ v ∈ C, a v * (δ v : ℝ) < 200) := by
  refine ⟨Fin n,univ,fun v => (e v : ℤ),?_,?_⟩
  · simp only [max_eq_left (Int.natCast_nonneg _)]
    exact_mod_cast high
  · intro a ha
    push_cast at low ⊢
    rw [mul_sum] at low ⊢
    refine lt_of_le_of_lt (sum_le_sum ?_) low
    intro v _
    nlinarith [mul_le_mul_of_nonneg_right (ha v).2 (Nat.cast_nonneg (α := ℝ) (e v))]

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1.H2 := by
  intro estimate transfer k n s inst q c r o u F
  dsimp only
  rintro ⟨high,data⟩
  obtain ⟨m,f,g,x,a,h,score⟩ := transfer k n s inst q c r o u F ⟨high,data⟩
  have nonpos := estimate m f g x a h
  exact finiteCore _ high (lt_of_lt_of_le score (add_le_of_nonpos_right nonpos))
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1
