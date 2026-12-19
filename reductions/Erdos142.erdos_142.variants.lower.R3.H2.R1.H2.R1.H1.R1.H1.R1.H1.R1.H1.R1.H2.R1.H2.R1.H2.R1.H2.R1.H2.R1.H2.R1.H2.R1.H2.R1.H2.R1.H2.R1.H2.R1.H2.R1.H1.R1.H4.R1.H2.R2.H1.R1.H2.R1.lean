import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical



def H1 : Prop :=
let A (n:ℕ+) (s:ℕ) (y:ℝ) (g:ZMod n→ℂ):=∃ (d:ℕ) (w:Fin d→ℕ) (P:(i:Fin d)→MvPolynomial (Unit⊕Fin i) ℝ)
(b:(Fin d→ℝ)→ℝ) (L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 s)∧
(∀ i,P i∈restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j=>w (j.castLE i.isLt.le))) m≤ w i})∧
(∀ z,b z∈Icc 0 1)∧(∀ z,b z≠0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧d+log (2+L)≤ y∧
∀ u,g u=((∑' z:Fin d→ℤ,b (fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(u.val:ℝ)) (fun j=>(z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
let V (s:ℕ) (c:Prop) (q:ℕ→Prop):=∃ k:ℕ,2≤ k∧∀ (n:ℕ+),q n→∀ p:ℝ,2≤ p→∀ f:ZMod n→ℂ,(∀ x,‖f x‖≤1)→
let d:=s+1
let m:=𝔼 h:Fin d→ZMod n,𝔼 x,∏ v:Fin d→Bool,
let z:=f (x+∑ i,if v i then h i else 0)
if (∑ i,if v i then 1 else 0:ℕ)%2=0 then z else star z
let y:=(p+k)^k
(c→exp y≤(n:ℝ))→exp (-p)^(2^d:ℕ)≤ m.re→∃ g,A n s y g∧exp (-y)≤‖𝔼 x,f x*star (g x)‖
(∀ (n:ℕ+) (r:ℕ) (f:(Fin r→ℤ)→+ZMod n) (R:Fin r→ℕ),
let w i:=(R i:ℤ)
let D:=Finset.Icc (-w) w
InjOn f D→∃ b:Basis (Fin r) ℤ f.toIntLinearMap.ker,∀ i j,
|((b i).1 j:ℝ)|≤ r*(2:ℝ)^(r*(r-1)/2+r)/(#D/(n:ℝ))*(R j+1))→
(∃ k:ℕ,2≤ k∧∀ (n:ℕ+),Nat.Prime n→∀ p:ℝ,0≤ p→∀ f:ZMod n→ℂ,(∀ x,‖f x‖≤1)→exp ((p+k)^k)≤(n:ℝ)→
let F:=fun (u v x:ZMod n)=>f x*star (f (x+u))*star (f (x+v))*f (x+u+v)
∀ (K:Finset (ZMod n×ZMod n)) (ξ:ZMod n→ZMod n→ZMod n),exp (-p)*(n:ℝ)^2≤#K→(∀ a b,ξ a b=ξ b a)→
(∀ h∈K,exp (-p)≤‖𝔼 x,F h.1 h.2 x*star (AddChar.zmodAddEquiv (ξ h.1 h.2) x)‖)→
let y:=(p+k)^k
∃ (r:ℕ) (R:Fin r→ℕ) (e:(Fin r→ℤ)→+ZMod n) (a c:ZMod n) (V:Fin r→ℝ) (P Q:Fin r→Fin r→ℝ)
(T:Fin r→Fin r→Fin r→ℝ) (Z:Finset ((Fin r→ℤ)×(Fin r→ℤ))) (χ:(Fin r→ℤ)×(Fin r→ℤ)→AddChar (ZMod n) ℂ) (η:ℝ),
let B:=Fintype.piFinset fun i=>Finset.Icc (-(R i:ℤ)) (R i)
Set.InjOn e B∧(r:ℝ)≤ y∧Z⊆B×ˢB∧exp (-y)*(B.card:ℝ)^2≤ Z.card∧exp (-y)*(n:ℝ)≤ B.card∧exp (-y)≤η/2∧
(∀ z∈Z,∀ o,∀ w∈B,‖χ z (o+e w)-χ z o*Complex.exp (2*π*Complex.I*((∑ k,(w k:ℝ)*(V k+∑ i,(z.1 i:ℝ)*P i k+
∑ j,(z.2 j:ℝ)*Q j k+∑ i,∑ j,(z.1 i:ℝ)*(z.2 j:ℝ)*T i j k):ℝ):ℂ))‖≤η/2)∧
(∀ z∈Z,η≤‖𝔼 x,F (a+e z.1) (c+e z.2) x*star (χ z x)‖))→
V 2 False (fun _=>True)→V 3 True Nat.Prime

def H2 : Prop :=
∃ k:ℕ,2≤ k∧∀ (n:ℕ+),Nat.Prime n→∀ p:ℝ,0≤ p→∀ f:ZMod n→ℂ,(∀ x,‖f x‖≤1)→exp ((p+k)^k)≤(n:ℝ)→
let F:=fun (u v x:ZMod n)=>f x*star (f (x+u))*star (f (x+v))*f (x+u+v)
∀ (K:Finset (ZMod n×ZMod n)) (ξ:ZMod n→ZMod n→ZMod n),exp (-p)*(n:ℝ)^2≤#K→(∀ a b,ξ a b=ξ b a)→
(∀ h∈K,exp (-p)≤‖𝔼 x,F h.1 h.2 x*star (AddChar.zmodAddEquiv (ξ h.1 h.2) x)‖)→
let y:=(p+k)^k
∃ (r:ℕ) (R:Fin r→ℕ) (e:(Fin r→ℤ)→+ZMod n) (a c:ZMod n) (V:Fin r→ℝ) (P Q:Fin r→Fin r→ℝ)
(T:Fin r→Fin r→Fin r→ℝ) (Z:Finset ((Fin r→ℤ)×(Fin r→ℤ))) (χ:(Fin r→ℤ)×(Fin r→ℤ)→AddChar (ZMod n) ℂ) (η:ℝ),
let B:=Fintype.piFinset fun i=>Finset.Icc (-(R i:ℤ)) (R i)
Set.InjOn e B∧(r:ℝ)≤ y∧Z⊆B×ˢB∧exp (-y)*(B.card:ℝ)^2≤ Z.card∧exp (-y)*(n:ℝ)≤ B.card∧exp (-y)≤η/2∧
(∀ z∈Z,∀ o,∀ w∈B,‖χ z (o+e w)-χ z o*Complex.exp (2*π*Complex.I*((∑ k,(w k:ℝ)*(V k+∑ i,(z.1 i:ℝ)*P i k+
∑ j,(z.2 j:ℝ)*Q j k+∑ i,∑ j,(z.1 i:ℝ)*(z.2 j:ℝ)*T i j k):ℝ):ℂ))‖≤η/2)∧
(∀ z∈Z,η≤‖𝔼 x,F (a+e z.1) (c+e z.2) x*star (χ z x)‖)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1.H2
  intro A V a1 a2 a3 hV2
  exact h1 a2 h2 hV2

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1_H2_R1