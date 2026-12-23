import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Combine the two uniform root cuts on every feasible subset of the remainder. -/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x y m t r A B s e : ℕ, x ≤ m → y ≤ m → A+B+s = e+r →
    t*m^2+x*(m-x)*r ≤ m*x*A → t*m^2+y*(m-y)*r ≤ m*y*B →
    t*m^2*(x+y)+x*y*(m*(s+r)) ≤ x*y*(m*e+(x+y)*r)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun z : V => (N z).ncard; let E := fun U : Set V => (G.induce U).edgeSet.ncard
  let S := N u ∪ N v; let R := Set.univ \ S; let k := n/2; let t := n^2/50+1
  let x := k-d u; let y := k-d v; let T := N a ∪ N b ∪ N c; let D := ∑ z, d z^2
  G.CliqueFree 3 → 28 ≤ n → n ≠ 31 → n ≠ 33 → 3*n^2 < 25*e → 8*e ≤ n^2 →
  n*e ≤ 2*D →
  11240*D+931*n^3 < 14163*n*e →
  (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x+1 = φ y ∨ φ y+1 = φ x) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*D+n^3 →
  3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) →
  (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ 100*(d x+d y) < 71*n) →
  G.Adj u v → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  1000*E R < 43*n^2 →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
  2*T.ncard^2 < 25*E T → 2*S.ncard^2 < 25*E S →
  (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  11*n < 20*S.ncard → 5*S.ncard ≤ 3*n → 91*n^2 < 30000*E R →
  (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
  e ≤ E (Set.univ \ N u)+d u*d v →
  e ≤ E (Set.univ \ N v)+d u*d v →
  (k ≤ R.ncard+2 → t ≤ E R+1) →
  (∀ P Q : Finset V, let m:=max 1 #Q; Disjoint P Q → k ≤ #P+#Q →
    t*m^2 ≤ m^2*E ↑P+m*(k-#P)*(∑ x ∈ P, #(Q.filter (G.Adj x))) +
      (k-#P)^2*E ↑Q) →
  (∀ p U, (p = u ∨ p = v) → U ⊆ R → k ≤ d p+U.ncard →
  let m:=max 1 U.ncard
  t*m^2+(k-d p)*(m-(k-d p))*E U ≤ m*(k-d p)*E (N p ∪ U)) →
  (∀ U ⊆ R, E (N u ∪ U)+E (N v ∪ U)+E S = E (S ∪ U)+E U) →
  (4*t+E S ≤ e ∧ t*(max 1 R.ncard)*(x+y)+x*y*E S ≤ x*y*e) →
  (∀ U ⊆ R, let m:=max 1 U.ncard; max x y ≤ U.ncard →
    t*m^2*(x+y)+x*y*(m*(E S+E U)) ≤ x*y*(m*E (S ∪ U)+(x+y)*E U)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro arithmetic residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F hCut hSum hFull
  let N := G.neighborSet
  let d (p : V) := (N p).ncard
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  let n := Fintype.card V
  let k := n / 2
  let t := n^2 / 50 + 1
  let x := k-d u
  let y := k-d v
  let S := N u ∪ N v
  let R := Set.univ \ S
  refine residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F hCut hSum hFull ?_
  intro U hUR
  dsimp only
  intro hsize
  let m := max 1 U.ncard
  have hx : x ≤ U.ncard := (le_max_left x y).trans hsize
  have hy : y ≤ U.ncard := (le_max_right x y).trans hsize
  have hu : k ≤ d u + U.ncard := by dsimp [x] at hx; omega
  have hv : k ≤ d v + U.ncard := by dsimp [y] at hy; omega
  exact arithmetic x y m t (E U) (E (N u ∪ U)) (E (N v ∪ U)) (E S) (E (S ∪ U))
    (hx.trans (le_max_right _ _)) (hy.trans (le_max_right _ _)) (hSum U hUR)
    (hCut u U (Or.inl rfl) hUR hu) (hCut v U (Or.inr rfl) hUR hv)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
