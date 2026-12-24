import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Give full weight to one endpoint's neighborhood. Fill the remaining mass
uniformly from a subset of the common nonneighbors. Express the cross term
using induced subgraph edge counts.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Set V) (k t : ℕ),
  let E := fun X : Set V => (G.induce X).edgeSet.ncard
  let m := max 1 B.ncard
  G.IsIndepSet A → Disjoint A B → k ≤ A.ncard + B.ncard →
  (∀ P Q : Finset V, let q := max 1 #Q; Disjoint P Q → k ≤ #P + #Q →
    t*q^2 ≤ q^2*E ↑P + q*(k-#P)*(∑ x ∈ P, #(Q.filter (G.Adj x))) + (k-#P)^2*E ↑Q) →
  t*m^2 + (k-A.ncard)*(m-(k-A.ncard))*E B ≤ m*(k-A.ncard)*E (A ∪ B)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x : V => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let S := N u ∪ N v
  let R := Set.univ \ S
  let k := n / 2
  let t := n ^ 2 / 50 + 1
  let T := N a ∪ N b ∪ N c
  G.CliqueFree 3 → 28 ≤ n → n ≠ 31 → n ≠ 33 → 3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 →
  n * e ≤ 2 * (∑ x, d x ^ 2) →
  11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
  (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
  3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
  (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
  (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
  G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  1000 * E R < 43 * n ^ 2 →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
  2 * T.ncard ^ 2 < 25 * E T → 2 * S.ncard ^ 2 < 25 * E S →
  (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  11 * n < 20 * S.ncard → 5 * S.ncard ≤ 3 * n → 91 * n ^ 2 < 30000 * E R →
  (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
  e ≤ E (Set.univ \ N u) + d u * d v →
  e ≤ E (Set.univ \ N v) + d u * d v →
  (k ≤ R.ncard + 2 → t ≤ E R + 1) →
  (∀ P Q : Finset V, let m := max 1 #Q; Disjoint P Q → k ≤ #P+#Q →
    t*m^2 ≤ m^2*E ↑P + m*(k-#P)*(∑ x ∈ P, #(Q.filter (G.Adj x))) +
      (k-#P)^2*E ↑Q) →
  (∀ p U, (p = u ∨ p = v) → U ⊆ R → k ≤ d p + U.ncard →
    let m := max 1 U.ncard
    t*m^2 + (k-d p)*(m-(k-d p))*E U ≤ m*(k-d p)*E (N p ∪ U)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F
  refine h2 V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F ?_
  intro p U hp hU hk
  apply h1 V G (G.neighborSet p) U _ _ (G.isIndepSet_neighborSet_of_triangleFree hTF p) ?_ hk F
  refine Set.disjoint_left.mpr ?_
  intro x hx hxU
  apply (hU hxU).2
  rcases hp with rfl | rfl
  · exact Or.inl hx
  · exact Or.inr hx

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
