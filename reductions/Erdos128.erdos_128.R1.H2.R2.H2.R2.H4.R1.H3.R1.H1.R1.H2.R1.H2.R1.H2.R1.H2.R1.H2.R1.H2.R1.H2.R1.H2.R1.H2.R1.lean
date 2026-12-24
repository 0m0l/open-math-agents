import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Combine the two uniform cuts on the full remainder into an edge bound on the root union. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x y m t r A B s e : ℕ, 0 < t → 0 < m → x+y ≤ m → A+B+s = e+r →
    t*m^2+x*(m-x)*r ≤ m*x*A → t*m^2+y*(m-y)*r ≤ m*y*B →
    4*t+s ≤ e ∧ t*m*(x+y)+x*y*s ≤ x*y*e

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
  let t := n^2 / 50 + 1
  let T := N a ∪ N b ∪ N c
  let D := ∑ z, d z^2
  G.CliqueFree 3 → 28 ≤ n → n ≠ 31 → n ≠ 33 → 3*n^2 < 25*e → 8*e ≤ n^2 →
  n*e ≤ 2*D →
  11240*D + 931*n^3 < 14163*n*e →
  (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*D + n^3 →
  3*n*D + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n - 1 - d x)*(n - 2*d x)) →
  (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) →
  (∀ x y, G.Adj x y → n ≤ 2*(d x + d y) ∧ 100*(d x + d y) < 71*n) →
  G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  1000*E R < 43*n^2 →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard →
  2*T.ncard^2 < 25*E T → 2*S.ncard^2 < 25*E S →
  (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  11*n < 20*S.ncard → 5*S.ncard ≤ 3*n → 91*n^2 < 30000*E R →
  (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
  e ≤ E (Set.univ \ N u) + d u*d v →
  e ≤ E (Set.univ \ N v) + d u*d v →
  (k ≤ R.ncard + 2 → t ≤ E R + 1) →
  (∀ P Q : Finset V, let m := max 1 #Q; Disjoint P Q → k ≤ #P+#Q →
    t*m^2 ≤ m^2*E ↑P + m*(k-#P)*(∑ x ∈ P, #(Q.filter (G.Adj x))) +
      (k-#P)^2*E ↑Q) →
  (∀ p U, (p = u ∨ p = v) → U ⊆ R → k ≤ d p + U.ncard →
    let m := max 1 U.ncard
    t*m^2 + (k-d p)*(m-(k-d p))*E U ≤ m*(k-d p)*E (N p ∪ U)) →
  (∀ U ⊆ R, E (N u ∪ U) + E (N v ∪ U) + E S = E (S ∪ U) + E U) →
  (4*t+E S ≤ e ∧ t*(max 1 R.ncard)*(k-d u+(k-d v))+(k-d u)*(k-d v)*E S ≤
    (k-d u)*(k-d v)*e) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro arithmetic residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F hCut hSum
  classical
  let N := G.neighborSet
  let S := N u ∪ N v
  let R := Set.univ \ S
  let n := Fintype.card V
  let k := n / 2
  let d (p : V) := (N p).ncard
  let E (X : Set V) := (G.induce X).edgeSet.ncard
  have hdis : Disjoint (N u) (N v) := Set.disjoint_left.mpr fun _ hu hv =>
    not_adj_of_cliqueFree_three hTF huv hv hu
  have hS : S.ncard = d u + d v := Set.ncard_union_eq hdis
  have huR : S ∪ R = Set.univ := Set.union_sdiff_cancel (Set.subset_univ S)
  have hSR := Set.ncard_union_eq (Set.disjoint_sdiff_right (s := S) (t := Set.univ))
  rw [show S ∪ (Set.univ \ S) = Set.univ from huR, Set.ncard_univ, Nat.card_eq_fintype_card] at hSR
  change n = S.ncard + R.ncard at hSR
  have hu : 8 * d u < 3*n := hind (N u) (G.isIndepSet_neighborSet_of_triangleFree hTF u)
  have hv : 8 * d v < 3*n := hind (N v) (G.isIndepSet_neighborSet_of_triangleFree hTF v)
  change 28 ≤ n at hn
  have hku : d u ≤ k := by dsimp [k]; omega
  have hkv : d v ≤ k := by dsimp [k]; omega
  have hfill : k-d u+(k-d v) ≤ R.ncard := by dsimp [k] at *; omega
  have huCut := hCut u R (Or.inl rfl) (Set.Subset.rfl) (show k ≤ d u + R.ncard by omega)
  have hvCut := hCut v R (Or.inr rfl) (Set.Subset.rfl) (show k ≤ d v + R.ncard by omega)
  have htotal : E (N u ∪ R) + E (N v ∪ R) + E S = G.edgeSet.ncard + E R := by
    rw [show G.edgeSet.ncard = E Set.univ from
      (Set.ncard_congr' (G.induceUnivIso.mapEdgeSet)).symm, ← huR]
    exact hSum R (Set.Subset.rfl)
  refine residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F hCut hSum ?_
  exact arithmetic (k-d u) (k-d v) (max 1 R.ncard) (n^2/50+1) (E R)
    (E (N u ∪ R)) (E (N v ∪ R)) (E S) G.edgeSet.ncard
    (Nat.zero_lt_succ _) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (hfill.trans (le_max_right _ _)) htotal huCut hvCut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
