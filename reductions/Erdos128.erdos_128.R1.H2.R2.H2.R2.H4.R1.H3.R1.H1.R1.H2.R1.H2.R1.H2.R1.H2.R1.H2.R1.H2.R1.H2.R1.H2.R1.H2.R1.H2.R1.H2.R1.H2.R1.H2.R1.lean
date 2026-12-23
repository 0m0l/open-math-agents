import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-! Move the degrees of an arbitrary deleted part of the remainder to the left of the subset cut. -/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Set V) (W : Finset V), ↑W ⊆ U →
    let E := fun A : Set V => (G.induce A).edgeSet.ncard
    E (U \ ↑W) + ∑ w ∈ W, (G.neighborSet w ∩ U).ncard = E U + E ↑W

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v a b c:V),
  let n:= Fintype.card V; let e:= G.edgeSet.ncard; let N:= G.neighborSet
  let d:= fun z:V => (N z).ncard; let E:= fun U:Set V => (G.induce U).edgeSet.ncard
  let S:= N u∪ N v; let R:= Set.univ \ S; let k:= n/2; let t:= n^2/50+1; let r:= R.ncard
  let x:= k-d u; let y:= k-d v; let T:= N a∪ N b∪ N c; let D:= ∑ z, d z^2
  G.CliqueFree 3 → 28≤ n → n ≠ 31 → n ≠ 33 → 3*n^2< 25*e → 8*e≤ n^2 →
  n*e≤ 2*D → 11240*D+931*n^3< 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard< 3*n) →
  (¬ ∃ φ:V → Fin 5, ∀ x y, G.Adj x y → φ x+1 = φ y ∨ φ y+1 = φ x) →
  (∀ x y, ¬G.Adj x y → 2*(N x∪ N y).ncard< n) →
  10*n*e< 6*D+n^3 →
  3*n*D+8*e^2< 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x)< (n-1-d x)*(n-2*d x)) →
  (∀ x, 87*n< 500*d x) → (∃ x, 4*d x≤ n) →
  (∀ x y, G.Adj x y → n≤ 2*(d x+d y) ∧ 100*(d x+d y)< 71*n) →
  G.Adj u v → (∀ x y, G.Adj x y → d x+d y≤ d u+d v) →
  1000*E R< 43*n^2 →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n≤ 2*T.ncard →
  2*T.ncard^2< 25*E T → 2*S.ncard^2< 25*E S →
  (16≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
  11*n< 20*S.ncard → 5*S.ncard≤ 3*n → 91*n^2< 30000*E R →
  (∀ x∈R, d x+(N x∩ R).ncard< r) →
  e≤ E (Set.univ \ N u)+d u*d v →
  e≤ E (Set.univ \ N v)+d u*d v →
  (k≤ r+2 → t≤ E R+1) →
  (∀ P Q:Finset V, let m:= max 1 #Q; Disjoint P Q → k≤ #P+#Q →
    t*m^2≤ m^2*E ↑P+m*(k-#P)*(∑ x∈P, #(Q.filter (G.Adj x)))+
      (k-#P)^2*E ↑Q) →
  (∀ p U, p=u∨p=v → U⊆ R → k≤ d p+U.ncard → let m:= max 1 U.ncard; let b:= k-d p
    t*m^2+b*(m-b)*E U≤ m*b*E (N p∪ U)) →
  (4*t+E S≤ e ∧ t*(max 1 r)*(x+y)+x*y*E S≤ x*y*e) →
  (∀ U ⊆ R, let m:= max 1 U.ncard; max x y≤ U.ncard →
    t*m^2*(x+y)+x*y*(m*(E S+E U))≤ x*y*(m*E (S∪ U)+(x+y)*E U)) →
  (∀ W:Finset V, ↑W⊆ R → let U:= R\ ↑W; let m:= U.ncard; let l:= x+y
    max x y≤ m → m≤ l → let A:= m*(E S+∑ w∈W,d w); let B:= m*(e+E ↑W)+(l-m)*E U
    t*m^2*l+x*y*A≤ x*y*B ∧ 4*t*m^2+l*A≤ l*B) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro countDeleted residual V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F hCut hFull
    hSubset hDelete
  classical
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d (w : V) := (N w).ncard
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  let S := N u ∪ N v
  let R := Set.univ \ S
  let x := n/2-d u
  let y := n/2-d v
  let t := n^2/50+1
  have hu : 8*d u < 3*n := hind (N u) (G.isIndepSet_neighborSet_of_triangleFree hTF u)
  have hv : 8*d v < 3*n := hind (N v) (G.isIndepSet_neighborSet_of_triangleFree hTF v)
  change 28 ≤ n at hn
  have hx : 0 < x := by dsimp only [x]; omega
  have hy : 0 < y := by dsimp only [y]; omega
  refine residual V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot F hCut hFull hSubset ?_
  intro W hW
  dsimp only
  let U : Set V := R \ ↑W
  let m := U.ncard
  intro hsize hml
  change max x y ≤ m at hsize
  change m ≤ x+y at hml
  have hm : max 1 m = m := max_eq_right (hx.trans_le ((le_max_left x y).trans hsize))
  have hUnion : S ∪ U = Set.univ \ ↑W := by
    ext z
    simp only [U, R, Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and]
    exact ⟨fun h => h.elim (fun hS hz => (hW hz).2 hS) And.right,
      fun hz => by
        by_cases hS : z ∈ S
        · exact Or.inl hS
        · exact Or.inr ⟨hS, hz⟩⟩
  have hcount := countDeleted V G Set.univ W (Set.subset_univ _)
  dsimp only at hcount
  rw [← hUnion, Set.ncard_congr' (G.induceUnivIso.mapEdgeSet)] at hcount
  simp only [Set.inter_univ] at hcount
  change E (S ∪ U)+(∑ w∈W, d w) = e+E ↑W at hcount
  have h := hSubset U Set.sdiff_subset hsize
  change t*(max 1 m)^2*(x+y)+x*y*((max 1 m)*(E S+E U)) ≤
    x*y*((max 1 m)*E (S ∪ U)+(x+y)*E U) at h
  rw [hm] at h
  change t*m^2*(x+y)+x*y*(m*(E S+∑ w∈W,d w)) ≤ x*y*(m*(e+E ↑W)+(x+y-m)*E U) ∧
    4*t*m^2+(x+y)*(m*(E S+∑ w∈W,d w)) ≤ (x+y)*(m*(e+E ↑W)+(x+y-m)*E U)
  zify [hml] at hx hy h hcount ⊢
  have hxy : (0 : ℤ) < (x : ℤ)*y := mul_pos hx hy
  have hl : (0 : ℤ) < (x : ℤ)+y := add_pos hx hy
  have hcountScaled := congrArg (fun z : ℤ => (x : ℤ)*y*m*z) hcount
  have hexact : (t : ℤ)*m^2*(x+y)+x*y*(m*(E S+∑ w∈W,(d w : ℤ))) ≤
      x*y*(m*(e+E ↑W)+((x : ℤ)+y-m)*E U) := by
    nlinarith only [h, hcountScaled]
  refine ⟨hexact, ?_⟩
  have hscaled := mul_le_mul_of_nonneg_right hexact (le_of_lt hl)
  have hvariance := mul_nonneg (sq_nonneg ((x : ℤ)-y)) (show 0 ≤ (t : ℤ)*m^2 by positivity)
  apply le_of_mul_le_mul_left _ hxy
  nlinarith only [hscaled, hvariance]

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
