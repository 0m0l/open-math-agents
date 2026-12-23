import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1

/-!
At least one endpoint's color class and neighborhood fill a half-set after deleting
that endpoint. In each case, average over subsets of each of the two independent
sets in turn to bound the number of cross edges. The bounds use the integer edge floor.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : G.Coloring (Fin 4)) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let a i := (C.colorClass i).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    ¬ G.Colorable 3 → Function.Surjective C →
    (∀ x j, C x ≠ j → a (C x) ≤ a j → ∃ y, C y = j ∧ G.Adj x y) →
    n ≤ 2*(a (C u)+a (C v)) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) → (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    (G.Adj u v ∧ d u ≤ d v ∧ n < 2*(d u+d v) ∧ 26*n < 125*d u ∧
      (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) ∧ 1000*E R < 43*n^2) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    let A := C.colorClass (C u) \ {u}
    let b := n^2/50+1
    n/2 ≤ A.ncard+d u →
    b*d u ≤ (n/2-A.ncard)*E (A ∪ N u) →
    b*A.ncard ≤ (n/2-d u)*E (A ∪ N u) →
    ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : G.Coloring (Fin 4)) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let a i := (C.colorClass i).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    ¬ G.Colorable 3 → Function.Surjective C →
    (∀ x j, C x ≠ j → a (C x) ≤ a j → ∃ y, C y = j ∧ G.Adj x y) →
    n ≤ 2*(a (C u)+a (C v)) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) → (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    (G.Adj u v ∧ d u ≤ d v ∧ n < 2*(d u+d v) ∧ 26*n < 125*d u ∧
      (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) ∧ 1000*E R < 43*n^2) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    let A := C.colorClass (C v) \ {v}
    let b := n^2/50+1
    n/2 ≤ A.ncard+d v →
    a (C u)+d u ≤ n/2 →
    b*d v ≤ (n/2-A.ncard)*E (A ∪ N v) →
    b*A.ncard ≤ (n/2-d v)*E (A ∪ N v) →
    ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

section Helpers

private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A₁ A₂ B : Finset V) (hd : Disjoint A₁ A₂) :
    crossEdges G (A₁ ∪ A₂) B = crossEdges G A₁ B + crossEdges G A₂ B := by
  simp only [crossEdges, Finset.sum_union hd]

private lemma crossEdges_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B₁ B₂ : Finset V) (hd : Disjoint B₁ B₂) :
    crossEdges G A (B₁ ∪ B₂) = crossEdges G A B₁ + crossEdges G A B₂ := by
  rw [crossEdges_comm, crossEdges_union_left G B₁ B₂ A hd, crossEdges_comm, crossEdges_comm G B₂ A]

private lemma crossEdges_eq_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card := by
  rw [crossEdges_comm]; dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun b _ => congrArg Finset.card (Finset.filter_congr fun a _ => G.adj_comm b a)

private lemma crossEdges_indep_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hI : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) : crossEdges G A B = 0 := by
  dsimp only [crossEdges]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hadj
  exact hI (by simp [ha]) (by simp [hb]) (G.ne_of_adj hadj) hadj

private lemma two_mul_induce_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = crossEdges G S S := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  dsimp only [crossEdges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

private lemma induce_union_indep_right_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hdisj : Disjoint S U) (hU : G.IsIndepSet (U : Set V)) :
    (G.induce ((S ∪ U : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U := by
  have h1 := two_mul_induce_edgeSet_ncard G (S ∪ U)
  have h2 := two_mul_induce_edgeSet_ncard G S
  have hU0 : crossEdges G U U = 0 := crossEdges_indep_eq_zero G U U (by simpa using hU)
  rw [crossEdges_union_left G S U (S ∪ U) hdisj, crossEdges_union_right G S S U hdisj,
    crossEdges_union_right G U S U hdisj, hU0, crossEdges_comm G U S] at h1
  omega

private lemma induce_union_indep_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard = crossEdges G A B := by
  rw [induce_union_indep_right_edge_ncard G A B hdisj hB]
  have hA0 : crossEdges G A A = 0 := crossEdges_indep_eq_zero G A A (by simpa using hA)
  have h2 := two_mul_induce_edgeSet_ncard G A
  omega

private lemma card_powersetCard_filter_mem {V : Type*} [DecidableEq V]
    (T : Finset V) (k : ℕ) (t : V) (ht : t ∈ T) :
    #T * #((T.powersetCard k).filter (fun U => t ∈ U)) = k * (#T).choose k := by
  cases k with
  | zero =>
    have hempty : (T.powersetCard 0).filter (fun U => t ∈ U) = ∅ := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      intro ⟨_, h0⟩ hmem; subst h0; exact Finset.notMem_empty t hmem
    rw [hempty]; simp
  | succ k' =>
    have hcard : #((T.powersetCard (k' + 1)).filter (fun U => t ∈ U)) = (#T - 1).choose k' := by
      have hbij : #((T.powersetCard (k' + 1)).filter (fun U => t ∈ U)) =
          #((T.erase t).powersetCard k') := by
        refine Finset.card_bij (fun U _ => U.erase t) ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
          exact ⟨Finset.erase_subset_erase t hU.1.1, by rw [Finset.card_erase_of_mem hU.2, hU.1.2]; omega⟩
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [Finset.mem_filter] at hU₁ hU₂
          rw [← Finset.insert_erase hU₁.2, ← Finset.insert_erase hU₂.2, heq]
        · intro W hW
          simp only [Finset.mem_powersetCard] at hW
          have hnt : t ∉ W := fun h => (Finset.notMem_erase t T) (hW.1 h)
          refine ⟨insert t W, ?_, Finset.erase_insert hnt⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset ht (hW.1.trans (Finset.erase_subset t T)),
            by rw [Finset.card_insert_of_notMem hnt, hW.2]⟩, Finset.mem_insert_self t W⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ht]
    rw [hcard]
    have hTpos : 1 ≤ #T := Finset.card_pos.mpr ⟨t, ht⟩
    have hrec := Nat.add_one_mul_choose_eq (#T - 1) k'
    have hsub : #T - 1 + 1 = #T := by omega
    rw [hsub] at hrec
    linarith

/-- Average over the subsets of the final independent class, with an integer edge floor. -/
private lemma integer_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ)
    (hH : ∀ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 →
      b ≤ (G.induce U).edgeSet.ncard)
    (S T : Finset V) (hdisj : Disjoint S T) (hTind : G.IsIndepSet (T : Set V))
    (hS : #S ≤ Fintype.card V / 2) (hST : Fintype.card V / 2 ≤ #S + #T) :
    b * #T ≤ (G.induce (S : Set V)).edgeSet.ncard * #T +
      (Fintype.card V / 2 - #S) * crossEdges G S T := by
  by_cases hT0 : #T = 0
  · simp [hT0]
  · set k := Fintype.card V / 2 - #S
    have hk_le : k ≤ #T := by omega
    have hch_pos : 0 < (#T).choose k := Nat.choose_pos hk_le
    have hU_bound : ∀ U ∈ T.powersetCard k,
        b ≤ (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U := by
      intro U hU
      simp only [Finset.mem_powersetCard] at hU
      have hSU_disj : Disjoint S U := Disjoint.mono_right hU.1 hdisj
      have hU_ind : G.IsIndepSet (U : Set V) := fun x hx y hy hne hxy =>
        hTind (hU.1 hx) (hU.1 hy) hne hxy
      have hcard_SU : ((S ∪ U : Finset V) : Set V).ncard = Fintype.card V / 2 := by
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hSU_disj, hU.2]; omega
      have hhalf : 2 * ((S ∪ U : Finset V) : Set V).ncard + 1 ≥ Fintype.card V := by
        rw [hcard_SU]; omega
      have hgt := hH ((S ∪ U : Finset V) : Set V) hhalf
      rw [induce_union_indep_right_edge_ncard G S U hSU_disj hU_ind] at hgt
      omega
    have hsum_le : (#T).choose k * b ≤
        ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard +
              ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have h1 := Finset.sum_le_sum hU_bound
      simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
        Finset.sum_add_distrib] at h1
      exact h1
    have hdouble : #T * ∑ U ∈ T.powersetCard k, crossEdges G S U =
        k * (#T).choose k * crossEdges G S T := by
      have hswap : ∑ U ∈ T.powersetCard k, crossEdges G S U =
          ∑ t ∈ T, (S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U)) := by
        simp_rw [crossEdges_eq_sum_right]
        have hstep : ∑ U ∈ T.powersetCard k, ∑ t ∈ U, (S.filter (fun s => G.Adj s t)).card =
            ∑ U ∈ T.powersetCard k, ∑ t ∈ T, if t ∈ U then (S.filter (fun s => G.Adj s t)).card else 0 := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hswap, Finset.mul_sum]
      have hterm : ∀ t ∈ T,
          #T * ((S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U))) =
          k * (#T).choose k * (S.filter (fun s => G.Adj s t)).card := by
        intro t ht
        have hc := card_powersetCard_filter_mem T k t ht
        calc #T * ((S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U)))
            = (S.filter (fun s => G.Adj s t)).card * (#T * #((T.powersetCard k).filter (fun U => t ∈ U))) := by ring
          _ = (S.filter (fun s => G.Adj s t)).card * (k * (#T).choose k) := by rw [hc]
          _ = k * (#T).choose k * (S.filter (fun s => G.Adj s t)).card := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← crossEdges_eq_sum_right]
    have hmulT : #T * ((#T).choose k * b) ≤
        (#T * ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard) +
              #T * ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have := Nat.mul_le_mul_left (#T) hsum_le
      linarith
    rw [hdouble] at hmulT
    have hnat : #T * b ≤
        (#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T) := by
      have hfac : (#T).choose k * (#T * b) ≤
          (#T).choose k * ((#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T)) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hfac hch_pos
    simpa only [mul_comm b, mul_comm (#T) ((G.induce (S : Set V)).edgeSet.ncard)] using hnat

private lemma endpointCard {V : Type} [Fintype V] {G : SimpleGraph V}
    (C : G.Coloring (Fin 4)) (x : V) :
    (C.colorClass (C x) \ {x}).ncard + 1 = (C.colorClass (C x)).ncard :=
  Set.ncard_sdiff_singleton_add_one (show x ∈ C.colorClass (C x) from rfl)

private lemma endpointCuts {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring (Fin 4)) (x : V) (hTF : G.CliqueFree 3)
    (hind : ∀ I, G.IsIndepSet I → 5*I.ncard < 2*Fintype.card V)
    (hhalf : ∀ S : Set V, Fintype.card V ≤ 2*S.ncard+1 →
      (Fintype.card V)^2/50+1 ≤ (G.induce S).edgeSet.ncard) :
    let n := Fintype.card V
    let A := C.colorClass (C x) \ {x}
    let B := G.neighborSet x
    let b := n^2/50+1
    n/2 ≤ A.ncard+B.ncard →
    b*B.ncard ≤ (n/2-A.ncard)*(G.induce (A ∪ B)).edgeSet.ncard ∧
    b*A.ncard ≤ (n/2-B.ncard)*(G.induce (A ∪ B)).edgeSet.ncard := by
  classical
  intro n A B b hmass
  let S := A.toFinset
  let T := B.toFinset
  have hS : (S : Set V) = A := Set.coe_toFinset A
  have hT : (T : Set V) = B := Set.coe_toFinset B
  have hSc : S.card = A.ncard := by rw [← Set.ncard_coe_finset, hS]
  have hTc : T.card = B.ncard := by rw [← Set.ncard_coe_finset, hT]
  have hAI : G.IsIndepSet A := fun y hy z hz hne hyz =>
    C.isIndepSet_colorClass (C x) hy.1 hz.1 hne hyz
  have hBI : G.IsIndepSet B := G.isIndepSet_neighborSet_of_triangleFree hTF x
  have hSI : G.IsIndepSet (S : Set V) := by simpa only [hS] using hAI
  have hTI : G.IsIndepSet (T : Set V) := by simpa only [hT] using hBI
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro y hyS hyT
    have hyA : y ∈ A := by simpa only [hS] using (show y ∈ (S : Set V) from hyS)
    have hyB : y ∈ B := by simpa only [hT] using (show y ∈ (T : Set V) from hyT)
    have hxy : G.Adj x y := hyB
    exact C.valid hxy (show C x = C y from hyA.1.symm)
  have hmass' : n/2 ≤ S.card+T.card := by simpa only [hSc, hTc] using hmass
  have hSmax : S.card ≤ n/2 := by
    have h := hind A hAI
    change 5*A.ncard < 2*n at h
    omega
  have hTmax : T.card ≤ n/2 := by
    have h := hind B hBI
    change 5*B.ncard < 2*n at h
    omega
  have hS0 : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
    have h := two_mul_induce_edgeSet_ncard G S
    rw [crossEdges_indep_eq_zero G S S (by simpa using hSI)] at h
    omega
  have hT0 : (G.induce (T : Set V)).edgeSet.ncard = 0 := by
    have h := two_mul_induce_edgeSet_ncard G T
    rw [crossEdges_indep_eq_zero G T T (by simpa using hTI)] at h
    omega
  have hE : crossEdges G S T = (G.induce (A ∪ B)).edgeSet.ncard := by
    rw [← induce_union_indep_edge_ncard G S T hdis hSI hTI, Finset.coe_union, hS, hT]
  have hST := integer_cut G b hhalf S T hdis hTI hSmax hmass'
  have hTS := integer_cut G b hhalf T S hdis.symm hSI hTmax
      (by simpa only [Nat.add_comm T.card] using hmass')
  rw [hS0, zero_mul, zero_add, hE, hSc, hTc] at hST
  rw [hT0, zero_mul, zero_add, crossEdges_comm G T S, hE, hSc, hTc] at hTS
  exact ⟨hST, hTS⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
  classical
  intro h1 h2 V _ G C u v n N d E e R a hTF hn hlo hhi hm hind h3 hsurj hmove
    hsize hcycle hpair hm2 hm3 hcomp hmin hsum hroot hlight htriple hC4 hrem hres hwcut
  by_contra hno
  have hhalf (S : Set V) (hS : n ≤ 2*S.ncard+1) : n^2/50+1 ≤ E S := by
    have hlarge : n^2 < 50*E S := lt_of_not_ge (fun h => hno ⟨S, hS, h⟩)
    omega
  have hu := endpointCard C u
  have hv := endpointCard C v
  change (C.colorClass (C u) \ {u}).ncard+1 = a (C u) at hu
  change (C.colorClass (C v) \ {v}).ncard+1 = a (C v) at hv
  have hd := hroot.2.2.1
  by_cases hs : n/2 < a (C u)+d u
  · have hmass : n/2 ≤ (C.colorClass (C u) \ {u}).ncard+d u := by omega
    obtain ⟨hcut₁, hcut₂⟩ := endpointCuts G C u hTF hind hhalf hmass
    exact hno (h1 V G C u v hTF hn hlo hhi hm hind h3 hsurj hmove hsize hcycle hpair
      hm2 hm3 hcomp hmin hsum hroot hlight htriple hC4 hrem hres hwcut hmass hcut₁ hcut₂)
  · have hmass : n/2 ≤ (C.colorClass (C v) \ {v}).ncard+d v := by omega
    obtain ⟨hcut₁, hcut₂⟩ := endpointCuts G C v hTF hind hhalf hmass
    exact hno (h2 V G C u v hTF hn hlo hhi hm hind h3 hsurj hmove hsize hcycle hpair
      hm2 hm3 hcomp hmin hsum hroot hlight htriple hC4 hrem hres hwcut hmass
      (le_of_not_gt hs) hcut₁ hcut₂)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
