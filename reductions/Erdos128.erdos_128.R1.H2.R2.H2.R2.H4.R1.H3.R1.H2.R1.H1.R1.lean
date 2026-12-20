import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1

/-!
Split according to the share of edges joining colors 0 and 1.
A cut taking all of one color and a fraction of the other gives an explicit
edge lower bound for every ordered pair of colors. The bound for the union of
two neighborhoods gives a bound on the portion outside either neighborhood.
The fractional cut floor can be used with any further vertex partition.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union hAB]

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    crossEdges G A B = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
      crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
  omega

private lemma bipartite_pair_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard)
    (Nu Nv : Finset V) (hdisj : Disjoint Nu Nv)
    (hNu_ind : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b)
    (hNv_ind : ∀ a ∈ Nv, ∀ b ∈ Nv, ¬ G.Adj a b)
    (hdu_lt : 2 * #Nu < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#Nu + #Nv)) :
    Fintype.card V ^ 2 * #Nv <
      25 * (G.induce ((Nu ∪ Nv : Finset V) : Set V)).edgeSet.ncard *
        (Fintype.card V - 2 * #Nu) := by
  set n := Fintype.card V
  have hdv_pos : 0 < #Nv := by omega
  let c : ℚ := ((n : ℚ) / 2 - (#Nu : ℚ)) / (#Nv : ℚ)
  have hNv_qpos : (0 : ℚ) < (#Nv : ℚ) := by exact_mod_cast hdv_pos
  have hc_pos : 0 < c := by
    dsimp only [c]; apply div_pos _ hNv_qpos
    have : 2 * (#Nu : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #Nu < n by omega)
    linarith
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one hNv_qpos]
    have : (n : ℚ) ≤ 2 * ((#Nu : ℚ) + (#Nv : ℚ)) := by exact_mod_cast (show n ≤ 2 * (#Nu + #Nv) by omega)
    linarith
  let x : V → ℚ := fun z => if z ∈ Nu then 1 else if z ∈ Nv then c else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hzero : ∀ z ∈ (Finset.univ : Finset V), z ∉ Nu ∪ Nv → x z = 0 := by
      intro z _ hz; simp only [Finset.mem_union, not_or] at hz; simp [x, hz.1, hz.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union hdisj]
    have h1 : ∑ z ∈ Nu, x z = (#Nu : ℚ) := by
      trans ∑ _z ∈ Nu, (1 : ℚ)
      · exact Finset.sum_congr rfl fun z hz => by simp [x, hz]
      · simp
    have h2 : ∑ z ∈ Nv, x z = (#Nv : ℚ) * c := by
      trans ∑ _z ∈ Nv, c
      · exact Finset.sum_congr rfl fun z hz => by
          have hzu : z ∉ Nu := Finset.disjoint_right.mp hdisj hz
          simp [x, hz, hzu]
      · simp
    rw [h1, h2]; dsimp only [c]; field_simp [ne_of_gt hNv_qpos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hquad : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
      2 * c * (crossEdges G Nu Nv : ℚ) := by
    have houter : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
        ∑ a ∈ Nu ∪ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro b _ hb; simp only [Finset.mem_union, not_or] at hb; simp [x, hb.1, hb.2]
      · intro a _ ha; simp only [Finset.mem_union, not_or] at ha
        exact Finset.sum_eq_zero fun b _ => by simp [x, ha.1, ha.2]
    rw [houter, Finset.sum_union hdisj]
    have hAB : (∑ a ∈ Nu, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0) =
        c * (crossEdges G Nu Nv : ℚ) := by
      trans ∑ a ∈ Nu, ∑ b ∈ Nv, if G.Adj a b then c else 0
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_union hdisj]
        have hz : (∑ b ∈ Nu, if G.Adj a b then x a * x b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [hNu_ind a ha b hb]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbu : b ∉ Nu := Finset.disjoint_right.mp hdisj hb
        simp [x, ha, hb, hbu]
      · rw [crossEdges_eq_sum_ite]; push_cast
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
    have hBA : (∑ a ∈ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0) =
        c * (crossEdges G Nv Nu : ℚ) := by
      trans ∑ a ∈ Nv, ∑ b ∈ Nu, if G.Adj a b then c else 0
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_union hdisj]
        have hz : (∑ b ∈ Nv, if G.Adj a b then x a * x b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [hNv_ind a ha b hb]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hau : a ∉ Nu := Finset.disjoint_right.mp hdisj ha
        simp [x, ha, hb, hau]
      · rw [crossEdges_eq_sum_ite]; push_cast
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
    rw [hAB, hBA, crossEdges_comm G Nv Nu]; ring
  rw [hquad] at hedge_gt
  have hmul : (n : ℚ) ^ 2 * (#Nv : ℚ) <
      25 * (crossEdges G Nu Nv : ℚ) * ((n : ℚ) - 2 * (#Nu : ℚ)) := by
    have h1 := mul_lt_mul_of_pos_right hedge_gt hNv_qpos
    dsimp only [c] at h1
    have h2 : 25 * (2 * (((n : ℚ) / 2 - (#Nu : ℚ)) / (#Nv : ℚ)) * (crossEdges G Nu Nv : ℚ)) * (#Nv : ℚ) =
        25 * (crossEdges G Nu Nv : ℚ) * ((n : ℚ) - 2 * (#Nu : ℚ)) := by
      field_simp [ne_of_gt hNv_qpos]
    linarith
  have hcast : ((n ^ 2 * #Nv : ℕ) : ℚ) < ((25 * crossEdges G Nu Nv * (n - 2 * #Nu) : ℕ) : ℚ) := by
    have hsub : ((n - 2 * #Nu : ℕ) : ℚ) = (n : ℚ) - 2 * (#Nu : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub]
    exact hmul
  rw [← crossEdges_bipartite_eq_induce G hdisj hNu_ind hNv_ind]
  exact_mod_cast hcast

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun i => {x | c x = i}
    let C := fun i => (A i).ncard
    let M := ∑ x, d x ^ 2
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5 * C 2 → 3 * n < 10 * C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (d x + (N y \ N x).ncard) < n) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
    n * e ≤ 2 * M → 10 * n * e < 6 * M + n ^ 3 →
    3 * n * M + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    11240 * M + 931 * n ^ 3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    G.Adj u v → c u = 0 → c v = 1 →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ i j, i ≠ j → n ^ 2 * C j < 25 * E (A i ∪ A j) * (n - 2 * C i)) →
    (∀ x y, G.Adj x y → n ^ 2 * d y < 25 * E (N x ∪ N y) * (n - 2 * d x)) →
    (∀ z, ¬ G.Adj u z → ¬ G.Adj v z → d z + d u + d v < n) →
    3 * E (A 0 ∪ A 1) ≤ e → 80 * C 0 < 31 * n →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun i => {x | c x = i}
    let C := fun i => (A i).ncard
    let M := ∑ x, d x ^ 2
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5 * C 2 → 3 * n < 10 * C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (d x + (N y \ N x).ncard) < n) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
    n * e ≤ 2 * M → 10 * n * e < 6 * M + n ^ 3 →
    3 * n * M + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    11240 * M + 931 * n ^ 3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    G.Adj u v → c u = 0 → c v = 1 →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ i j, i ≠ j → n ^ 2 * C j < 25 * E (A i ∪ A j) * (n - 2 * C i)) →
    (∀ x y, G.Adj x y → n ^ 2 * d y < 25 * E (N x ∪ N y) * (n - 2 * d x)) →
    (∀ z, ¬ G.Adj u z → ¬ G.Adj v z → d z + d u + d v < n) →
    e < 3 * E (A 0 ∪ A 1) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ G _ c u v n e N d E C p F B hTF hn heLo heHi h21 h10 h2small
    h1mid hα hC5 hpair hdeg hmin hsum hD hquad hcub hmom hcomp huv hu hv hmax hR
    htriple hC4 _
  classical
  by_contra hno
  let A (i : Fin 3) : Set V := {x | c x = i}
  have hind (i : Fin 3) : G.IsIndepSet (A i) := by
    intro x hx y hy _
    exact fun hxy => c.valid hxy (hx.trans hy.symm)
  have hbound (i : Fin 3) : 2 * C i < n := by
    have hi := hα (A i) (hind i)
    change 5 * C i < 2 * n at hi
    omega
  have hcover (i j : Fin 3) (hij : i ≠ j) : n ≤ 2 * (C i + C j) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | change n ≤ 2 * (C 0 + C 1); omega
      | change n ≤ 2 * (C 0 + C 2); omega
      | change n ≤ 2 * (C 1 + C 0); omega
      | change n ≤ 2 * (C 1 + C 2); omega
      | change n ≤ 2 * (C 2 + C 0); omega
      | change n ≤ 2 * (C 2 + C 1); omega
  have hcut (S T : Set V) (hst : Disjoint S T) (hs : G.IsIndepSet S)
      (ht : G.IsIndepSet T) (hslt : 2 * S.ncard < n) (hcov : n ≤ 2 * (S.ncard + T.ncard)) :
      n ^ 2 * T.ncard < 25 * E (S ∪ T) * (n - 2 * S.ncard) := by
    have hdisj : Disjoint S.toFinset T.toFinset := by
      rw [Finset.disjoint_left]
      intro z hzs hzt
      exact Set.disjoint_left.mp hst (Set.mem_toFinset.mp hzs) (Set.mem_toFinset.mp hzt)
    have hInd (U : Set V) (hU : G.IsIndepSet U)
        (a : V) (ha : a ∈ U.toFinset) (b : V) (hb : b ∈ U.toFinset) : ¬ G.Adj a b :=
      fun hab => hU (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb) (G.ne_of_adj hab) hab
    have hl := bipartite_pair_floor G (fun Q hq => lt_of_not_ge fun h => hno ⟨Q, hq, h⟩)
      S.toFinset T.toFinset hdisj (hInd S hs) (hInd T ht)
      (by rwa [← Set.ncard_eq_toFinset_card']) (by rwa [← Set.ncard_eq_toFinset_card',
        ← Set.ncard_eq_toFinset_card'])
    have hST : ((S.toFinset ∪ T.toFinset : Finset V) : Set V) = S ∪ T := by
      rw [Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset]
    change n ^ 2 * T.ncard < 25 * (G.induce (S ∪ T)).edgeSet.ncard * (n - 2 * S.ncard)
    rw [← hST]
    simpa only [← Set.ncard_eq_toFinset_card'] using hl
  have hpairFloor (i j : Fin 3) (hij : i ≠ j) :
      n ^ 2 * C j < 25 * E (A i ∪ A j) * (n - 2 * C i) := by
    refine hcut (A i) (A j) (Set.disjoint_left.mpr ?_) (hind i) (hind j)
      (hbound i) (hcover i j hij)
    intro z (hzi : c z = i) (hzj : c z = j)
    exact hij (hzi.symm.trans hzj)
  have hNdisj (x y : V) (hxy : G.Adj x y) : Disjoint (N x) (N y) :=
    Set.disjoint_left.mpr fun _ hx hy => not_adj_of_cliqueFree_three hTF hxy hy hx
  have hNind (x : V) : G.IsIndepSet (N x) := by
    intro a ha b hb _ hab
    exact not_adj_of_cliqueFree_three hTF ha hab hb
  have hNcut (x y : V) (hxy : G.Adj x y) :
      n ^ 2 * d y < 25 * E (N x ∪ N y) * (n - 2 * d x) := by
    refine hcut (N x) (N y) (hNdisj x y hxy) (hNind x) (hNind y) ?_ (hsum x y hxy).1
    have hx := hα (N x) (hNind x)
    omega
  have hout (x y : V) (hxy : ¬ G.Adj x y) : 2 * (d x + (N y \ N x).ncard) < n := by
    have hd : Disjoint (N x) (N y \ N x) := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
    have hu' : N x ∪ (N y \ N x) = N x ∪ N y := by
      ext z
      by_cases hz : z ∈ N x <;> simp [hz]
    have hc := Set.ncard_union_eq hd
    rw [hu'] at hc
    simpa only [d, ← hc] using hpair x y hxy
  have hres (z : V) (huz : ¬ G.Adj u z) (hvz : ¬ G.Adj v z) :
      d z + d u + d v < n := by
    have hsub : N z ⊆ (N z \ N u) ∪ (N z \ N v) := by
      intro x hx
      by_cases hxu : x ∈ N u
      · exact Or.inr ⟨hx, fun hxv => Set.disjoint_left.mp (hNdisj u v huv) hxu hxv⟩
      · exact Or.inl ⟨hx, hxu⟩
    have hcard : d z ≤ (N z \ N u).ncard + (N z \ N v).ncard :=
      (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
    have hzu := hout u z huz
    have hzv := hout v z hvz
    omega
  have hfloor (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0 :=
    lt_of_not_ge fun hb => hno (fractional_sparse_half G w hw hm hb)
  by_cases ht : 3 * E (A 0 ∪ A 1) ≤ e
  · have hsize : 80 * C 0 < 31 * n := by
      by_contra! hlarge
      have hd : 40 * (n - 2 * C 0) ≤ 9 * n := by omega
      have he : 75 * E (A 0 ∪ A 1) ≤ 4 * n ^ 2 := by
        calc
          75 * E (A 0 ∪ A 1) = 25 * (3 * E (A 0 ∪ A 1)) := by ring
          _ ≤ 25 * e := Nat.mul_le_mul_left 25 ht
          _ ≤ 4 * n ^ 2 := heHi.le
      have hp := hpairFloor 0 1 (by decide)
      have hl : 36 * n ^ 3 < 120 * (n ^ 2 * C 1) := by
        calc
          36 * n ^ 3 = (12 * n ^ 2) * (3 * n) := by ring
          _ < (12 * n ^ 2) * (10 * C 1) :=
            Nat.mul_lt_mul_of_pos_left h1mid (by positivity)
          _ = _ := by ring
      have hr : 120 * (n ^ 2 * C 1) < 36 * n ^ 3 := by
        calc
          120 * (n ^ 2 * C 1) < 120 * (25 * E (A 0 ∪ A 1) * (n - 2 * C 0)) :=
            Nat.mul_lt_mul_of_pos_left hp (by decide)
          _ = (75 * E (A 0 ∪ A 1)) * (40 * (n - 2 * C 0)) := by ring
          _ ≤ (4 * n ^ 2) * (9 * n) := Nat.mul_le_mul he hd
          _ = _ := by ring
      exact (lt_asymm hl hr)
    exact h1 V G c u v hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hout hdeg hmin
      hsum hD hquad hcub hmom hcomp huv hu hv hmax hR htriple hC4 hpairFloor hNcut hres ht hsize hfloor
  · exact h2 V G c u v hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hout hdeg hmin
      hsum hD hquad hcub hmom hcomp huv hu hv hmax hR htriple hC4 hpairFloor hNcut hres (lt_of_not_ge ht)
      hfloor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1
