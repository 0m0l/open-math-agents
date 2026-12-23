import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1.H4.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1.H4

/-!
Split the dense core according to four-colorability. In the four-colorable case, ordered
pairs of color classes satisfy an asymmetric fractional cut whenever their union reaches
half the vertices. The other case has an odd cycle in the remainder of the maximal edge.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1

variable {V : Type} [Fintype V]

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

/-- Give one independent class weight one and fill the half from the other. -/
private lemma independent_pair_cut [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hH : ∀ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard)
    (Nu Nv : Finset V) (hdisj : Disjoint Nu Nv)
    (hNu_ind : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b)
    (hNv_ind : ∀ a ∈ Nv, ∀ b ∈ Nv, ¬ G.Adj a b)
    (hdu_lt : 2 * #Nu < Fintype.card V) (hcov : Fintype.card V ≤ 2 * (#Nu + #Nv)) :
    Fintype.card V ^ 2 * #Nv < 25 * (G.induce ((Nu ∪ Nv : Finset V) : Set V)).edgeSet.ncard *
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
  rw [crossEdges_bipartite_eq_induce G hdisj hNu_ind hNv_ind] at hcast
  exact_mod_cast hcast

/-- A shortest odd closed walk is a cycle. Removing a proper closed subwalk
gives two shorter closed walks, one of which must have odd length. -/
private lemma odd_cycle_of_not_two_colorable {W : Type} (G : SimpleGraph W)
    (hTF : G.CliqueFree 3) (h : ¬ G.Colorable 2) :
    ∃ a : W, ∃ w : G.Walk a a, w.IsCycle ∧ Odd w.length ∧ 5 ≤ w.length := by
  classical
  have hex : ∃ k : ℕ, ∃ a : W, ∃ w : G.Walk a a, Odd w.length ∧ w.length = k := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at h
    push Not at h
    obtain ⟨a, w, hw⟩ := h
    exact ⟨w.length, a, w, Nat.not_even_iff_odd.mp hw, rfl⟩
  obtain ⟨a, w, hwOdd, hwLen⟩ := Nat.find_spec hex
  have hmin {b : W} (p : G.Walk b b) (hp : Odd p.length) : w.length ≤ p.length := by
    rw [hwLen]
    exact Nat.find_min' hex ⟨b, p, hp, rfl⟩
  have hwpos : 0 < w.length := by
    rcases hwOdd with ⟨k, hk⟩
    omega
  have hnw : ¬ w.Nil := by
    intro hw
    simp [hw.eq_nil] at hwpos
  have htail : w.tail.IsPath := by
    rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil]
    intro b p hp
    by_contra hpn
    obtain ⟨l, r, hsplit⟩ := hp
    have hlen := congrArg SimpleGraph.Walk.length hsplit
    simp only [SimpleGraph.Walk.length_append] at hlen
    have htailLen := SimpleGraph.Walk.length_tail_add_one hnw
    have hpPos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hpn
    by_cases hpOdd : Odd p.length
    · have := hmin p hpOdd
      omega
    · let q := (SimpleGraph.Walk.cons (w.adj_snd hnw) l).append r
      have hqLen : q.length = l.length + r.length + 1 := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      have hpEven := Nat.not_odd_iff_even.mp hpOdd
      have hqOdd : Odd q.length := by
        obtain ⟨i, hi⟩ := hpEven
        obtain ⟨j, hj⟩ := hwOdd
        have hjge : i ≤ j := by omega
        refine ⟨j - i, ?_⟩
        omega
      have := hmin q hqOdd
      omega
  have hwne1 : w.length ≠ 1 := by
    intro h1
    have hAdj := w.adj_snd hnw
    have hs : w.snd = a := by
      change w.getVert 1 = a
      rw [← h1]
      exact w.getVert_length
    rw [hs] at hAdj
    exact G.irrefl hAdj
  have hwCycle : w.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨htail, ?_⟩
    obtain ⟨k, hk⟩ := hwOdd
    omega
  have hwne3 : w.length ≠ 3 := by
    intro h3
    obtain ⟨s, hs⟩ := G.is3Clique_iff_exists_cycle_length_three.mpr ⟨a, w, hwCycle, h3⟩
    exact hTF s hs
  refine ⟨a, w, hwCycle, hwOdd, ?_⟩
  obtain ⟨k, hk⟩ := hwOdd
  omega

/-- Four-colorable graphs with asymmetric fractional cuts between color classes. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    (G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 26 * n < 125 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 43 * n ^ 2) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x y, ¬ G.Adj x y →
      let U := G.neighborSet x ∪ G.neighborSet y
      2 * (n - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard) →
    (∃ C : G.Coloring (Fin 4), Function.Surjective C ∧
      ∀ i j : Fin 4, i ≠ j →
        let A := C.colorClass i
        let B := C.colorClass j
        n ≤ 2 * (A.ncard + B.ncard) →
        n ^ 2 * B.ncard < 25 * (G.induce (A ∪ B)).edgeSet.ncard * (n - 2 * A.ncard)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- Non-four-colorable graphs with an odd cycle in the maximal edge remainder. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    (G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 26 * n < 125 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce R).edgeSet.ncard < 43 * n ^ 2) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (16 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x y, ¬ G.Adj x y →
      let U := G.neighborSet x ∪ G.neighborSet y
      2 * (n - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard) →
    ¬ G.Colorable 4 →
    (∃ a : R, ∃ w : (G.induce R).Walk a a,
      w.IsCycle ∧ Odd w.length ∧ 5 ≤ w.length ∧ w.length ≤ (G.induce R).edgeSet.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1.H4 := by
  classical
  intro h1 h2 V inst G
  dsimp only
  intro hTF hn heLo heHi hm hα hThree hMap hB hQ hCube hComp hMin hEdge
    hHeavy hLight hTriple hC4
  obtain ⟨u, v, huv, hOrder, hCover, hDu, hMax, hR, hRnonbip⟩ := hHeavy
  by_contra hnHalf
  push Not at hnHalf
  have hPair (x y : V) (hxy : ¬ G.Adj x y) :
      let U := G.neighborSet x ∪ G.neighborSet y
      2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
    exact complement_edge_lower_bound G (by omega) hnHalf _ (hB x y hxy).le
  by_cases h4 : G.Colorable 4
  · suffices ∃ C : G.Coloring (Fin 4), Function.Surjective C ∧
        ∀ i j : Fin 4, i ≠ j →
          let A := C.colorClass i
          let B := C.colorClass j
          Fintype.card V ≤ 2 * (A.ncard + B.ncard) →
          Fintype.card V ^ 2 * B.ncard <
            25 * (G.induce (A ∪ B)).edgeSet.ncard * (Fintype.card V - 2 * A.ncard) by
      obtain ⟨S, hS, heS⟩ := h1 V G u v hTF hn heLo heHi hm hα hThree hMap hB hQ hCube hComp hMin hEdge
          ⟨huv, hOrder, hCover, hDu, hMax, hR⟩ hLight hTriple hC4 hPair this
      exact (not_lt_of_ge heS) (hnHalf S hS)
    obtain ⟨C⟩ := h4
    refine ⟨C, ?_, ?_⟩
    · apply SimpleGraph.le_chromaticNumber_iff_forall_surjective.mp _ C
      by_contra! h
      exact hThree (SimpleGraph.chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one h))
    · intro i j hij
      dsimp only
      intro hcov
      let A := (C.colorClass i).toFinset
      let B := (C.colorClass j).toFinset
      have hdisj : Disjoint A B := by
        refine Finset.disjoint_left.mpr fun a ha hb => hij ?_
        have hi := Set.mem_toFinset.mp ha
        have hj := Set.mem_toFinset.mp hb
        exact hi.symm.trans hj
      have hAi : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
        intro a ha b hb hab
        exact C.valid hab ((Set.mem_toFinset.mp ha).trans (Set.mem_toFinset.mp hb).symm)
      have hBi : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b := by
        intro a ha b hb hab
        exact C.valid hab ((Set.mem_toFinset.mp ha).trans (Set.mem_toFinset.mp hb).symm)
      have hAs : #A = (C.colorClass i).ncard := (Set.ncard_eq_toFinset_card' _).symm
      have hBs : #B = (C.colorClass j).ncard := (Set.ncard_eq_toFinset_card' _).symm
      have hAcap := hα _ (C.isIndepSet_colorClass i)
      have hc := independent_pair_cut G hnHalf A B hdisj hAi hBi
        (by omega) (by rwa [hAs, hBs])
      rw [hAs, hBs, Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset] at hc
      exact hc
  · let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    have hRTF : (G.induce R).CliqueFree 3 :=
      (G.cliqueFree_induce_iff R 3).mpr hTF.cliqueFreeOn
    obtain ⟨a, w, hw, hOdd, hFive⟩ := odd_cycle_of_not_two_colorable _ hRTF (hRnonbip h4)
    have hLen : w.length ≤ (G.induce R).edgeSet.ncard := by
      have hSub : w.edgeSet ⊆ (G.induce R).edgeSet := fun _ hMem => w.edges_subset_edgeSet hMem
      have hCard : w.edgeSet.ncard = w.length := by
        rw [← w.coe_edges_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hw.edges_nodup,
          w.length_edges]
      simpa only [hCard] using Set.ncard_le_ncard hSub
    obtain ⟨S, hS, heS⟩ :=
      h2 V G u v hTF hn heLo heHi hm hα hThree hMap hB hQ hCube hComp hMin hEdge
        ⟨huv, hOrder, hCover, hDu, hMax, hR⟩ hLight hTriple hC4 hPair h4 ⟨a, w, hw, hOdd, hFive, hLen⟩
    exact (not_lt_of_ge heS) (hnHalf S hS)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1
