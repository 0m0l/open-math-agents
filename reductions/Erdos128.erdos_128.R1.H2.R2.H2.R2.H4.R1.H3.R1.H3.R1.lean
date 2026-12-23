import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1

/-!
Split the non-three-colorable dense case by the coloring of the remainder
outside a maximum-degree-sum edge. A bipartite remainder gives four
independent blocks. An odd cycle in the remainder separates the other cases
according to whether a four-coloring of the whole graph exists. Each case
retains a fractional cut floor for its block partition.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1

private lemma block_cut_floor {V K : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K)
    (hno : ¬ ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2)
    (w : K → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hm : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x)) :
    (Fintype.card V : ℚ) ^ 2 <
      25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0 := by
  by_contra! hcost
  exact hno (fractional_sparse_half G (w ∘ p) (fun x => hw (p x)) hm hcost)

private lemma remainder_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (ht : G.CliqueFree 3) (huv : G.Adj u v)
    (hp : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    ∀ x ∈ R, (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < R.ncard := by
  classical
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  intro _ x hx
  change x ∈ R at hx
  have hd : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB =>
    ht {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hzA, hzB⟩)
  have hsize : R.ncard + (A.ncard + B.ncard) = Fintype.card V := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (A ∪ B))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_union_eq hd] at h
  let X := G.neighborSet x
  have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
  have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
  have union_card (S T : Set V) :
      (S ∪ T).ncard = S.ncard + (T \ S).ncard := by
    have heq : S ∪ (T \ S) = S ∪ T := by
      ext z
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    rw [← heq, Set.ncard_union_eq Set.disjoint_sdiff_right]
  have ha : 2 * (A.ncard + (X \ A).ncard) < Fintype.card V := by
    rw [← union_card]; exact hp u x (fun h => hxu h.symm)
  have hb : 2 * (B.ncard + (X \ B).ncard) < Fintype.card V := by
    rw [← union_card]; exact hp v x (fun h => hxv h.symm)
  have hUnion : (X \ A) ∪ (X \ B) = X := by
    ext z
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hz
      by_cases hzA : z ∈ A
      · exact Or.inr ⟨hz, fun hzB => Set.disjoint_left.mp hd hzA hzB⟩
      · exact Or.inl ⟨hz, hzA⟩
  have hInter : (X \ A) ∩ (X \ B) = X ∩ R := by
    ext z
    simp only [R, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and]
    tauto
  have hadd := Set.ncard_union_add_ncard_inter (X \ A) (X \ B)
  rw [hUnion, hInter] at hadd
  change X.ncard + (X ∩ R).ncard < R.ncard
  omega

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

/-- Bipartite remainder. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    n*e ≤ 2*(∑ x, d x^2) →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) → ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ 500*(d x+d y) < 361*n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    1000*E R < 43*n^2 →
    (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2*(N a ∪ N b ∪ N c).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
    (∀ x y, ¬ G.Adj x y →
      let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    ∀ r : (G.induce R).Coloring (Fin 2),
      let p : V → Fin 4 := fun x =>
        if hu : G.Adj u x then 0 else if hv : G.Adj v x then 1
        else if r ⟨x, by simp [R, N, SimpleGraph.mem_neighborSet, hu, hv]⟩ = 0 then 2 else 3
    (∀ w : Fin 4 → ℚ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
      ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

/-- Four-colorable graph with an odd cycle in the remainder. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (c : G.Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let p : V → Fin 4 × Fin 3 := fun x => (c x, if G.Adj u x then 0 else if G.Adj v x then 1 else 2)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    n*e ≤ 2*(∑ x, d x^2) →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) → ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ 500*(d x+d y) < 361*n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    1000*E R < 43*n^2 →
    (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2*(N a ∪ N b ∪ N c).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
    (∀ x y, ¬ G.Adj x y →
      let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    Function.Surjective c →
    (∃ a : R, ∃ q : (G.induce R).Walk a a,
      q.IsCycle ∧ Odd q.length ∧ 5 ≤ q.length ∧ q.length ≤ E R) →
    (∀ w : Fin 4 × Fin 3 → ℚ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
      ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

/-- Non-four-colorable graph with an odd cycle in the remainder. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    n*e ≤ 2*(∑ x, d x^2) →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) → ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ 500*(d x+d y) < 361*n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    1000*E R < 43*n^2 →
    (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2*(N a ∪ N b ∪ N c).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
    (∀ x y, ¬ G.Adj x y →
      let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    ¬ G.Colorable 4 →
    (∃ a : R, ∃ q : (G.induce R).Walk a a,
      q.IsCycle ∧ Odd q.length ∧ 5 ≤ q.length ∧ q.length ≤ E R) →
    (∀ z : V,
      let p : V → Fin 3 × Bool := fun x =>
        (if G.Adj u x then 0 else if G.Adj v x then 1 else 2, decide (G.Adj z x))
      ∀ w : Fin 3 × Bool → ℚ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
      ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 V _ G n e hTF hn heLo heHi hD hmom hα hthree hC5 hpair hquad hcub
    hcomp hdeg hmin hsum hedge htriple hC4
  obtain ⟨u, v, huv, hmax, hR⟩ := hedge
  by_contra hno
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  have hrem := remainder_bound G u v hTF huv hpair
  have hLower (x y : V) (hxy : ¬ G.Adj x y) :
      let U := N x ∪ N y
      2 * (n - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard := by
    exact complement_edge_lower_bound G (by omega)
      (fun A hA => Nat.lt_of_not_ge (fun heA => hno ⟨A, hA, heA⟩)) _ (hpair x y hxy).le
  by_cases hbip : (G.induce R).Colorable 2
  · obtain ⟨r⟩ := hbip
    let p : V → Fin 4 := fun x =>
        if hu : G.Adj u x then 0 else if hv : G.Adj v x then 1
        else if r ⟨x, by simp [R, N, SimpleGraph.mem_neighborSet, hu, hv]⟩ = 0 then 2 else 3
    exact hno (h1 V G u v hTF hn heLo heHi hD hmom hα hthree hC5 hpair hquad hcub
      hcomp hdeg hmin hsum huv hmax hR htriple hC4 hrem hLower r (block_cut_floor G p hno))
  · have hRTF : (G.induce R).CliqueFree 3 :=
      (G.cliqueFree_induce_iff R 3).mpr hTF.cliqueFreeOn
    obtain ⟨a, q, hq, hOdd, hFive⟩ := odd_cycle_of_not_two_colorable _ hRTF hbip
    have hLen : q.length ≤ (G.induce R).edgeSet.ncard := by
      have hSub : q.edgeSet ⊆ (G.induce R).edgeSet := fun _ hMem => q.edges_subset_edgeSet hMem
      have hCard : q.edgeSet.ncard = q.length := by
        rw [← q.coe_edges_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hq.edges_nodup,
          q.length_edges]
      simpa only [hCard] using Set.ncard_le_ncard hSub
    by_cases hfour : G.Colorable 4
    · obtain ⟨c⟩ := hfour
      have hsurj : Function.Surjective c := by
        apply SimpleGraph.le_chromaticNumber_iff_forall_surjective.mp _ c
        by_contra! h
        exact hthree (SimpleGraph.chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one h))
      let p : V → Fin 4 × Fin 3 := fun x => (c x, if G.Adj u x then 0 else if G.Adj v x then 1 else 2)
      exact hno (h2 V G u v c hTF hn heLo heHi hD hmom hα hthree hC5 hpair hquad hcub
        hcomp hdeg hmin hsum huv hmax hR htriple hC4 hrem hLower hsurj ⟨a, q, hq, hOdd, hFive, hLen⟩
        (block_cut_floor G p hno))
    · refine hno (h3 V G u v hTF hn heLo heHi hD hmom hα hthree hC5 hpair hquad hcub
        hcomp hdeg hmin hsum huv hmax hR htriple hC4 hrem hLower hfour ⟨a, q, hq, hOdd, hFive, hLen⟩ ?_)
      intro z
      let p : V → Fin 3 × Bool := fun x =>
        (if G.Adj u x then 0 else if G.Adj v x then 1 else 2, decide (G.Adj z x))
      exact block_cut_floor G p hno

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1
