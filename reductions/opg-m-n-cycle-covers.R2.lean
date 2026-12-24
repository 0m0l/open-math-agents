import OMAStatements.S_opg_m_n_cycle_covers

namespace OMA.R_opg_m_n_cycle_covers_R2

open OMA.S_opg_m_n_cycle_covers SimpleGraph

/-- Subcubic snark-core regime (`4 ≤ |V|`, bridgeless, max degree `≤ 3`, no degree-`1` vertex,
not covered by two binary cycles): every such graph has a `(5, 2)`-cycle-cover. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    (∀ v : V, (G.neighborSet v).ncard ≠ 1) →
    (∀ v : V, (G.neighborSet v).ncard ≤ 3) →
    (∃ v : V, Odd (G.neighborSet v).ncard) →
    (¬ ∃ A B : Finset (Sym2 V), IsBinaryCycle G A ∧ IsBinaryCycle G B ∧
        ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B) →
      ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2

/-- High-degree regime (`4 ≤ |V|`, bridgeless, at least one vertex of degree `≥ 4`, no degree-`1`
vertex, not covered by two binary cycles): every such graph has a `(5, 2)`-cycle-cover. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    (∀ v : V, (G.neighborSet v).ncard ≠ 1) →
    (∃ v : V, 4 ≤ (G.neighborSet v).ncard) →
    (∃ v : V, Odd (G.neighborSet v).ncard) →
    (¬ ∃ A B : Finset (Sym2 V), IsBinaryCycle G A ∧ IsBinaryCycle G B ∧
        ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B) →
      ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2

section

/-- The empty edge set is a binary cycle. -/
private lemma isBinaryCycle_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsBinaryCycle G ∅ :=
  ⟨fun _ he => (Finset.notMem_empty _ he).elim, fun _ => by simp⟩

/-- The symmetric difference of two binary cycles is a binary cycle (`𝔽₂`-cycle-space closure). -/
private lemma isBinaryCycle_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A B : Finset (Sym2 V)}
    (hA : IsBinaryCycle G A) (hB : IsBinaryCycle G B) :
    IsBinaryCycle G (symmDiff A B) := by
  refine ⟨?_, fun v => ?_⟩
  · intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨heA, _⟩ | ⟨heB, _⟩
    · exact hA.1 e heA
    · exact hB.1 e heB
  · let SA : Finset V := Finset.univ.filter fun w => s(v, w) ∈ A
    let SB : Finset V := Finset.univ.filter fun w => s(v, w) ∈ B
    have hset : (Finset.univ.filter fun w => s(v, w) ∈ symmDiff A B) = symmDiff SA SB := by
      ext w
      simp [SA, SB, Finset.mem_symmDiff]
    rw [hset]
    have hcard_sd : (symmDiff SA SB).card + 2 * (SA ∩ SB).card = SA.card + SB.card := by
      have hdisj1 : Disjoint (SA \ SB) (SB \ SA) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      have hsd_eq : symmDiff SA SB = (SA \ SB) ∪ (SB \ SA) := Finset.symmDiff_def SA SB
      have h1 : (SA \ SB).card + (SA ∩ SB).card = SA.card := Finset.card_sdiff_add_card_inter SA SB
      have h2 : (SB \ SA).card + (SB ∩ SA).card = SB.card := Finset.card_sdiff_add_card_inter SB SA
      have hcomm : (SB ∩ SA).card = (SA ∩ SB).card := by rw [Finset.inter_comm]
      rw [hsd_eq, Finset.card_union_of_disjoint hdisj1]
      omega
    rcases hA.2 v with ⟨a, ha⟩
    rcases hB.2 v with ⟨b, hb⟩
    refine ⟨a + b - (SA ∩ SB).card, ?_⟩
    have hSA : SA.card = a + a := ha
    have hSB : SB.card = b + b := hb
    omega

/-- Jaeger's `𝔽₂` cycle-space theorem: if `G.edgeSet` is covered by two binary cycles `A` and `B`
(in particular whenever `G` is Eulerian or admits a nowhere-zero `4`-flow), then
`(A, B, A ∆ B, ∅, ∅)` is a `(5, 2)`-cycle-cover of `G`. -/
private lemma five_two_cover_of_two_binary_cycles {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A B : Finset (Sym2 V)}
    (hA : IsBinaryCycle G A) (hB : IsBinaryCycle G B)
    (hcov : ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B) :
    ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2 := by
  let C : Fin 5 → Finset (Sym2 V) := fun i =>
    match i with
    | ⟨0, _⟩ => A
    | ⟨1, _⟩ => B
    | ⟨2, _⟩ => symmDiff A B
    | ⟨3, _⟩ => ∅
    | ⟨4, _⟩ => ∅
  refine ⟨C, fun i => ?_, fun e he => ?_⟩
  · match i with
    | ⟨0, _⟩ => exact hA
    | ⟨1, _⟩ => exact hB
    | ⟨2, _⟩ => exact isBinaryCycle_symmDiff G hA hB
    | ⟨3, _⟩ => exact isBinaryCycle_empty G
    | ⟨4, _⟩ => exact isBinaryCycle_empty G
  · by_cases heA : e ∈ A <;> by_cases heB : e ∈ B
    · have hfilt : (Finset.univ.filter fun i : Fin 5 => e ∈ C i) = {0, 1} := by
        ext i
        fin_cases i <;> simp [C, Finset.mem_symmDiff, heA, heB]
      rw [hfilt, Finset.card_pair (by decide)]
    · have hfilt : (Finset.univ.filter fun i : Fin 5 => e ∈ C i) = {0, 2} := by
        ext i
        fin_cases i <;> simp [C, Finset.mem_symmDiff, heA, heB]
      rw [hfilt, Finset.card_pair (by decide)]
    · have hfilt : (Finset.univ.filter fun i : Fin 5 => e ∈ C i) = {1, 2} := by
        ext i
        fin_cases i <;> simp [C, Finset.mem_symmDiff, heA, heB]
      rw [hfilt, Finset.card_pair (by decide)]
    · exfalso
      rcases hcov e he with h | h
      · exact heA h
      · exact heB h

/-- A bridgeless graph has no vertex of degree `1`. -/
private lemma deg_ne_one_of_bridgeless {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (v : V) :
    G.degree v ≠ 1 := by
  intro hdeg1
  have hcard1 : (G.neighborFinset v).card = 1 := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg1
  rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw_eq⟩
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (hw_eq ▸ Finset.mem_singleton_self w)
  have he_mem : s(v, w) ∈ G.edgeSet := hvw
  apply hbr s(v, w) he_mem
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  rcases hreach with ⟨p⟩
  cases p with
  | nil => exact G.ne_of_adj hvw rfl
  | @cons _ x _ hadj _ =>
    have hGx : G.Adj v x := hadj.1
    have hne_edge : s(v, x) ≠ s(v, w) := by
      intro heq
      exact hadj.2 ⟨show s(v, x) ∈ ({s(v, w)} : Set (Sym2 V)) by rw [heq]; exact Set.mem_singleton _,
        G.ne_of_adj hGx⟩
    have hx_mem : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hGx
    rw [hw_eq, Finset.mem_singleton] at hx_mem
    exact hne_edge (by rw [hx_mem])

/-- `ncard (G.neighborSet v)` equals `G.degree v`. -/
private lemma ncard_neighborSet_eq_degree {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  simpa [SimpleGraph.coe_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree] using
    (Set.ncard_coe_finset (G.neighborFinset v))

end

theorem main : H1 → H2 → type_of% @OMA.S_opg_m_n_cycle_covers.main := by
  classical
  intro h1 h2 V _ _ G hbr
  by_cases htwo : ∃ A B : Finset (Sym2 V), IsBinaryCycle G A ∧ IsBinaryCycle G B ∧
      ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B
  · rcases htwo with ⟨A, B, hA, hB, hcov⟩
    exact five_two_cover_of_two_binary_cycles G hA hB hcov
  · have hne1 : ∀ v : V, (G.neighborSet v).ncard ≠ 1 := fun v => by
      rw [ncard_neighborSet_eq_degree]
      exact deg_ne_one_of_bridgeless G hbr v
    -- Since `G` is not covered by two binary cycles, `G` cannot be Eulerian (`A = G.edgeFinset, B = ∅`).
    have hodd : ∃ v : V, Odd (G.neighborSet v).ncard := by
      by_contra hall
      push Not at hall
      apply htwo
      refine ⟨G.edgeFinset, ∅, ?_, isBinaryCycle_empty G, fun e he => Or.inl (G.mem_edgeFinset.mpr he)⟩
      refine ⟨fun e he => G.mem_edgeFinset.mp he, fun v => ?_⟩
      have hset : (Finset.univ.filter fun w => s(v, w) ∈ G.edgeFinset) = G.neighborFinset v := by
        ext w; simp [G.mem_neighborFinset, G.mem_edgeFinset, G.mem_edgeSet]
      rw [hset, G.card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree]
      exact Nat.not_odd_iff_even.mp (hall v)
    -- Any graph with an odd-degree vertex and no degree-1 vertex has a vertex of degree `≥ 3`,
    -- hence at least `4` vertices.
    have hcard4 : 4 ≤ Fintype.card V := by
      rcases hodd with ⟨v0, hv0_odd⟩
      have hne1_v0 := hne1 v0
      have hdeg3 : 3 ≤ G.degree v0 := by
        rw [ncard_neighborSet_eq_degree] at hv0_odd hne1_v0
        rcases hv0_odd with ⟨m, hm⟩
        omega
      have hlt : G.degree v0 < Fintype.card V := G.degree_lt_card_verts v0
      omega
    by_cases hsubcubic : ∀ v : V, (G.neighborSet v).ncard ≤ 3
    · exact h1 V G hcard4 hbr hne1 hsubcubic hodd htwo
    · push Not at hsubcubic
      rcases hsubcubic with ⟨v0, hv0⟩
      exact h2 V G hcard4 hbr hne1 ⟨v0, hv0⟩ hodd htwo

end OMA.R_opg_m_n_cycle_covers_R2
