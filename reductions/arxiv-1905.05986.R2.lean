import OMAStatements.S_arxiv_1905_05986

namespace OMA.R_arxiv_1905_05986_R2

def H1 : Prop :=
  ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), (∀ i j, 0 < D i j) →
    (∀ i, ∑ j, D i j + 2 = 2 * n) →
    (∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l) →
    ((∀ i j, D i j ≤ 2) ∨ n ≤ 2 * k + 2) →
    ∃ T : Fin k → SimpleGraph (Fin n),
      (∀ i, OMA.S_arxiv_1905_05986.IsCaterpillar (T i)) ∧
      (∀ i j, OMA.S_arxiv_1905_05986.deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet

def H2 : Prop :=
  ∀ (n : ℕ) (F : Fin 3 → SimpleGraph (Fin n)),
    (∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet) →
    (∀ i, (F i).IsAcyclic) →
    (∀ i v, ((F i).neighborSet v).ncard ≤ 2) →
    (∀ i, 5 ≤ (F i).edgeSet.ncard) →
    ∃ u v : Fin 3 → Fin n, (∀ i, (F i).Adj (u i) (v i)) ∧
      ∀ i l, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l

def H3 : Prop :=
  ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), (∀ i j, 0 < D i j) →
    (∀ i, ∑ j, D i j + 2 = 2 * n) →
    (∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l) →
    6 ≤ k → 2 * k + 3 ≤ n → n ≤ 4 * k - 8 →
    (Finset.univ.filter fun j : Fin n => ∀ i : Fin k, 2 ≤ D i j).card ≤ 2 * k - 5 →
    (∃ i j, 3 ≤ D i j) →
    ∃ T : Fin k → SimpleGraph (Fin n),
      (∀ i, OMA.S_arxiv_1905_05986.IsCaterpillar (T i)) ∧
      (∀ i j, OMA.S_arxiv_1905_05986.deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet

section Helpers

open SimpleGraph

private lemma deg_eq_degree {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (v : Fin n) :
    OMA.S_arxiv_1905_05986.deg T v = T.degree v := by
  have h : ((T.neighborFinset v : Finset (Fin n)) : Set (Fin n)).ncard = (T.neighborFinset v).card :=
    Set.ncard_coe_finset _
  rw [T.coe_neighborFinset v] at h
  exact h

private lemma ncard_edgeSet_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  have h : ((G.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)).ncard = G.edgeFinset.card :=
    Set.ncard_coe_finset _
  rw [G.coe_edgeFinset] at h
  exact h

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  have h : ((G.neighborFinset v : Finset V) : Set V).ncard = (G.neighborFinset v).card :=
    Set.ncard_coe_finset _
  rw [G.coe_neighborFinset v] at h
  exact h

private lemma degree_le_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : G ≤ H) (v : V) : G.degree v ≤ H.degree v := by
  apply Finset.card_le_card
  intro x hx
  rw [SimpleGraph.mem_neighborFinset] at hx ⊢
  exact hle hx

private lemma card_edgeFinset_deleteIncidenceSet_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.edgeFinset.card - G.degree x ≤ (G.deleteIncidenceSet x).edgeFinset.card := by
  rw [G.card_edgeFinset_deleteIncidenceSet x]

private lemma degree_deleteIncidenceSet_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.deleteIncidenceSet x).degree x = 0 := by
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteIncidenceSet_adj] at hy
  exact hy.2.1 rfl

private lemma not_isAcyclic_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : ¬ G.IsAcyclic := by
  intro hacyc
  refine hacyc (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))) ?_
  simp [Walk.isCycle_def, Walk.isTrail_def, hab, hbc, hac, hab.symm, hac.symm]

private lemma not_isAcyclic_of_four_cycle {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : ¬ G.IsAcyclic := by
  intro hacyc
  refine hacyc (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil)))) ?_
  simp [Walk.isCycle_def, Walk.isTrail_def, hab, hac, had, hbc, hbd, hcd,
    hab.symm, hac.symm, had.symm]

private lemma walk_strip_prefix {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {u w : V} (p : G.Walk u w), p.IsPath → (∃ x ∈ p.support, 2 ≤ G.degree x) →
      ∃ (a : V) (q : G.Walk a w), q.IsPath ∧ 2 ≤ G.degree a ∧
        (∀ x ∈ p.support, 2 ≤ G.degree x → x ∈ q.support) := by
  intro u w p hp hex
  induction p with
  | nil =>
    obtain ⟨x, hx, hdeg⟩ := hex
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨_, .nil, hp, hdeg, by simp⟩
  | @cons u v w hadj tail ih =>
    by_cases hdu : 2 ≤ G.degree u
    · exact ⟨u, Walk.cons hadj tail, hp, hdu, fun x hx _ => hx⟩
    · have hex' : ∃ x ∈ tail.support, 2 ≤ G.degree x := by
        obtain ⟨x, hx, hdeg⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact (hdu hdeg).elim
        · exact ⟨x, hx', hdeg⟩
      obtain ⟨a, q, hq, hda, hcov⟩ := ih hp.of_cons hex'
      refine ⟨a, q, hq, hda, fun x hx hdeg => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (hdu hdeg).elim
      · exact hcov x hx' hdeg

private lemma walk_interior_deg_ge_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : V} (q : G.Walk a b) (hq : q.IsPath)
    {x : V} (hx : x ∈ q.support) (hxa : x ≠ a) (hxb : x ≠ b) : 2 ≤ G.degree x := by
  classical
  obtain ⟨q1, q2, hq1, hq2, rfl⟩ := hq.mem_support_iff_exists_append.mp hx
  have h1nil : ¬ q1.Nil := fun hn => hxa hn.eq.symm
  have h2nil : ¬ q2.Nil := fun hn => hxb hn.eq
  have hadj1 : G.Adj x q1.penultimate := (q1.adj_penultimate h1nil).symm
  have hadj2 : G.Adj x q2.snd := q2.adj_snd h2nil
  have hmem1 : q1.penultimate ∈ G.neighborFinset x := (G.mem_neighborFinset x _).mpr hadj1
  have hmem2 : q2.snd ∈ G.neighborFinset x := (G.mem_neighborFinset x _).mpr hadj2
  have hne : q1.penultimate ≠ q2.snd := by
    have hdisj := hq.disjoint_support_of_append h2nil
    intro heq
    have hp1 : q1.penultimate ∈ q1.support := q1.getVert_mem_support (q1.length - 1)
    have hp2 : q2.snd ∈ q2.tail.support := by
      rw [Walk.support_tail_of_not_nil q2 h2nil]
      exact q2.snd_mem_tail_support h2nil
    rw [heq] at hp1
    exact hdisj hp1 hp2
  have hsub : ({q1.penultimate, q2.snd} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

private lemma caterpillar_backbone_path {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (htree : T.IsTree)
    (u₀ w₀ : V) (p₀ : T.Walk u₀ w₀) (hp₀ : p₀.IsPath)
    (hcov : ∀ v, 2 ≤ T.degree v → v ∈ p₀.support)
    (hI : 2 ≤ (Finset.univ.filter fun v => 2 ≤ T.degree v).card) :
    ∃ (α β : V) (p : T.Walk α β),
      α ≠ β ∧ p.IsPath ∧ T.degree α = 1 ∧ T.degree β = 1 ∧
      (∀ v, 2 ≤ T.degree v → v ∈ p.support) ∧
      (∀ v ∈ p.support, v = α ∨ v = β ∨ 2 ≤ T.degree v) ∧
      p.length = (Finset.univ.filter fun v => 2 ≤ T.degree v).card + 1 := by
  have hnonempty : (Finset.univ.filter fun v => 2 ≤ T.degree v).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) hI)
  obtain ⟨v₀, hv₀⟩ := hnonempty
  have hv₀' : 2 ≤ T.degree v₀ := (Finset.mem_filter.mp hv₀).2
  obtain ⟨a, q1, hq1, hda, hcov1⟩ := walk_strip_prefix T p₀ hp₀ ⟨v₀, hcov v₀ hv₀', hv₀'⟩
  have hcov1' : ∀ v, 2 ≤ T.degree v → v ∈ q1.support := fun v hv => hcov1 v (hcov v hv) hv
  obtain ⟨b, q2r, hq2r, hdb, hcov2r⟩ :=
    walk_strip_prefix T q1.reverse hq1.reverse ⟨v₀, by simpa using hcov1' v₀ hv₀', hv₀'⟩
  let q := q2r.reverse
  have hq : q.IsPath := hq2r.reverse
  have hcovq : ∀ v, 2 ≤ T.degree v → v ∈ q.support := by
    intro v hv
    have := hcov2r v (by simpa using hcov1' v hv) hv
    simpa [q] using this
  have hq_sub : Finset.univ.filter (fun v => 2 ≤ T.degree v) ⊆ q.support.toFinset := by
    intro v hv
    rw [List.mem_toFinset]
    exact hcovq v (Finset.mem_filter.mp hv).2
  have hq_sup : q.support.toFinset ⊆ Finset.univ.filter (fun v => 2 ≤ T.degree v) := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    rw [List.mem_toFinset] at hv
    by_cases hva : v = a
    · subst hva; exact hda
    · by_cases hvb : v = b
      · subst hvb; exact hdb
      · exact walk_interior_deg_ge_two T q hq hv hva hvb
  have hq_set_eq : q.support.toFinset = Finset.univ.filter (fun v => 2 ≤ T.degree v) :=
    Finset.Subset.antisymm hq_sup hq_sub
  have hab : a ≠ b := by
    intro heq
    subst heq
    have : q.Nil := Walk.isPath_iff_nil.mp hq
    have hlen1 : q.support.toFinset.card = 1 := by
      simp [Walk.nil_iff_support_eq.mp this]
    rw [hq_set_eq] at hlen1
    omega
  have hα_ex : ∃ α : V, T.Adj α a ∧ α ∉ q.support := by
    by_contra hnone
    push Not at hnone
    have hsub : T.neighborFinset a ⊆ {q.snd} := by
      intro z hz
      rw [Finset.mem_singleton]
      rw [SimpleGraph.mem_neighborFinset] at hz
      exact htree.isAcyclic.eq_snd_of_adj_start hq hz (hnone z hz.symm)
    have : T.degree a ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨α, hαa, hα_not⟩ := hα_ex
  have hβ_ex : ∃ β : V, T.Adj b β ∧ β ∉ q.support := by
    by_contra hnone
    push Not at hnone
    have hsub : T.neighborFinset b ⊆ {q.penultimate} := by
      intro z hz
      rw [Finset.mem_singleton]
      rw [SimpleGraph.mem_neighborFinset] at hz
      exact htree.isAcyclic.eq_penultimate_of_adj_end hq hz (hnone z hz)
    have : T.degree b ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨β, hbβ, hβ_not⟩ := hβ_ex
  have hαβ : α ≠ β := by
    intro heq
    subst heq
    let p1 : T.Walk a b := q
    let p2 : T.Walk a b := Walk.cons hαa.symm (Walk.cons hbβ.symm .nil)
    have hp2 : p2.IsPath := by
      have haα : a ≠ α := hαa.ne.symm
      have hbα : b ≠ α := hbβ.ne
      simp [p2, Walk.isPath_def, hab, haα, hbα.symm]
    have heq_p := Subtype.mk.inj <| (htree.isAcyclic.subsingleton_path a b).elim ⟨p1, hq⟩ ⟨p2, hp2⟩
    have hmem : α ∈ p1.support := by
      rw [heq_p]
      simp [p2]
    exact hα_not hmem
  let p : T.Walk α β := (q.cons hαa).concat hbβ
  have hp : p.IsPath := by
    have h1 : (q.cons hαa).IsPath := hq.cons hα_not
    have hβ_not1 : β ∉ (q.cons hαa).support := by
      simp [Walk.support_cons, hαβ.symm, hβ_not]
    exact h1.concat hβ_not1 hbβ
  have hdegα : T.degree α = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨a, hαa, fun z hαz => ?_⟩
    by_contra hza
    have h2 : 2 ≤ T.degree α := by
      have hsub : ({a, z} : Finset V) ⊆ T.neighborFinset α := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy <;> simp [hy, hαa, hαz]
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair (Ne.symm hza)] at this
    exact hα_not (hcovq α h2)
  have hdegβ : T.degree β = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨b, hbβ.symm, fun z hβz => ?_⟩
    by_contra hzb
    have h2 : 2 ≤ T.degree β := by
      have hsub : ({b, z} : Finset V) ⊆ T.neighborFinset β := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy <;> simp [hy, hbβ.symm, hβz]
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair (Ne.symm hzb)] at this
    exact hβ_not (hcovq β h2)
  refine ⟨α, β, p, hαβ, hp, hdegα, hdegβ, ?_, ?_, ?_⟩
  · intro v hv
    have := hcovq v hv
    simp [p, Walk.support_concat, Walk.support_cons, this]
  · intro v hv
    simp only [p, Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_cons] at hv
    rcases hv with (rfl | hqmem) | hv'
    · exact Or.inl rfl
    · have : v ∈ q.support.toFinset := List.mem_toFinset.mpr hqmem
      rw [hq_set_eq, Finset.mem_filter] at this
      exact Or.inr (Or.inr this.2)
    · rcases hv' with rfl | hv''
      · exact Or.inr (Or.inl rfl)
      · simp at hv''
  · have hlen_q : q.length + 1 = q.support.length := by
      have := q.length_support; omega
    have hcard_q : q.support.toFinset.card = q.support.length :=
      List.toFinset_card_of_nodup hq.support_nodup
    rw [← hq_set_eq, hcard_q]
    simp [p, Walk.length_concat, Walk.length_cons]

private lemma path_graph_props_aux {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hacyc : T.IsAcyclic) :
    ∀ {u v : V} (p : T.Walk u v), p.IsPath → 1 ≤ p.length →
      ∃ P : SimpleGraph V, P ≤ T ∧ P.IsAcyclic ∧
        (∀ x y, P.Adj x y ↔ s(x, y) ∈ p.edges) ∧
        P.edgeSet.ncard = p.length ∧
        (P.neighborSet u).ncard = 1 ∧
        (P.neighborSet v).ncard = 1 ∧
        (∀ x ∈ p.support, x ≠ u → x ≠ v → (P.neighborSet x).ncard = 2) ∧
        (∀ x, x ∉ p.support → (P.neighborSet x).ncard = 0) := by
  intro u v p hp hlen
  induction p with
  | nil => simp at hlen
  | @cons u w v hadj tail ih =>
    classical
    let P : SimpleGraph V := SimpleGraph.fromEdgeSet (Walk.cons hadj tail).edges.toFinset
    have hadj_iff : ∀ x y, P.Adj x y ↔ s(x, y) ∈ (Walk.cons hadj tail).edges := by
      intro x y
      simp only [P, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset]
      exact and_iff_left_of_imp fun h => ((Walk.cons hadj tail).adj_of_mem_edges h).ne
    have hPle : P ≤ T := fun x y h => (Walk.cons hadj tail).adj_of_mem_edges ((hadj_iff x y).mp h)
    have hPacyc : P.IsAcyclic := hacyc.anti hPle
    cases tail with
    | nil =>
      have huw : u ≠ w := hadj.ne
      refine ⟨P, hPle, hPacyc, hadj_iff, ?_, ?_, ?_, ?_, ?_⟩
      · have hedges : P.edgeSet = {s(u, w)} := by
          ext e
          induction e using Sym2.ind with | _ a b =>
          simp only [mem_edgeSet, hadj_iff, Walk.edges_cons, Walk.edges_nil,
            List.mem_singleton, Set.mem_singleton_iff]
        rw [hedges, Set.ncard_singleton]
        simp
      · have hn : P.neighborSet u = {w} := by
          ext y
          simp only [mem_neighborSet, hadj_iff, Walk.edges_cons, Walk.edges_nil,
            List.mem_singleton, Set.mem_singleton_iff]
          rw [Sym2.eq_iff]
          constructor
          · rintro (⟨_, hy⟩ | ⟨hy, _⟩)
            · exact hy
            · exact (huw hy).elim
          · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
        rw [hn, Set.ncard_singleton]
      · have hn : P.neighborSet w = {u} := by
          ext y
          simp only [mem_neighborSet, hadj_iff, Walk.edges_cons, Walk.edges_nil,
            List.mem_singleton, Set.mem_singleton_iff]
          rw [Sym2.eq_iff]
          constructor
          · rintro (⟨hy, _⟩ | ⟨_, hy⟩)
            · exact (huw hy.symm).elim
            · exact hy
          · rintro rfl; exact Or.inr ⟨rfl, rfl⟩
        rw [hn, Set.ncard_singleton]
      · intro x hx hxu hxw
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx'
        · exact (hxu rfl).elim
        · exact (hxw rfl).elim
        · simp at hx'
      · intro x hx
        have hx1 : x ≠ u := fun h => hx (by simp [h])
        have hx2 : x ≠ w := fun h => hx (by simp [h])
        have hn : P.neighborSet x = ∅ := by
          ext y
          simp [mem_neighborSet, hadj_iff, hx1, hx2]
        rw [hn, Set.ncard_empty]
    | @cons _ z _ hadj2 tail2 =>
      let tail := Walk.cons hadj2 tail2
      have htail_len : 1 ≤ tail.length := by simp [tail]
      obtain ⟨Q, hQle, hQacyc, hQadj, hQcard, hQu, hQv, hQint, hQout⟩ := ih hp.of_cons htail_len
      have hu_not : u ∉ tail.support := (Walk.cons_isPath_iff hadj tail).mp hp |>.2
      have hw_not_mem_tail : s(u, w) ∉ tail.edges := fun h =>
        hu_not (tail.fst_mem_support_of_mem_edges h)
      have huv : u ≠ v := fun h => hu_not (h ▸ tail.end_mem_support)
      have hwv : w ≠ v := fun h => by
        subst h
        have hnil := Walk.isPath_iff_nil.mp hp.of_cons
        simp at hnil
      have hPQ : ∀ x y, P.Adj x y ↔ s(x, y) = s(u, w) ∨ Q.Adj x y := by
        intro x y
        rw [hadj_iff, Walk.edges_cons, List.mem_cons, hQadj]
      refine ⟨P, hPle, hPacyc, hadj_iff, ?_, ?_, ?_, ?_, ?_⟩
      · have hedges : P.edgeSet = insert s(u, w) Q.edgeSet := by
          ext e
          induction e using Sym2.ind with | _ a b =>
          simp only [mem_edgeSet, Set.mem_insert_iff, hPQ]
        have hnot : s(u, w) ∉ Q.edgeSet := by
          rw [mem_edgeSet, hQadj]
          exact hw_not_mem_tail
        rw [hedges, Set.ncard_insert_of_notMem hnot (Set.toFinite _), hQcard]
        simp
      · have hn : P.neighborSet u = {w} := by
          ext y
          simp only [mem_neighborSet, hPQ, Set.mem_singleton_iff]
          constructor
          · rintro (hEq | hQ)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, hy⟩ | ⟨hy, _⟩
              · exact hy
              · exact (hadj.ne hy).elim
            · exact (hu_not (tail.fst_mem_support_of_mem_edges ((hQadj _ _).mp hQ))).elim
          · rintro rfl
            exact Or.inl rfl
        rw [hn, Set.ncard_singleton]
      · have hn : P.neighborSet v = Q.neighborSet v := by
          ext y
          simp only [mem_neighborSet, hPQ]
          constructor
          · rintro (hEq | hQ)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (huv h1.symm).elim
              · exact (hwv h1.symm).elim
            · exact hQ
          · exact fun hQ => Or.inr hQ
        rw [hn, hQv]
      · intro x hx hxu hxv
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact (hxu rfl).elim
        · have hxt' : x ∈ tail.support := hxt
          by_cases hxw : x = w
          · rw [hxw]
            have hn : P.neighborSet w = insert u (Q.neighborSet w) := by
              ext y
              simp only [mem_neighborSet, hPQ, Set.mem_insert_iff]
              constructor
              · rintro (hEq | hQ)
                · rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact (hadj.ne h1.symm).elim
                  · exact Or.inl h2
                · exact Or.inr hQ
              · rintro (rfl | hQ)
                · exact Or.inl Sym2.eq_swap
                · exact Or.inr hQ
            have huQ : u ∉ Q.neighborSet w := by
              rw [mem_neighborSet, hQadj]
              intro hmem
              exact hu_not (tail.snd_mem_support_of_mem_edges hmem)
            rw [hn, Set.ncard_insert_of_notMem huQ (Set.toFinite _), hQu]
          · have hn : P.neighborSet x = Q.neighborSet x := by
              ext y
              simp only [mem_neighborSet, hPQ]
              constructor
              · rintro (hEq | hQ)
                · rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact (hxu h1).elim
                  · exact (hxw h1).elim
                · exact hQ
              · exact fun hQ => Or.inr hQ
            rw [hn]
            exact hQint x hxt' hxw hxv
      · intro x hx
        have hxu : x ≠ u := fun h => hx (by simp [h])
        have hxt : x ∉ tail.support := fun h => hx (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ h)
        have hxw : x ≠ w := fun h => hxt (h ▸ tail.start_mem_support)
        have hn : P.neighborSet x = Q.neighborSet x := by
          ext y
          simp only [mem_neighborSet, hPQ]
          constructor
          · rintro (hEq | hQ)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (hxu h1).elim
              · exact (hxw h1).elim
            · exact hQ
          · exact fun hQ => Or.inr hQ
        rw [hn]
        exact hQout x hxt

private lemma caterpillar_extended_backbone {n : ℕ} (T : SimpleGraph (Fin n))
    (hcat : OMA.S_arxiv_1905_05986.IsCaterpillar T)
    (hI : 2 ≤ (Finset.univ.filter fun v => 2 ≤ OMA.S_arxiv_1905_05986.deg T v).card) :
    ∃ (α β : Fin n) (p : T.Walk α β) (P : SimpleGraph (Fin n)),
      α ≠ β ∧ p.IsPath ∧ (∀ x y, P.Adj x y ↔ s(x, y) ∈ p.edges) ∧
      (∀ v, 2 ≤ OMA.S_arxiv_1905_05986.deg T v → v ∈ p.support) ∧
      P ≤ T ∧ P.IsAcyclic ∧
      (∀ [DecidableRel P.Adj], P.edgeFinset.card =
        (Finset.univ.filter fun v => 2 ≤ OMA.S_arxiv_1905_05986.deg T v).card + 1) ∧
      OMA.S_arxiv_1905_05986.deg T α = 1 ∧ OMA.S_arxiv_1905_05986.deg T β = 1 ∧
      (∀ [DecidableRel P.Adj], P.degree α = 1 ∧ P.degree β = 1) ∧
      (∀ [DecidableRel P.Adj] v, P.degree v ≤ 2) ∧
      (∀ [DecidableRel P.Adj] v, 2 ≤ OMA.S_arxiv_1905_05986.deg T v → P.degree v = 2) := by
  classical
  obtain ⟨htree, u₀, w₀, p₀, hp₀, hcov⟩ := hcat
  simp_rw [deg_eq_degree] at hI hcov ⊢
  obtain ⟨α, β, p, hαβ, hp, hdegα, hdegβ, hpcov, hpvert, hplen⟩ :=
    caterpillar_backbone_path T htree u₀ w₀ p₀ hp₀ hcov hI
  have h1len : 1 ≤ p.length := by rw [hplen]; omega
  obtain ⟨P, hPle, hPacyc, hPadj, hPcard, hPα, hPβ, hPint, hPout⟩ :=
    path_graph_props_aux htree.isAcyclic p hp h1len
  refine ⟨α, β, p, P, hαβ, hp, hPadj, hpcov, hPle, hPacyc, ?_, hdegα, hdegβ, ?_, ?_, ?_⟩
  · intro inst
    rw [← ncard_edgeSet_eq_card, hPcard, hplen]
  · intro inst
    rw [← ncard_neighborSet_eq_degree, hPα, ← ncard_neighborSet_eq_degree, hPβ]
    exact ⟨rfl, rfl⟩
  · intro inst v
    rw [← ncard_neighborSet_eq_degree]
    by_cases hv : v ∈ p.support
    · by_cases hvα : v = α
      · subst hvα; rw [hPα]; omega
      · by_cases hvβ : v = β
        · subst hvβ; rw [hPβ]; omega
        · rw [hPint v hv hvα hvβ]
    · rw [hPout v hv]; omega
  · intro inst v hv
    rw [← ncard_neighborSet_eq_degree]
    have hvsup : v ∈ p.support := hpcov v hv
    have hvα : v ≠ α := fun h => by subst h; omega
    have hvβ : v ≠ β := fun h => by subst h; omega
    exact hPint v hvsup hvα hvβ

private lemma subwalk_edge_split {V : Type*} {G : SimpleGraph V} :
    ∀ {u v x y : V} (p : G.Walk u v), p.IsPath → s(x, y) ∈ p.edges →
      ∃ (x' y' : V) (hxy : G.Adj x' y') (p₁ : G.Walk u x') (p₂ : G.Walk y' v),
        s(x', y') = s(x, y) ∧ p = (p₁.append hxy.toWalk).append p₂ ∧
        s(x', y') ∉ p₁.edges ∧ s(x', y') ∉ p₂.edges ∧
        p₁.support.Disjoint p₂.support ∧
        (∀ z, z ∈ p.support ↔ z ∈ p₁.support ∨ z ∈ p₂.support) := by
  intro u v x y p hp hedge
  have hadj : G.Adj x y := p.adj_of_mem_edges hedge
  have hsub := (Walk.isSubwalk_toWalk_iff_mem_edges hadj).mpr hedge
  rcases hsub with ⟨p₁, p₂, rfl⟩ | ⟨p₁, p₂, rfl⟩
  · have hed := hp.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_append] at hed
    have hnot1 : s(x, y) ∉ p₁.edges := by
      have hed1 := (List.nodup_append.mp hed).1
      have hdisj := List.disjoint_of_nodup_append hed1
      exact fun hm => hdisj hm (by simp)
    have hnot2 : s(x, y) ∉ p₂.edges := by
      have hdisj := List.disjoint_of_nodup_append hed
      exact fun hm => hdisj (by simp) hm
    have hsup_eq : ((p₁.append hadj.toWalk).append p₂).support = p₁.support ++ p₂.support := by
      rw [Walk.support_append, Walk.support_append]
      cases p₂ with
      | nil => simp
      | cons h2 t2 => simp
    have hsup_nodup : (p₁.support ++ p₂.support).Nodup := by
      rw [← hsup_eq]
      exact hp.support_nodup
    exact ⟨x, y, hadj, p₁, p₂, rfl, rfl, hnot1, hnot2,
      List.disjoint_of_nodup_append hsup_nodup,
      fun z => by rw [hsup_eq, List.mem_append]⟩
  · have hed := hp.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_append] at hed
    have hnot1 : s(y, x) ∉ p₁.edges := by
      have hed1 := (List.nodup_append.mp hed).1
      have hdisj := List.disjoint_of_nodup_append hed1
      exact fun hm => hdisj hm (by simp)
    have hnot2 : s(y, x) ∉ p₂.edges := by
      have hdisj := List.disjoint_of_nodup_append hed
      exact fun hm => hdisj (by simp) hm
    have hsup_eq : ((p₁.append hadj.symm.toWalk).append p₂).support = p₁.support ++ p₂.support := by
      rw [Walk.support_append, Walk.support_append]
      cases p₂ with
      | nil => simp
      | cons h2 t2 => simp
    have hsup_nodup : (p₁.support ++ p₂.support).Nodup := by
      rw [← hsup_eq]
      exact hp.support_nodup
    exact ⟨y, x, hadj.symm, p₁, p₂, Sym2.eq_swap, rfl, hnot1, hnot2,
      List.disjoint_of_nodup_append hsup_nodup,
      fun z => by rw [hsup_eq, List.mem_append]⟩

private lemma walk_lift_avoiding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (e₀ : Sym2 V)
    (hf : ∀ u v, G.Adj u v → s(u, v) ≠ e₀ → H.Adj (f u) (f v)) :
    ∀ {a b : V} (q : G.Walk a b), e₀ ∉ q.edges →
      ∃ q' : H.Walk (f a) (f b), q'.support = q.support.map f := by
  intro a b q hq
  induction q with
  | nil => exact ⟨.nil, by simp⟩
  | @cons u v w hadj tail ih =>
    have hne : s(u, v) ≠ e₀ := fun h => hq (by simp [h])
    have htl : e₀ ∉ tail.edges := fun h => hq (by simp [h])
    obtain ⟨q', hq'⟩ := ih htl
    exact ⟨Walk.cons (hf u v hadj hne) q', by simp [hq']⟩

private lemma walk_reachable_lift_subdivide {m : ℕ} {T' : SimpleGraph (Fin m)}
    {x₀ y₀ : Fin m} (v : Fin (m + 1)) :
    let f := Fin.succAboveEmb v
    let T : SimpleGraph (Fin (m + 1)) :=
      ((T'.map f).deleteEdges {s(f x₀, f y₀)}) ⊔
        SimpleGraph.edge v (f x₀) ⊔ SimpleGraph.edge v (f y₀)
    ∀ {a b : Fin m}, T'.Walk a b → b = x₀ → T.Reachable (f a) v := by
  intro f T a b q hb
  have hvx : T.Adj (f x₀) v := Or.inl (Or.inr (by
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inr ⟨rfl, rfl⟩, v.succAbove_ne x₀⟩))
  have hvy : T.Adj (f y₀) v := Or.inr (by
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inr ⟨rfl, rfl⟩, v.succAbove_ne y₀⟩)
  induction q with
  | nil => subst hb; exact hvx.reachable
  | @cons a c _ hadj tail ih =>
    by_cases he : s(a, c) = s(x₀, y₀)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact hvx.reachable
      · rw [h1]; exact hvy.reachable
    · have hadjT : T.Adj (f a) (f c) := by
        refine Or.inl (Or.inl ?_)
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.map_adj]
        refine ⟨⟨a, c, hadj, rfl, rfl⟩, ?_⟩
        intro hmem
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        apply he
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [f.injective h1, f.injective h2]
        · rw [f.injective h1, f.injective h2, Sym2.eq_swap]
      exact hadjT.reachable.trans (ih hb)

private lemma caterpillar_subdivide_edge {m : ℕ} (T' : SimpleGraph (Fin m))
    (hcat : OMA.S_arxiv_1905_05986.IsCaterpillar T')
    {α β : Fin m} (p : T'.Walk α β) (hp : p.IsPath)
    (hcov : ∀ z, 2 ≤ OMA.S_arxiv_1905_05986.deg T' z → z ∈ p.support)
    {x₀ y₀ : Fin m} (hedge : s(x₀, y₀) ∈ p.edges) (v : Fin (m + 1)) :
    ∃ T : SimpleGraph (Fin (m + 1)),
      OMA.S_arxiv_1905_05986.IsCaterpillar T ∧
      OMA.S_arxiv_1905_05986.deg T v = 2 ∧
      (∀ z : Fin m, OMA.S_arxiv_1905_05986.deg T (v.succAbove z) =
        OMA.S_arxiv_1905_05986.deg T' z) ∧
      T.edgeSet ⊆ ((Fin.succAboveEmb v).sym2Map '' T'.edgeSet) ∪
        {s(v, v.succAbove x₀), s(v, v.succAbove y₀)} := by
  classical
  obtain ⟨htree, _, _, _, _, _⟩ := hcat
  obtain ⟨x, y, hxy, p₁, p₂, hsym, rfl, hnot1, hnot2, hdisj_sup, hsup_iff⟩ :=
    subwalk_edge_split p hp hedge
  let f := Fin.succAboveEmb v
  let G₀ := T'.map f
  let T : SimpleGraph (Fin (m + 1)) :=
    (G₀.deleteEdges {s(f x, f y)}) ⊔ SimpleGraph.edge v (f x) ⊔ SimpleGraph.edge v (f y)
  have hvx : v ≠ f x := (v.succAbove_ne x).symm
  have hvy : v ≠ f y := (v.succAbove_ne y).symm
  have hfx_ne_fy : f x ≠ f y := f.injective.ne hxy.ne
  have hT_v_x : T.Adj v (f x) := Or.inl (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, hvx⟩))
  have hT_v_y : T.Adj v (f y) := Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, hvy⟩)
  have hT_adj_iff : ∀ a b, T.Adj a b ↔
      (G₀.Adj a b ∧ s(a, b) ≠ s(f x, f y)) ∨ s(a, b) = s(v, f x) ∨ s(a, b) = s(v, f y) := by
    intro a b
    simp only [T, sup_adj, deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.adj_edge]
    constructor
    · rintro ((⟨hG, hne⟩ | ⟨he, _⟩) | ⟨he, _⟩)
      · exact Or.inl ⟨hG, hne⟩
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)
    · rintro (⟨hG, hne⟩ | he | he)
      · exact Or.inl (Or.inl ⟨hG, hne⟩)
      · have hne : a ≠ b := by
          intro hab; subst hab
          rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hvx (h1.symm.trans h2)
          · exact hvx (h2.symm.trans h1)
        exact Or.inl (Or.inr ⟨he.symm, hne⟩)
      · have hne : a ≠ b := by
          intro hab; subst hab
          rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hvy (h1.symm.trans h2)
          · exact hvy (h2.symm.trans h1)
        exact Or.inr ⟨he.symm, hne⟩
  have hT_edgeSet : T.edgeSet = (G₀.edgeSet \ {s(f x, f y)}) ∪ {s(v, f x), s(v, f y)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, hT_adj_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_insert_iff]
  have hfx_fy_mem : s(f x, f y) ∈ G₀.edgeSet := by
    rw [mem_edgeSet, SimpleGraph.map_adj]
    exact ⟨x, y, hxy, rfl, rfl⟩
  have hv_not_mem_G₀ : ∀ z, ¬ G₀.Adj v z := by
    intro z hz
    rw [SimpleGraph.map_adj] at hz
    obtain ⟨u', _, _, hu', _⟩ := hz
    exact (v.succAbove_ne u') hu'
  have hv_not_fx : s(v, f x) ∉ G₀.edgeSet := fun h => hv_not_mem_G₀ (f x) h
  have hv_not_fy : s(v, f y) ∉ G₀.edgeSet := fun h => hv_not_mem_G₀ (f y) h
  have hconn : T.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hreach_v : ∀ z : Fin (m + 1), T.Reachable z v := by
      intro z
      by_cases hzv : z = v
      · subst hzv; exact SimpleGraph.Reachable.refl z
      · obtain ⟨z', rfl⟩ := Fin.exists_succAbove_eq hzv
        obtain ⟨q⟩ := htree.connected z' x
        exact walk_reachable_lift_subdivide v q rfl
    exact (hreach_v a).trans (hreach_v b).symm
  have hcard : Nat.card T.edgeSet + 1 = Nat.card (Fin (m + 1)) := by
    have hG₀_card : G₀.edgeFinset.card = T'.edgeFinset.card := by
      rw [← ncard_edgeSet_eq_card, ← ncard_edgeSet_eq_card]
      simp only [G₀, SimpleGraph.edgeSet_map]
      exact Set.ncard_image_of_injective _ f.sym2Map.injective
    have hT'_card : T'.edgeFinset.card + 1 = m := by
      simpa using htree.card_edgeFinset
    have hm2 : 2 ≤ m := by
      have : ({x, y} : Finset (Fin m)).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      rw [Finset.card_pair hxy.ne, Fintype.card_fin] at this
      exact this
    have h1 : s(v, f y) ∉ G₀.edgeFinset.erase s(f x, f y) := by
      simp [hv_not_fy]
    have h2 : s(v, f x) ∉ insert s(v, f y) (G₀.edgeFinset.erase s(f x, f y)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, mem_edgeFinset]
      rintro (heq | ⟨_, hm⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hxy'⟩ | ⟨hvy', _⟩
        · exact hfx_ne_fy hxy'
        · exact hvy hvy'
      · exact hv_not_fx hm
    have herase : (G₀.edgeFinset.erase s(f x, f y)).card = G₀.edgeFinset.card - 1 :=
      Finset.card_erase_of_mem (mem_edgeFinset.mpr hfx_fy_mem)
    have hT_ncard : T.edgeSet.ncard =
        (insert s(v, f x) (insert s(v, f y) (G₀.edgeFinset.erase s(f x, f y)))).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext e
      simp only [hT_edgeSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase, mem_edgeFinset]
      tauto
    rw [Nat.card_coe_set_eq, hT_ncard, Nat.card_eq_fintype_card,
      Fintype.card_fin, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h1, herase, hG₀_card]
    omega
  have hT_tree : T.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  have h_lift_adj : ∀ u w, T'.Adj u w → s(u, w) ≠ s(x, y) → T.Adj (f u) (f w) := by
    intro u w huw hne
    rw [hT_adj_iff]
    refine Or.inl ⟨(SimpleGraph.map_adj _ _ _ _).mpr ⟨u, w, huw, rfl, rfl⟩, fun hmem => ?_⟩
    rw [Sym2.eq_iff] at hmem
    apply hne
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [f.injective h1, f.injective h2]
    · rw [f.injective h1, f.injective h2, Sym2.eq_swap]
  obtain ⟨q₁, hq₁_sup⟩ := walk_lift_avoiding f s(x, y) h_lift_adj p₁ hnot1
  obtain ⟨q₂, hq₂_sup⟩ := walk_lift_avoiding f s(x, y) h_lift_adj p₂ hnot2
  let p_new : T.Walk (f α) (f β) := q₁.append (Walk.cons hT_v_x.symm (Walk.cons hT_v_y q₂))
  have hp_new_sup : p_new.support = p₁.support.map f ++ v :: p₂.support.map f := by
    simp [p_new, Walk.support_append, hq₁_sup, hq₂_sup]
  have hdeg_v : OMA.S_arxiv_1905_05986.deg T v = 2 := by
    have hn : T.neighborFinset v = {f x, f y} := by
      ext z
      simp only [mem_neighborFinset, hT_adj_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hG, _⟩ | hEq | hEq)
        · exact (hv_not_mem_G₀ z hG).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h2
          · exact (hvx h1).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact (hvy h1).elim
      · rintro (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rw [deg_eq_degree, SimpleGraph.degree, hn, Finset.card_pair hfx_ne_fy]
  have hdeg_z : ∀ z : Fin m,
      OMA.S_arxiv_1905_05986.deg T (v.succAbove z) = OMA.S_arxiv_1905_05986.deg T' z := by
    intro z
    have hG₀_deg : G₀.degree (f z) = T'.degree z := by
      rw [← ncard_neighborSet_eq_degree, ← ncard_neighborSet_eq_degree]
      simp only [G₀, SimpleGraph.neighborSet_map]
      exact Set.ncard_image_of_injective _ f.injective
    rw [deg_eq_degree, deg_eq_degree, ← hG₀_deg]
    change T.degree (f z) = G₀.degree (f z)
    by_cases hzx : z = x
    · rw [hzx]
      have hn : T.neighborFinset (f x) = insert v (G₀.neighborFinset (f x) \ {f y}) := by
        ext u
        simp only [mem_neighborFinset, hT_adj_iff, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_singleton]
        constructor
        · rintro (⟨hG, hne⟩ | hEq | hEq)
          · refine Or.inr ⟨hG, fun huy => hne ?_⟩
            rw [huy]
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (hvx h1.symm).elim
            · exact Or.inl h2
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hvx h1.symm).elim
            · exact (hfx_ne_fy h1).elim
        · rintro (rfl | ⟨hG, huy⟩)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · refine Or.inl ⟨hG, fun h => ?_⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact huy h2
            · exact hfx_ne_fy h1
      have hv_not : v ∉ G₀.neighborFinset (f x) \ {f y} := fun h =>
        hv_not_mem_G₀ (f x) ((G₀.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1).symm
      have hfy_in : f y ∈ G₀.neighborFinset (f x) :=
        (G₀.mem_neighborFinset _ _).mpr ((SimpleGraph.map_adj _ _ _ _).mpr ⟨x, y, hxy, rfl, rfl⟩)
      rw [SimpleGraph.degree, SimpleGraph.degree, hn, Finset.card_insert_of_notMem hv_not,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hfy_in),
        Finset.card_singleton]
      have hpos_G₀ : 1 ≤ (G₀.neighborFinset (f x)).card := Finset.card_pos.mpr ⟨f y, hfy_in⟩
      omega
    · by_cases hzy : z = y
      · rw [hzy]
        have hn : T.neighborFinset (f y) = insert v (G₀.neighborFinset (f y) \ {f x}) := by
          ext u
          simp only [mem_neighborFinset, hT_adj_iff, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_singleton]
          constructor
          · rintro (⟨hG, hne⟩ | hEq | hEq)
            · refine Or.inr ⟨hG, fun hux => hne ?_⟩
              rw [hux, Sym2.eq_swap]
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (hvy h1.symm).elim
              · exact (hfx_ne_fy h1.symm).elim
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (hvy h1.symm).elim
              · exact Or.inl h2
          · rintro (rfl | ⟨hG, hux⟩)
            · exact Or.inr (Or.inr Sym2.eq_swap)
            · refine Or.inl ⟨hG, fun h => ?_⟩
              rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hfx_ne_fy h1.symm
              · exact hux h2
        have hv_not : v ∉ G₀.neighborFinset (f y) \ {f x} := fun h =>
          hv_not_mem_G₀ (f y) ((G₀.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1).symm
        have hfx_in : f x ∈ G₀.neighborFinset (f y) :=
          (G₀.mem_neighborFinset _ _).mpr ((SimpleGraph.map_adj _ _ _ _).mpr ⟨y, x, hxy.symm, rfl, rfl⟩)
        rw [SimpleGraph.degree, SimpleGraph.degree, hn, Finset.card_insert_of_notMem hv_not,
          Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hfx_in),
          Finset.card_singleton]
        have hpos_G₀ : 1 ≤ (G₀.neighborFinset (f y)).card := Finset.card_pos.mpr ⟨f x, hfx_in⟩
        omega
      · have hn : T.neighborFinset (f z) = G₀.neighborFinset (f z) := by
          ext u
          simp only [mem_neighborFinset, hT_adj_iff]
          constructor
          · rintro (⟨hG, _⟩ | hEq | hEq)
            · exact hG
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (v.succAbove_ne z h1).elim
              · exact (hzx (f.injective h1)).elim
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (v.succAbove_ne z h1).elim
              · exact (hzy (f.injective h1)).elim
          · intro hG
            refine Or.inl ⟨hG, fun h => ?_⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hzx (f.injective h1)
            · exact hzy (f.injective h1)
        rw [SimpleGraph.degree, SimpleGraph.degree, hn]
  have hp_new_path : p_new.IsPath := by
    rw [Walk.isPath_def, hp_new_sup]
    have hnodup_p : (p₁.support ++ p₂.support).Nodup := by
      have := hp.support_nodup
      rwa [show ((p₁.append hxy.toWalk).append p₂).support = p₁.support ++ p₂.support from by
        rw [Walk.support_append, Walk.support_append]
        cases p₂ with | nil => simp | cons h2 t2 => simp] at this
    have hn1 : (p₁.support.map f).Nodup := (List.nodup_append.mp hnodup_p).1.map f.injective
    have hn2 : (p₂.support.map f).Nodup := (List.nodup_append.mp hnodup_p).2.1.map f.injective
    have hv_n2 : v ∉ p₂.support.map f := by
      intro h
      obtain ⟨a, _, ha⟩ := List.mem_map.mp h
      exact v.succAbove_ne a ha
    have hv_n1 : v ∉ p₁.support.map f := by
      intro h
      obtain ⟨a, _, ha⟩ := List.mem_map.mp h
      exact v.succAbove_ne a ha
    have hdisj_f : (p₁.support.map f).Disjoint (v :: p₂.support.map f) := by
      intro z hz1 hz2
      rcases List.mem_cons.mp hz2 with rfl | hz2'
      · exact hv_n1 hz1
      · rcases List.mem_map.mp hz1 with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hz2' with ⟨b, hb, hab⟩
        rw [← f.injective hab] at ha
        exact hdisj_sup ha hb
    exact List.nodup_append.mpr ⟨hn1, List.nodup_cons.mpr ⟨hv_n2, hn2⟩,
      fun a ha b hb h => hdisj_f ha (h ▸ hb)⟩
  refine ⟨T, ⟨hT_tree, f α, f β, p_new, hp_new_path, ?_⟩, hdeg_v, hdeg_z, ?_⟩
  · intro z hz
    by_cases hzv : z = v
    · subst hzv; rw [hp_new_sup]; simp
    · obtain ⟨z', rfl⟩ := Fin.exists_succAbove_eq hzv
      rw [hdeg_z] at hz
      have hz' := hcov z' hz
      rw [hsup_iff] at hz'
      rw [hp_new_sup, List.mem_append]
      rcases hz' with h1 | h2
      · exact Or.inl (List.mem_map_of_mem h1)
      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem h2))
  · intro e he
    rw [hT_edgeSet] at he
    rcases he with ⟨heG₀, _⟩ | hepair
    · left
      dsimp only [G₀] at heG₀
      rw [SimpleGraph.edgeSet_map] at heG₀
      exact heG₀
    · right
      have : s(v, f x) = s(v, f x₀) ∧ s(v, f y) = s(v, f y₀) ∨
          s(v, f x) = s(v, f y₀) ∧ s(v, f y) = s(v, f x₀) := by
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hepair with rfl | rfl <;> [exact Or.inl h1; exact Or.inr h2]
      · rcases hepair with rfl | rfl <;> [exact Or.inr h1; exact Or.inl h2]

private lemma caterpillar_attach_leaf {m : ℕ} (T' : SimpleGraph (Fin m))
    (hcat : OMA.S_arxiv_1905_05986.IsCaterpillar T')
    (w : Fin m) (hw : 2 ≤ OMA.S_arxiv_1905_05986.deg T' w) (v : Fin (m + 1)) :
    ∃ T : SimpleGraph (Fin (m + 1)),
      OMA.S_arxiv_1905_05986.IsCaterpillar T ∧
      OMA.S_arxiv_1905_05986.deg T v = 1 ∧
      OMA.S_arxiv_1905_05986.deg T (v.succAbove w) = OMA.S_arxiv_1905_05986.deg T' w + 1 ∧
      (∀ z : Fin m, z ≠ w → OMA.S_arxiv_1905_05986.deg T (v.succAbove z) =
        OMA.S_arxiv_1905_05986.deg T' z) ∧
      T.edgeSet ⊆ ((Fin.succAboveEmb v).sym2Map '' T'.edgeSet) ∪ {s(v, v.succAbove w)} := by
  classical
  obtain ⟨htree, u₀, w₀, p₀, hp₀, hcov⟩ := hcat
  let f := Fin.succAboveEmb v
  let G₀ := T'.map f
  let T : SimpleGraph (Fin (m + 1)) := G₀ ⊔ SimpleGraph.edge v (f w)
  have hvw : v ≠ f w := (v.succAbove_ne w).symm
  have hT_vw : T.Adj v (f w) := Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hvw⟩)
  have hv_not_G₀ : ∀ z, ¬ G₀.Adj v z := by
    intro z hz
    rw [SimpleGraph.map_adj] at hz
    obtain ⟨u', _, _, hu', _⟩ := hz
    exact v.succAbove_ne u' hu'
  have hT_adj_iff : ∀ a b, T.Adj a b ↔ G₀.Adj a b ∨ s(a, b) = s(v, f w) := by
    intro a b
    simp only [T, sup_adj, SimpleGraph.adj_edge]
    constructor
    · rintro (hG | ⟨he, _⟩)
      · exact Or.inl hG
      · exact Or.inr he.symm
    · rintro (hG | he)
      · exact Or.inl hG
      · have hne : a ≠ b := by
          intro hab; subst hab
          rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hvw (h1.symm.trans h2)
          · exact hvw (h2.symm.trans h1)
        exact Or.inr ⟨he.symm, hne⟩
  have hT_edgeSet : T.edgeSet = G₀.edgeSet ∪ {s(v, f w)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, hT_adj_iff, Set.mem_union, Set.mem_singleton_iff]
  have hconn : T.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hreach_v : ∀ z : Fin (m + 1), T.Reachable z v := by
      intro z
      by_cases hzv : z = v
      · subst hzv; exact SimpleGraph.Reachable.refl z
      · obtain ⟨z', rfl⟩ := Fin.exists_succAbove_eq hzv
        obtain ⟨q⟩ := htree.connected z' w
        have hq' : T.Walk (f z') (f w) :=
          q.map ⟨f, fun hadj => Or.inl ((SimpleGraph.map_adj _ _ _ _).mpr ⟨_, _, hadj, rfl, rfl⟩)⟩
        exact hq'.reachable.trans hT_vw.symm.reachable
    exact (hreach_v a).trans (hreach_v b).symm
  have hcard : Nat.card T.edgeSet + 1 = Nat.card (Fin (m + 1)) := by
    have hG₀_card : G₀.edgeFinset.card = T'.edgeFinset.card := by
      rw [← ncard_edgeSet_eq_card, ← ncard_edgeSet_eq_card]
      simp only [G₀, SimpleGraph.edgeSet_map]
      exact Set.ncard_image_of_injective _ f.sym2Map.injective
    have hT'_card : T'.edgeFinset.card + 1 = m := by
      simpa using htree.card_edgeFinset
    have hT_ncard : T.edgeSet.ncard = (insert s(v, f w) G₀.edgeFinset).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext e
      simp only [hT_edgeSet, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_insert, mem_edgeFinset]
      tauto
    have hnot : s(v, f w) ∉ G₀.edgeFinset := fun h =>
      hv_not_G₀ (f w) (SimpleGraph.mem_edgeFinset.mp h)
    rw [Nat.card_coe_set_eq, hT_ncard, Nat.card_eq_fintype_card,
      Fintype.card_fin, Finset.card_insert_of_notMem hnot, hG₀_card]
    omega
  have hT_tree : T.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  have hdeg_v : OMA.S_arxiv_1905_05986.deg T v = 1 := by
    have hn : T.neighborFinset v = {f w} := by
      ext z
      simp only [mem_neighborFinset, hT_adj_iff, Finset.mem_singleton]
      constructor
      · rintro (hG | hEq)
        · exact (hv_not_G₀ z hG).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact (hvw h1).elim
      · rintro rfl; exact Or.inr rfl
    rw [deg_eq_degree, SimpleGraph.degree, hn, Finset.card_singleton]
  have hG₀_deg : ∀ z, G₀.degree (f z) = T'.degree z := by
    intro z
    rw [← ncard_neighborSet_eq_degree, ← ncard_neighborSet_eq_degree]
    simp only [G₀, SimpleGraph.neighborSet_map]
    exact Set.ncard_image_of_injective _ f.injective
  have hdeg_w : OMA.S_arxiv_1905_05986.deg T (f w) = OMA.S_arxiv_1905_05986.deg T' w + 1 := by
    have hn : T.neighborFinset (f w) = insert v (G₀.neighborFinset (f w)) := by
      ext z
      simp only [mem_neighborFinset, hT_adj_iff, Finset.mem_insert]
      constructor
      · rintro (hG | hEq)
        · exact Or.inr hG
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hvw h1.symm).elim
          · exact Or.inl h2
      · rintro (rfl | hG)
        · exact Or.inr Sym2.eq_swap
        · exact Or.inl hG
    have hv_not : v ∉ G₀.neighborFinset (f w) := fun h =>
      hv_not_G₀ (f w) ((G₀.mem_neighborFinset _ _).mp h).symm
    rw [deg_eq_degree, deg_eq_degree, ← hG₀_deg]
    change T.degree (f w) = G₀.degree (f w) + 1
    rw [SimpleGraph.degree, SimpleGraph.degree, hn, Finset.card_insert_of_notMem hv_not]
  have hdeg_ne : ∀ z : Fin m, z ≠ w →
      OMA.S_arxiv_1905_05986.deg T (f z) = OMA.S_arxiv_1905_05986.deg T' z := by
    intro z hzw
    have hn : T.neighborFinset (f z) = G₀.neighborFinset (f z) := by
      ext u
      simp only [mem_neighborFinset, hT_adj_iff]
      constructor
      · rintro (hG | hEq)
        · exact hG
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (v.succAbove_ne z h1).elim
          · exact (hzw (f.injective h1)).elim
      · exact fun hG => Or.inl hG
    rw [deg_eq_degree, deg_eq_degree, ← hG₀_deg]
    change T.degree (f z) = G₀.degree (f z)
    rw [SimpleGraph.degree, SimpleGraph.degree, hn]
  let hom : T' →g T :=
    ⟨f, fun hadj => Or.inl ((SimpleGraph.map_adj _ _ _ _).mpr ⟨_, _, hadj, rfl, rfl⟩)⟩
  let p_new : T.Walk (f u₀) (f w₀) := p₀.map hom
  have hp_new_path : p_new.IsPath := hp₀.map f.injective
  refine ⟨T, ⟨hT_tree, f u₀, f w₀, p_new, hp_new_path, ?_⟩, hdeg_v, hdeg_w, hdeg_ne, ?_⟩
  · intro z hz
    by_cases hzv : z = v
    · subst hzv; rw [hdeg_v] at hz; omega
    · obtain ⟨z', rfl⟩ := Fin.exists_succAbove_eq hzv
      have hz' : 2 ≤ OMA.S_arxiv_1905_05986.deg T' z' := by
        by_cases hzw : z' = w
        · subst hzw; exact hw
        · rwa [← hdeg_ne z' hzw]
      change v.succAbove z' ∈ (p₀.map hom).support
      rw [Walk.support_map]
      exact List.mem_map_of_mem (hcov z' hz')
  · intro e he
    rw [hT_edgeSet] at he
    rcases he with heG | heW
    · left
      dsimp only [G₀, f] at heG
      rwa [SimpleGraph.edgeSet_map] at heG
    · right
      exact heW

end Helpers

section Combinatorics

private lemma leaf_card_eq {n : ℕ} (d : Fin n → ℕ) (hpos : ∀ j, 0 < d j)
    (hsum : ∑ j, d j + 2 = 2 * n) :
    (Finset.univ.filter fun j => d j = 1).card =
      2 + ∑ j ∈ Finset.univ.filter (fun j => 2 ≤ d j), (d j - 2) := by
  let L := Finset.univ.filter (fun j : Fin n => d j = 1)
  let I := Finset.univ.filter (fun j : Fin n => 2 ≤ d j)
  have hpart : L ∪ I = Finset.univ ∧ Disjoint L I := by
    refine ⟨?_, ?_⟩
    · ext j
      simp only [L, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hpos j
      omega
    · rw [Finset.disjoint_left]
      intro j hL hI
      simp only [L, I, Finset.mem_filter, Finset.mem_univ, true_and] at hL hI
      omega
  have hcard : L.card + I.card = n := by
    rw [← Finset.card_union_of_disjoint hpart.2, hpart.1, Finset.card_univ, Fintype.card_fin]
  have hsum_split : ∑ j, d j = ∑ j ∈ L, d j + ∑ j ∈ I, d j := by
    rw [← Finset.sum_union hpart.2, hpart.1]
  have hsumL : ∑ j ∈ L, d j = L.card := by
    calc ∑ j ∈ L, d j = ∑ _ ∈ L, 1 :=
          Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = L.card := by simp
  have hsumI : ∑ j ∈ I, d j = 2 * I.card + ∑ j ∈ I, (d j - 2) := by
    have h1 : ∀ j ∈ I, d j = 2 + (d j - 2) := fun j hj => by
      have := (Finset.mem_filter.mp hj).2; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  dsimp only [L, I] at *
  omega

private lemma lemma0_backbone_ge {n k : ℕ} (hk : 2 ≤ k) (D : Fin k → Fin n → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * n)
    (hleaf : ∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l)
    (i₀ : Fin k) :
    2 * k - 2 ≤ (Finset.univ.filter fun j => 2 ≤ D i₀ j).card := by
  let L : Fin k → Finset (Fin n) := fun i => Finset.univ.filter fun j => D i j = 1
  have hL_ge2 : ∀ i, 2 ≤ (L i).card := fun i => by
    have := leaf_card_eq (D i) (hpos i) (hsum i)
    dsimp only [L]
    omega
  have hL_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) L := by
    intro i _ l _ hil
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hi hl
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
    exact hil (hleaf j i l hi hl)
  have hsumL_le : ∑ i : Fin k, (L i).card ≤ n := by
    rw [← Finset.card_biUnion hL_disj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsum_erase : (L i₀).card + 2 * (k - 1) ≤ ∑ i : Fin k, (L i).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    refine Nat.add_le_add_left ?_ _
    have h2 : ∀ i ∈ Finset.univ.erase i₀, 2 ≤ (L i).card := fun i _ => hL_ge2 i
    calc 2 * (k - 1) = ∑ _ ∈ Finset.univ.erase i₀, 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, (L i).card := Finset.sum_le_sum h2
  have hpart : (L i₀).card + (Finset.univ.filter fun j => 2 ≤ D i₀ j).card = n := by
    have hdisj : Disjoint (L i₀) (Finset.univ.filter fun j => 2 ≤ D i₀ j) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : L i₀ ∪ (Finset.univ.filter fun j => 2 ≤ D i₀ j) = Finset.univ := by
      ext j
      simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hpos i₀ j
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

private lemma lemma3_clean_leaf {n k : ℕ} (_hk : 1 ≤ k) (D : Fin k → Fin n → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * n)
    (hleaf : ∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l)
    (hex : ∃ i j, 3 ≤ D i j) :
    ∃ (v : Fin n) (i₀ : Fin k) (w : Fin n),
      D i₀ v = 1 ∧ (∀ l, l ≠ i₀ → D l v = 2) ∧ 3 ≤ D i₀ w := by
  let L : Fin k → Finset (Fin n) := fun i => Finset.univ.filter fun j => D i j = 1
  let I : Fin k → Finset (Fin n) := fun i => Finset.univ.filter fun j => 2 ≤ D i j
  let B := Finset.univ.filter fun i : Fin k => 3 ≤ (L i).card
  have hB_nonempty : B.Nonempty := by
    obtain ⟨i₁, j₁, hij⟩ := hex
    refine ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, ?_⟩⟩
    have hjI : j₁ ∈ I i₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by omega⟩
    have hcard := leaf_card_eq (D i₁) (hpos i₁) (hsum i₁)
    have hsum_ge : 1 ≤ ∑ j ∈ I i₁, (D i₁ j - 2) :=
      le_trans (by omega) (Finset.single_le_sum (fun j _ => Nat.zero_le _) hjI)
    dsimp only [L, I] at *
    omega
  let U := B.biUnion L
  let e : Fin n → ℕ := fun v => ∑ i : Fin k, (D i v - 2)
  have hL_disj : Set.PairwiseDisjoint (B : Set (Fin k)) L := by
    intro i _ l _ hil
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hi hl
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
    exact hil (hleaf j i l hi hl)
  have hU_card : U.card = ∑ i ∈ B, (L i).card := Finset.card_biUnion hL_disj
  have he_sum_all : ∑ v : Fin n, e v = ∑ i ∈ B, ((L i).card - 2) := by
    calc ∑ v : Fin n, ∑ i : Fin k, (D i v - 2)
        = ∑ i : Fin k, ∑ v : Fin n, (D i v - 2) := Finset.sum_comm
      _ = ∑ i : Fin k, ((L i).card - 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun v => 2 ≤ D i v)
            (f := fun v => D i v - 2)]
          have h0 : ∑ v ∈ Finset.univ.filter (fun v => ¬ 2 ≤ D i v), (D i v - 2) = 0 := by
            apply Finset.sum_eq_zero
            intro v hv
            rw [Finset.mem_filter] at hv
            omega
          rw [h0, add_zero]
          have hcard := leaf_card_eq (D i) (hpos i) (hsum i)
          dsimp only [L]
          omega
      _ = ∑ i ∈ B, ((L i).card - 2) := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => 3 ≤ (L i).card)
            (f := fun i => (L i).card - 2)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 3 ≤ (L i).card), ((L i).card - 2) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [Finset.mem_filter] at hi
            omega
          rw [h0, add_zero]
  have he_sum_U : ∑ v ∈ U, e v + 2 * B.card ≤ U.card := by
    have hle : ∑ v ∈ U, e v ≤ ∑ v : Fin n, e v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _ => Nat.zero_le _)
    have hsub : ∑ i ∈ B, ((L i).card - 2) + 2 * B.card = ∑ i ∈ B, (L i).card := by
      calc ∑ i ∈ B, ((L i).card - 2) + 2 * B.card
          = ∑ i ∈ B, ((L i).card - 2) + ∑ _ ∈ B, 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ i ∈ B, ((L i).card - 2 + 2) := (Finset.sum_add_distrib).symm
        _ = ∑ i ∈ B, (L i).card := Finset.sum_congr rfl fun i hi => by
              have := (Finset.mem_filter.mp hi).2; omega
    omega
  let Z := U.filter fun v => e v = 0
  have hZ_nonempty : Z.Nonempty := by
    have hU_split : (U \ Z).card + Z.card = U.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U)
    have hdiff_le : (U \ Z).card ≤ ∑ v ∈ U \ Z, e v := by
      calc (U \ Z).card = ∑ _ ∈ U \ Z, 1 := by simp
        _ ≤ ∑ v ∈ U \ Z, e v := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_sdiff.mp hv).2
            simp only [Z, Finset.mem_filter] at this
            have hvU := (Finset.mem_sdiff.mp hv).1
            have : e v ≠ 0 := fun h => this ⟨hvU, h⟩
            omega
    have hUZ_le : ∑ v ∈ U \ Z, e v ≤ ∑ v ∈ U, e v :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_nonempty
    have hZ_card : 2 * B.card ≤ Z.card := by omega
    exact Finset.card_pos.mp (by omega)
  obtain ⟨v, hvZ⟩ := hZ_nonempty
  have hvU : v ∈ U := (Finset.mem_filter.mp hvZ).1
  have hve : e v = 0 := (Finset.mem_filter.mp hvZ).2
  obtain ⟨i₀, hi₀B, hvi₀⟩ := Finset.mem_biUnion.mp hvU
  have hDi₀v : D i₀ v = 1 := (Finset.mem_filter.mp hvi₀).2
  have hDl_le2 : ∀ l, D l v ≤ 2 := by
    intro l
    have hl_le : D l v - 2 ≤ ∑ i : Fin k, (D i v - 2) :=
      Finset.single_le_sum (f := fun i => D i v - 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    change D l v - 2 ≤ e v at hl_le
    omega
  have hDl_eq2 : ∀ l, l ≠ i₀ → D l v = 2 := by
    intro l hli₀
    have h1 : D l v ≠ 1 := fun h => hli₀ (hleaf v l i₀ h hDi₀v)
    have hp := hpos l v
    have h2 := hDl_le2 l
    omega
  have hi₀_card : 3 ≤ (L i₀).card := (Finset.mem_filter.mp hi₀B).2
  have hw_ex : ∃ w, 3 ≤ D i₀ w := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ j ∈ I i₀, (D i₀ j - 2) = 0 := Finset.sum_eq_zero fun j _ => by
      have := hnone j; omega
    have hcard := leaf_card_eq (D i₀) (hpos i₀) (hsum i₀)
    dsimp only [L, I] at *
    omega
  obtain ⟨w, hw⟩ := hw_ex
  exact ⟨v, i₀, w, hDi₀v, hDl_eq2, hw⟩

private lemma peeled_matrix_valid {m k : ℕ} (D : Fin k → Fin (m + 1) → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * (m + 1))
    (hleaf : ∀ (j : Fin (m + 1)) (i l : Fin k), D i j = 1 → D l j = 1 → i = l)
    (v : Fin (m + 1)) (i₀ : Fin k) (w : Fin (m + 1))
    (hDv : D i₀ v = 1) (hDl : ∀ l, l ≠ i₀ → D l v = 2) (hDw : 3 ≤ D i₀ w) :
    ∃ w' : Fin m, v.succAbove w' = w ∧
      let D' : Fin k → Fin m → ℕ :=
        fun i j => if i = i₀ ∧ j = w' then D i (v.succAbove j) - 1 else D i (v.succAbove j)
      (∀ i j, 0 < D' i j) ∧
      (∀ i, ∑ j, D' i j + 2 = 2 * m) ∧
      (∀ (j : Fin m) (i l : Fin k), D' i j = 1 → D' l j = 1 → i = l) ∧
      (Finset.univ.filter fun j : Fin m => ∀ i : Fin k, 2 ≤ D' i j).card =
        (Finset.univ.filter fun j : Fin (m + 1) => ∀ i : Fin k, 2 ≤ D i j).card := by
  have hvw : w ≠ v := fun h => by subst h; omega
  obtain ⟨w', hw'⟩ := Fin.exists_succAbove_eq hvw
  refine ⟨w', hw', ?_⟩
  intro D'
  have hpos' : ∀ i j, 0 < D' i j := by
    intro i j
    dsimp only [D']
    split_ifs with h
    · rw [h.1, h.2, hw']; omega
    · exact hpos i (v.succAbove j)
  have hsum' : ∀ i, ∑ j, D' i j + 2 = 2 * m := by
    intro i
    have hsplit := Fin.sum_univ_succAbove (fun j => D i j) v
    have hi_sum := hsum i
    by_cases hi : i = i₀
    · subst hi
      have hD'w' : D' i w' + 1 = D i w := by
        simp [D', hw']; omega
      have hsum_eq : ∑ j : Fin m, D' i j + 1 = ∑ j : Fin m, D i (v.succAbove j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w'),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ w')]
        have hrest : ∑ j ∈ Finset.univ.erase w', D' i j =
            ∑ j ∈ Finset.univ.erase w', D i (v.succAbove j) :=
          Finset.sum_congr rfl fun j hj => by
            have hne := (Finset.mem_erase.mp hj).1
            simp [D', hne]
        rw [hrest, hw']
        omega
      omega
    · have hsum_eq : ∑ j : Fin m, D' i j = ∑ j : Fin m, D i (v.succAbove j) :=
        Finset.sum_congr rfl fun j _ => by simp [D', hi]
      have hDiv := hDl i hi
      omega
  have hleaf' : ∀ (j : Fin m) (i l : Fin k), D' i j = 1 → D' l j = 1 → i = l := by
    intro j i l hij hlj
    have hi' : D i (v.succAbove j) = 1 := by
      dsimp only [D'] at hij
      split_ifs at hij with h
      · rw [h.1, h.2, hw'] at hij; omega
      · exact hij
    have hl' : D l (v.succAbove j) = 1 := by
      dsimp only [D'] at hlj
      split_ifs at hlj with h
      · rw [h.1, h.2, hw'] at hlj; omega
      · exact hlj
    exact hleaf (v.succAbove j) i l hi' hl'
  have hu' : (Finset.univ.filter fun j : Fin m => ∀ i : Fin k, 2 ≤ D' i j).card =
      (Finset.univ.filter fun j : Fin (m + 1) => ∀ i : Fin k, 2 ≤ D i j).card := by
    refine Finset.card_bij (fun j _ => v.succAbove j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      have := hj.2 i
      dsimp only [D'] at this
      split_ifs at this with h
      · omega
      · exact this
    · intro j₁ _ j₂ _ h
      exact Fin.succAbove_right_injective h
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hyv : y ≠ v := fun h => by
        subst h
        have := hy.2 i₀
        omega
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyv
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i => ?_⟩, rfl⟩
      dsimp only [D']
      split_ifs with h
      · rw [h.1, h.2, hw']; omega
      · exact hy.2 i
  exact ⟨hpos', hsum', hleaf', hu'⟩

private lemma sorted_colors_exists {k : ℕ} (_hk : 1 ≤ k) (i₀ : Fin k) (len : Fin k → ℕ) :
    ∃ c : Fin (k - 1) → Fin k,
      Function.Injective c ∧
      (∀ r, c r ≠ i₀) ∧
      (∀ l, l ≠ i₀ → ∃ r, c r = l) ∧
      Monotone (fun r => len (c r)) := by
  have haux : ∀ (t : ℕ) (S : Finset (Fin k)), S.card = t →
      ∃ c : Fin t → Fin k,
        Function.Injective c ∧ (∀ r, c r ∈ S) ∧ (∀ x ∈ S, ∃ r, c r = x) ∧
        Monotone (fun r => len (c r)) := by
    intro t
    induction t with
    | zero =>
      intro S hS
      rw [Finset.card_eq_zero] at hS
      subst hS
      exact ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun x hx => by simp at hx,
        fun r => r.elim0⟩
    | succ t ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S len hne
      have hcard_erase : (S.erase a).card = t := by
        rw [Finset.card_erase_of_mem haS, hS]; omega
      obtain ⟨c', hc'_inj, hc'_mem, hc'_surj, hc'_mono⟩ := ih (S.erase a) hcard_erase
      let c : Fin (t + 1) → Fin k := Fin.cases a c'
      have hc_inj : Function.Injective c := by
        intro r₁ r₂ heq
        refine Fin.cases (motive := fun x => ∀ y, c x = c y → x = y) ?_ ?_ r₁ r₂ heq
        · intro y hy
          refine Fin.cases ?_ ?_ y hy
          · intro _; rfl
          · intro y' hy'
            have := hc'_mem y'
            simp only [c, Fin.cases_zero, Fin.cases_succ] at hy'
            rw [← hy'] at this
            exact ((Finset.mem_erase.mp this).1 rfl).elim
        · intro x' y hy
          refine Fin.cases ?_ ?_ y hy
          · intro hx'
            have := hc'_mem x'
            simp only [c, Fin.cases_zero, Fin.cases_succ] at hx'
            rw [hx'] at this
            exact ((Finset.mem_erase.mp this).1 rfl).elim
          · intro y' hxy
            exact congrArg Fin.succ (hc'_inj hxy)
      have hc_mem : ∀ r, c r ∈ S := by
        intro r
        refine Fin.cases haS (fun r' => (Finset.mem_erase.mp (hc'_mem r')).2) r
      have hc_surj : ∀ x ∈ S, ∃ r, c r = x := by
        intro x hx
        by_cases hxa : x = a
        · exact ⟨0, hxa.symm⟩
        · obtain ⟨r', hr'⟩ := hc'_surj x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
          exact ⟨r'.succ, hr'⟩
      have hc_mono : Monotone (fun r => len (c r)) := by
        intro r₁ r₂ hle
        refine Fin.cases (motive := fun x => ∀ y, x ≤ y → len (c x) ≤ len (c y)) ?_ ?_ r₁ r₂ hle
        · intro y _
          exact hamin (c y) (hc_mem y)
        · intro x' y hxy
          refine Fin.cases ?_ ?_ y hxy
          · intro hbad; exact (Nat.not_lt.mpr hbad (Fin.succ_pos x')).elim
          · intro y' hy'
            exact hc'_mono (Fin.succ_le_succ_iff.mp hy')
      exact ⟨c, hc_inj, hc_mem, hc_surj, hc_mono⟩
  have hcard : (Finset.univ.erase i₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  obtain ⟨c, hinj, hmem, hsurj, hmono⟩ := haux (k - 1) (Finset.univ.erase i₀) hcard
  exact ⟨c, hinj, fun r => (Finset.mem_erase.mp (hmem r)).1,
    fun l hl => hsurj l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩), hmono⟩

end Combinatorics

section Lifting

open SimpleGraph

private lemma ncard_deleteIncidenceSet_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    G.edgeSet.ncard - (G.neighborSet x).ncard ≤ (G.deleteIncidenceSet x).edgeSet.ncard := by
  classical
  rw [ncard_edgeSet_eq_card, ncard_neighborSet_eq_degree, ncard_edgeSet_eq_card]
  exact card_edgeFinset_deleteIncidenceSet_ge G x

private lemma ncard_neighborSet_le_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hle : G ≤ H) (v : V) :
    (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard := by
  classical
  rw [ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree]
  exact degree_le_of_le hle v

private lemma ncard_neighborSet_deleteIncidenceSet_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w x : V) (hxw : x ≠ w) :
    (G.neighborSet x).ncard - 1 ≤ ((G.deleteIncidenceSet w).neighborSet x).ncard := by
  classical
  rw [ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree]
  have hn : (G.deleteIncidenceSet w).neighborFinset x = (G.neighborFinset x).erase w := by
    ext y
    simp only [mem_neighborFinset, SimpleGraph.deleteIncidenceSet_adj, Finset.mem_erase]
    constructor
    · rintro ⟨hxy, _, hyw⟩
      exact ⟨hyw, hxy⟩
    · rintro ⟨hyw, hxy⟩
      exact ⟨hxy, hxw, hyw⟩
  rw [SimpleGraph.degree, SimpleGraph.degree, hn]
  by_cases hw : w ∈ G.neighborFinset x
  · rw [Finset.card_erase_of_mem hw]
  · rw [Finset.erase_eq_of_notMem hw]; omega

private lemma ncard_neighborSet_deleteIncidenceSet_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) :
    ((G.deleteIncidenceSet w).neighborSet w).ncard = 0 := by
  classical
  rw [ncard_neighborSet_eq_degree]
  exact degree_deleteIncidenceSet_self G w

private lemma foldl_deleteIncidenceSet_le {V : Type*} (G : SimpleGraph V) (L : List V) :
    L.foldl SimpleGraph.deleteIncidenceSet G ≤ G := by
  induction L generalizing G with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (SimpleGraph.deleteIncidenceSet_le G x)

private lemma foldl_deleteIncidenceSet_adj {V : Type*} (G : SimpleGraph V) (L : List V)
    (a b : V) :
    (L.foldl SimpleGraph.deleteIncidenceSet G).Adj a b ↔ G.Adj a b ∧ a ∉ L ∧ b ∉ L := by
  induction L generalizing G with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, not_or]
    rw [ih, SimpleGraph.deleteIncidenceSet_adj]
    tauto

private lemma foldl_deleteIncidenceSet_ncard_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : List V) :
    G.edgeSet.ncard - (L.map fun x => (G.neighborSet x).ncard).sum ≤
      (L.foldl SimpleGraph.deleteIncidenceSet G).edgeSet.ncard := by
  induction L generalizing G with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (G.deleteIncidenceSet x)
    have h2 := ncard_deleteIncidenceSet_ge G x
    have h3 : (xs.map fun y => ((G.deleteIncidenceSet x).neighborSet y).ncard).sum ≤
        (xs.map fun y => (G.neighborSet y).ncard).sum := by
      clear ih h1 h2
      induction xs with
      | nil => simp
      | cons y ys ihys =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add
          (ncard_neighborSet_le_of_le (SimpleGraph.deleteIncidenceSet_le G x) y) ihys
    omega

private lemma list_sum_le_of_exists_le_one {α : Type*} (f : α → ℕ)
    (hf2 : ∀ a, f a ≤ 2) :
    ∀ (L : List α), (L.map f).sum ≤ 2 * L.length ∧
      ((∃ a ∈ L, f a ≤ 1) → 1 ≤ L.length → (L.map f).sum + 1 ≤ 2 * L.length) := by
  intro L
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := hf2 x
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := ih.1
      omega
    · rintro ⟨a, ha, hfa⟩ _
      rcases List.mem_cons.mp ha with rfl | hxs
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := ih.1; omega
      · cases xs with
        | nil => simp at hxs
        | cons y ys =>
          have := ih.2 ⟨a, hxs, hfa⟩ (by simp)
          simp only [List.map_cons, List.sum_cons, List.length_cons] at this ⊢
          omega

private lemma foldl_deleteIncidenceSet_maxdeg_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) (L : List V) :
    G.edgeSet.ncard - 2 * L.length ≤ (L.foldl SimpleGraph.deleteIncidenceSet G).edgeSet.ncard := by
  have h1 := foldl_deleteIncidenceSet_ncard_ge G L
  have h2 := (list_sum_le_of_exists_le_one (fun x => (G.neighborSet x).ncard) hdeg L).1
  omega

private lemma exists_adj_of_one_le_edgeSet_ncard {V : Type*} [Fintype V]
    (G : SimpleGraph V) (he : 1 ≤ G.edgeSet.ncard) : ∃ u v : V, G.Adj u v := by
  have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he_mem⟩ := hne
  induction e using Sym2.ind with | _ u v =>
  exact ⟨u, v, he_mem⟩

private lemma exists_adj_of_one_le_neighborSet_ncard {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (hdeg : 1 ≤ (G.neighborSet u).ncard) :
    ∃ v : V, G.Adj u v := by
  have hne : (G.neighborSet u).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  exact hne

private lemma exists_disjoint_edges_of_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hacyc : G.IsAcyclic)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) (he : 3 ≤ G.edgeSet.ncard) :
    ∃ x y z w : V, G.Adj x y ∧ G.Adj z w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_adj_of_one_le_edgeSet_ncard G (by omega)
  by_cases hdisj : ∃ z w, G.Adj z w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w
  · obtain ⟨z, w, hzw, h1, h2, h3, h4⟩ := hdisj
    exact ⟨x, y, z, w, hxy, hzw, h1, h2, h3, h4⟩
  · push Not at hdisj
    by_cases hx2 : ∃ a, a ≠ y ∧ G.Adj x a
    · obtain ⟨a, hay, hxa⟩ := hx2
      by_cases hy2 : ∃ b, b ≠ x ∧ G.Adj y b
      · obtain ⟨b, hbx, hyb⟩ := hy2
        by_cases hab : a = b
        · subst hab
          exact (not_isAcyclic_of_triangle hxy.ne hyb.ne hxa.ne hxy hyb hxa.symm hacyc).elim
        · exact ⟨x, a, y, b, hxa, hyb, hxy.ne, hbx.symm, hay, hab⟩
      · push Not at hy2
        have hsub : G.edgeFinset ⊆ (G.neighborFinset x).image (fun z => s(x, z)) := by
          intro e he_mem
          induction e using Sym2.ind with | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet] at he_mem
          by_cases hu : u = x
          · subst hu
            exact Finset.mem_image_of_mem _ ((G.mem_neighborFinset _ _).mpr he_mem)
          · by_cases hv : v = x
            · subst hv
              rw [Finset.mem_image]
              exact ⟨u, (G.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
            · have := hdisj u v he_mem (Ne.symm hu) (Ne.symm hv)
              by_cases huy : y = u
              · subst huy
                exact ((hy2 v hv) he_mem).elim
              · have hvy := this huy
                subst hvy
                exact ((hy2 u hu) he_mem.symm).elim
        have hcard : G.edgeFinset.card ≤ 2 := by
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hxdeg := hdeg x
          rw [ncard_neighborSet_eq_degree, SimpleGraph.degree] at hxdeg
          omega
        rw [ncard_edgeSet_eq_card] at he
        omega
    · push Not at hx2
      have hsub : G.edgeFinset ⊆ (G.neighborFinset y).image (fun z => s(y, z)) := by
        intro e he_mem
        induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet] at he_mem
        by_cases hu : u = y
        · subst hu
          exact Finset.mem_image_of_mem _ ((G.mem_neighborFinset _ _).mpr he_mem)
        · by_cases hv : v = y
          · subst hv
            rw [Finset.mem_image]
            exact ⟨u, (G.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
          · have hxy_hit := hdisj u v he_mem
            by_cases hux : x = u
            · subst hux
              have hvy : v = y := by
                by_contra hne
                exact hx2 v hne he_mem
              exact (hv hvy).elim
            · have hvx := hxy_hit hux
              by_cases hvx' : x = v
              · subst hvx'
                have huy : u = y := by
                  by_contra hne
                  exact hx2 u hne he_mem.symm
                exact (hu huy).elim
              · exact (hv (hvx hvx' (Ne.symm hu)).symm).elim
      have hcard : G.edgeFinset.card ≤ 2 := by
        have := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hydeg := hdeg y
        rw [ncard_neighborSet_eq_degree, SimpleGraph.degree] at hydeg
        omega
      rw [ncard_edgeSet_eq_card] at he
      omega

private lemma lemmaA_case3_p4 {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    (hno : ∀ u₁ v₁ u₂ v₂ : V, G₁.Adj u₁ v₁ → G₂.Adj u₂ v₂ →
      u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂)
    {a b c d : V} (had : a ≠ d)
    (hG1_ac : G₁.Adj a c) (hG1_bd : G₁.Adj b d)
    (hG2_ab : G₂.Adj a b) (hG2_bc : G₂.Adj b c) (hG2_cd : G₂.Adj c d)
    (he1 : 3 ≤ G₁.edgeSet.ncard) : False := by
  classical
  have hsub : G₁.edgeFinset ⊆ ({s(a, c), s(b, d)} : Finset (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    have h1 := hno u v a b he hG2_ab
    have h2 := hno u v b c he hG2_bc
    have h3 := hno u v c d he hG2_cd
    have hnot_ab : s(u, v) ≠ s(a, b) := fun h =>
      (Set.disjoint_left.mp hdisj) he (h ▸ (G₂.mem_edgeSet.mpr hG2_ab))
    have hnot_bc : s(u, v) ≠ s(b, c) := fun h =>
      (Set.disjoint_left.mp hdisj) he (h ▸ (G₂.mem_edgeSet.mpr hG2_bc))
    have hnot_cd : s(u, v) ≠ s(c, d) := fun h =>
      (Set.disjoint_left.mp hdisj) he (h ▸ (G₂.mem_edgeSet.mpr hG2_cd))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with rfl | rfl | rfl | rfl
    · rcases h2 with h2 | h2 | rfl | rfl
      · exact (hG2_ab.ne h2).elim
      · exact (hG1_ac.ne h2).elim
      · exact (hnot_ab rfl).elim
      · exact Or.inl rfl
    · rcases h3 with h3 | h3 | rfl | rfl
      · exact (hG2_bc.ne h3).elim
      · exact (hG1_bd.ne h3).elim
      · exact (hnot_bc rfl).elim
      · exact Or.inr rfl
    · rcases h2 with rfl | rfl | h2 | h2
      · exact (hnot_ab Sym2.eq_swap).elim
      · exact Or.inl Sym2.eq_swap
      · exact (hG2_ab.ne h2).elim
      · exact (hG1_ac.ne h2).elim
    · rcases h3 with rfl | rfl | h3 | h3
      · exact (hnot_bc Sym2.eq_swap).elim
      · exact Or.inr Sym2.eq_swap
      · exact (hG2_bc.ne h3).elim
      · exact (hG1_bd.ne h3).elim
  have hcard : G₁.edgeFinset.card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  rw [ncard_edgeSet_eq_card] at he1
  omega

private lemma lemmaA_case2_path3 {V : Type*} [Fintype V] [DecidableEq V]
    (G₂ : SimpleGraph V) (hdeg2 : ∀ v, (G₂.neighborSet v).ncard ≤ 2)
    (he2 : 4 ≤ G₂.edgeSet.ncard) {x y z : V} (hxz : x ≠ z)
    (hhit1 : ∀ u v : V, G₂.Adj u v → x = u ∨ x = v ∨ y = u ∨ y = v)
    (hhit2 : ∀ u v : V, G₂.Adj u v → y = u ∨ y = v ∨ z = u ∨ z = v) : False := by
  classical
  have hsub : G₂.edgeFinset ⊆ insert s(x, z)
      ((G₂.neighborFinset y).image (fun w => s(y, w))) := by
    intro e he_mem
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he_mem
    by_cases huy : u = y
    · subst huy
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((G₂.mem_neighborFinset _ _).mpr he_mem))
    · by_cases hvy : v = y
      · subst hvy
        rw [Finset.mem_insert]; right; rw [Finset.mem_image]
        exact ⟨u, (G₂.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
      · have h1 := hhit1 u v he_mem
        have h2 := hhit2 u v he_mem
        rw [Finset.mem_insert]; left
        rcases h1 with h1 | h1 | h1 | h1
        · rcases h2 with h2 | h2 | h2 | h2
          · exact (huy h2.symm).elim
          · exact (hvy h2.symm).elim
          · exact (hxz (h1.trans h2.symm)).elim
          · rw [← h1, ← h2]
        · rcases h2 with h2 | h2 | h2 | h2
          · exact (huy h2.symm).elim
          · exact (hvy h2.symm).elim
          · rw [← h1, ← h2]; exact Sym2.eq_swap
          · exact (hxz (h1.trans h2.symm)).elim
        · exact (huy h1.symm).elim
        · exact (hvy h1.symm).elim
  have hcard : G₂.edgeFinset.card ≤ 3 := by
    have hy := Finset.card_image_le (s := G₂.neighborFinset y) (f := fun w => s(y, w))
    have hdy := hdeg2 y
    rw [ncard_neighborSet_eq_degree, SimpleGraph.degree] at hdy
    exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans (by omega)
  rw [ncard_edgeSet_eq_card] at he2
  omega

private lemma lemmaA_case2_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G₂ : SimpleGraph V) (hacyc2 : G₂.IsAcyclic) (he2 : 4 ≤ G₂.edgeSet.ncard)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hhit1 : ∀ u v : V, G₂.Adj u v → a = u ∨ a = v ∨ b = u ∨ b = v)
    (hhit2 : ∀ u v : V, G₂.Adj u v → c = u ∨ c = v ∨ d = u ∨ d = v) : False := by
  classical
  have hsub : G₂.edgeFinset ⊆ ({s(a, c), s(a, d), s(b, c), s(b, d)} : Finset (Sym2 V)) := by
    intro e he_mem
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hhit1 u v he_mem with h1 | h1 | h1 | h1 <;>
    rcases hhit2 u v he_mem with h2 | h2 | h2 | h2
    · exact (hac (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inl rfl
    · exact (had (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inl rfl)
    · rw [← h1, ← h2]; exact Or.inl Sym2.eq_swap
    · exact (hac (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inl Sym2.eq_swap)
    · exact (had (h1.trans h2.symm)).elim
    · exact (hbc (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inl rfl))
    · exact (hbd (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact (hbc (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · exact (hbd (h1.trans h2.symm)).elim
  have hcard_le3 : ∀ s : Finset (Sym2 V), s.card ≤ 3 → G₂.edgeFinset ⊆ s → False := by
    intro s hs hsub_s
    have := (Finset.card_le_card hsub_s).trans hs
    rw [ncard_edgeSet_eq_card] at he2
    omega
  have card3 : ∀ x y z : Sym2 V, ({x, y, z} : Finset (Sym2 V)).card ≤ 3 := fun x y z =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have h_ac : G₂.Adj a c := by
    by_contra hm
    apply hcard_le3 {s(a, d), s(b, c), s(b, d)} (card3 _ _ _)
    intro e he_mem
    have := hsub he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | h'
    · exact (hm (mem_edgeFinset.mp he_mem)).elim
    · exact h'
  have h_ad : G₂.Adj a d := by
    by_contra hm
    apply hcard_le3 {s(a, c), s(b, c), s(b, d)} (card3 _ _ _)
    intro e he_mem
    have := hsub he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h' | rfl | h'
    · exact Or.inl h'
    · exact (hm (mem_edgeFinset.mp he_mem)).elim
    · exact Or.inr h'
  have h_bc : G₂.Adj b c := by
    by_contra hm
    apply hcard_le3 {s(a, c), s(a, d), s(b, d)} (card3 _ _ _)
    intro e he_mem
    have := hsub he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h' | h' | rfl | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact (hm (mem_edgeFinset.mp he_mem)).elim
    · exact Or.inr (Or.inr h')
  have h_bd : G₂.Adj b d := by
    by_contra hm
    apply hcard_le3 {s(a, c), s(a, d), s(b, c)} (card3 _ _ _)
    intro e he_mem
    have := hsub he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h' | h' | h' | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
    · exact (hm (mem_edgeFinset.mp he_mem)).elim
  exact not_isAcyclic_of_four_cycle hac hab had hbc.symm hcd hbd h_ac h_bc.symm h_bd h_ad.symm hacyc2

private lemma lemmaA_acyclic_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    (hacyc1 : G₁.IsAcyclic) (hacyc2 : G₂.IsAcyclic)
    (hdeg1 : ∀ v, (G₁.neighborSet v).ncard ≤ 2)
    (hdeg2 : ∀ v, (G₂.neighborSet v).ncard ≤ 2)
    (he1 : 1 ≤ G₁.edgeSet.ncard) (hle : G₁.edgeSet.ncard ≤ G₂.edgeSet.ncard)
    (hsum : 6 ≤ G₁.edgeSet.ncard + G₂.edgeSet.ncard) :
    ∃ u₁ v₁ u₂ v₂ : V,
      G₁.Adj u₁ v₁ ∧ G₂.Adj u₂ v₂ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
  classical
  by_contra hno
  have hno' : ∀ u₁ v₁ u₂ v₂ : V, G₁.Adj u₁ v₁ → G₂.Adj u₂ v₂ →
      u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h1 h2
    by_contra hbad
    push Not at hbad
    exact hno ⟨u₁, v₁, u₂, v₂, h1, h2, hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2⟩
  by_cases hc1 : G₁.edgeSet.ncard = 1
  · have he2 : 5 ≤ G₂.edgeSet.ncard := by omega
    obtain ⟨u₁, v₁, huv⟩ := exists_adj_of_one_le_edgeSet_ncard G₁ (by omega)
    have hsub : G₂.edgeFinset ⊆ (G₂.neighborFinset u₁).image (fun z => s(u₁, z)) ∪
        (G₂.neighborFinset v₁).image (fun z => s(v₁, z)) := by
      intro e he_mem
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at he_mem
      rcases hno' u₁ v₁ a b huv he_mem with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((G₂.mem_neighborFinset _ _).mpr he_mem))
      · rw [Finset.mem_union]; left; rw [Finset.mem_image]
        exact ⟨a, (G₂.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((G₂.mem_neighborFinset _ _).mpr he_mem))
      · rw [Finset.mem_union]; right; rw [Finset.mem_image]
        exact ⟨a, (G₂.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
    have hcard : G₂.edgeFinset.card ≤ 4 := by
      have hu := Finset.card_image_le (s := G₂.neighborFinset u₁) (f := fun z => s(u₁, z))
      have hv := Finset.card_image_le (s := G₂.neighborFinset v₁) (f := fun z => s(v₁, z))
      have hdu := hdeg2 u₁; have hdv := hdeg2 v₁
      rw [ncard_neighborSet_eq_degree, SimpleGraph.degree] at hdu hdv
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
    rw [ncard_edgeSet_eq_card] at he2
    omega
  · by_cases hc2 : G₁.edgeSet.ncard = 2
    · have he2 : 4 ≤ G₂.edgeSet.ncard := by omega
      have hc1_fin : G₁.edgeFinset.card = 2 := by rw [← ncard_edgeSet_eq_card, hc2]
      obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < G₁.edgeFinset.card)
      obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem he₁]; omega : 0 < (G₁.edgeFinset.erase e₁).card)
      have he21 : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂).1
      have he₂' : e₂ ∈ G₁.edgeFinset := (Finset.mem_erase.mp he₂).2
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      rw [mem_edgeFinset, mem_edgeSet] at he₁ he₂'
      have hhit1 : ∀ u v : V, G₂.Adj u v → a = u ∨ a = v ∨ b = u ∨ b = v :=
        fun u v huv => hno' a b u v he₁ huv
      have hhit2 : ∀ u v : V, G₂.Adj u v → c = u ∨ c = v ∨ d = u ∨ d = v :=
        fun u v huv => hno' c d u v he₂' huv
      by_cases hac : a = c
      · have hbd' : b ≠ d := fun h => he21 (by rw [hac, h])
        exact lemmaA_case2_path3 G₂ hdeg2 he2 hbd'
          (fun u v huv => by have h := hhit1 u v huv; rw [hac] at h; tauto)
          (fun u v huv => by have h := hhit2 u v huv; rw [← hac] at h; rw [← hac]; tauto)
      · by_cases had : a = d
        · have hbc' : b ≠ c := fun h => he21 (by rw [had, h, Sym2.eq_swap])
          exact lemmaA_case2_path3 G₂ hdeg2 he2 hbc'
            (fun u v huv => by have h := hhit1 u v huv; tauto)
            (fun u v huv => by have h := hhit2 u v huv; rw [← had] at h; tauto)
        · by_cases hbc : b = c
          · have had' : a ≠ d := fun h => he21 (by rw [hbc, h, Sym2.eq_swap])
            exact lemmaA_case2_path3 G₂ hdeg2 he2 had' hhit1
              (fun u v huv => by have h := hhit2 u v huv; rw [← hbc] at h; tauto)
          · by_cases hbd : b = d
            · have hac' : a ≠ c := fun h => he21 (by rw [hbd, h])
              exact lemmaA_case2_path3 G₂ hdeg2 he2 hac' hhit1
                (fun u v huv => by have h := hhit2 u v huv; rw [← hbd] at h; tauto)
            · exact lemmaA_case2_disjoint G₂ hacyc2 he2 he₁.ne hac had hbc hbd he₂'.ne hhit1 hhit2
    · have he1' : 3 ≤ G₁.edgeSet.ncard := by omega
      have he2' : 3 ≤ G₂.edgeSet.ncard := by omega
      obtain ⟨x, y, z, w, hxy, hzw, hxz, hxw, hyz, hyw⟩ :=
        exists_disjoint_edges_of_three G₁ hacyc1 hdeg1 he1'
      have hsub : G₂.edgeFinset ⊆ ({s(x, z), s(x, w), s(y, z), s(y, w)} : Finset (Sym2 V)) := by
        intro e he_mem
        induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet] at he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hno' x y u v hxy he_mem with h1 | h1 | h1 | h1 <;>
        rcases hno' z w u v hzw he_mem with h2 | h2 | h2 | h2
        · exact (hxz (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inl rfl
        · exact (hxw (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inl rfl)
        · rw [← h1, ← h2]; exact Or.inl Sym2.eq_swap
        · exact (hxz (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inl Sym2.eq_swap)
        · exact (hxw (h1.trans h2.symm)).elim
        · exact (hyz (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inl rfl))
        · exact (hyw (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact (hyz (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
        · exact (hyw (h1.trans h2.symm)).elim
      have hcard_le2 : ∀ s : Finset (Sym2 V), s.card ≤ 2 → G₂.edgeFinset ⊆ s → False := by
        intro s hs hsub_s
        have := (Finset.card_le_card hsub_s).trans hs
        rw [ncard_edgeSet_eq_card] at he2'
        omega
      by_cases h_xz : G₂.Adj x z <;> by_cases h_xw : G₂.Adj x w <;>
        by_cases h_yz : G₂.Adj y z <;> by_cases h_yw : G₂.Adj y w
      · exact not_isAcyclic_of_four_cycle hxz hxy.ne hxw hyz.symm hzw.ne hyw
          h_xz h_yz.symm h_yw h_xw.symm hacyc2
      · exact lemmaA_case3_p4 G₁ G₂ hdisj hno' hyw.symm hzw.symm hxy h_xw.symm h_xz h_yz.symm he1'
      · exact lemmaA_case3_p4 G₁ G₂ hdisj hno' hyz.symm hzw hxy h_xz.symm h_xw h_yw.symm he1'
      · apply hcard_le2 {s(x, z), s(x, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | h | rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
        · exact (h_yz (mem_edgeFinset.mp he_mem)).elim
        · exact (h_yw (mem_edgeFinset.mp he_mem)).elim
      · exact lemmaA_case3_p4 G₁ G₂ hdisj hno' hxw hxy hzw h_xz h_yz.symm h_yw he1'
      · apply hcard_le2 {s(x, z), s(y, z)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | rfl | h | rfl
        · exact Or.inl h
        · exact (h_xw (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inr h
        · exact (h_yw (mem_edgeFinset.mp he_mem)).elim
      · apply hcard_le2 {s(x, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | rfl | rfl | h
        · exact Or.inl h
        · exact (h_xw (mem_edgeFinset.mp he_mem)).elim
        · exact (h_yz (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inr h
      · apply hcard_le2 {s(x, z), s(x, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | h | rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
        · exact (h_yz (mem_edgeFinset.mp he_mem)).elim
        · exact (h_yw (mem_edgeFinset.mp he_mem)).elim
      · exact lemmaA_case3_p4 G₁ G₂ hdisj hno' hxz hxy hzw.symm h_xw h_yw.symm h_yz he1'
      · apply hcard_le2 {s(x, w), s(y, z)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | h | h | rfl
        · exact (h_xz (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
        · exact (h_yw (mem_edgeFinset.mp he_mem)).elim
      · apply hcard_le2 {s(x, w), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | h | rfl | h
        · exact (h_xz (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact (h_yz (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inr h
      · apply hcard_le2 {s(x, w), s(y, z)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | h | h | rfl
        · exact (h_xz (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
        · exact (h_yw (mem_edgeFinset.mp he_mem)).elim
      · apply hcard_le2 {s(y, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | h | h
        · exact (h_xz (mem_edgeFinset.mp he_mem)).elim
        · exact (h_xw (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
      · apply hcard_le2 {s(y, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | h | h
        · exact (h_xz (mem_edgeFinset.mp he_mem)).elim
        · exact (h_xw (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
      · apply hcard_le2 {s(y, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | h | h
        · exact (h_xz (mem_edgeFinset.mp he_mem)).elim
        · exact (h_xw (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
      · apply hcard_le2 {s(y, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | h | h
        · exact (h_xz (mem_edgeFinset.mp he_mem)).elim
        · exact (h_xw (mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h

private lemma lemmaA_acyclic_two {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    (hacyc1 : G₁.IsAcyclic) (hacyc2 : G₂.IsAcyclic)
    (hdeg1 : ∀ v, (G₁.neighborSet v).ncard ≤ 2)
    (hdeg2 : ∀ v, (G₂.neighborSet v).ncard ≤ 2)
    (he1 : 1 ≤ G₁.edgeSet.ncard) (he2 : 1 ≤ G₂.edgeSet.ncard)
    (hsum : 6 ≤ G₁.edgeSet.ncard + G₂.edgeSet.ncard) :
    ∃ u₁ v₁ u₂ v₂ : V,
      G₁.Adj u₁ v₁ ∧ G₂.Adj u₂ v₂ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
  by_cases hle : G₁.edgeSet.ncard ≤ G₂.edgeSet.ncard
  · exact lemmaA_acyclic_two_le G₁ G₂ hdisj hacyc1 hacyc2 hdeg1 hdeg2 he1 hle hsum
  · obtain ⟨u₂, v₂, u₁, v₁, h2, h1, h12, h13, h14, h15⟩ :=
      lemmaA_acyclic_two_le G₂ G₁ hdisj.symm hacyc2 hacyc1 hdeg2 hdeg1 he2
        (Nat.le_of_not_le hle) (by omega)
    exact ⟨u₁, v₁, u₂, v₂, h1, h2, h12.symm, h14.symm, h13.symm, h15.symm⟩

private lemma sorted_backbone_bounds {m k : ℕ} (_hk : 2 ≤ k)
    (D : Fin k → Fin m → ℕ) (hpos : ∀ i j, 0 < D i j)
    (hsum : ∀ i, ∑ j, D i j + 2 = 2 * m)
    (hleaf : ∀ (j : Fin m) (i l : Fin k), D i j = 1 → D l j = 1 → i = l)
    {c : Fin (k - 1) → Fin k} (hc_inj : Function.Injective c)
    (hc_mono : Monotone fun r => (Finset.univ.filter fun j => 2 ≤ D (c r) j).card)
    (r : Fin (k - 1)) :
    r.val * m + 2 * (k - 1 - r.val) ≤
      (r.val + 1) * (Finset.univ.filter fun j => 2 ≤ D (c r) j).card := by
  let L : Fin k → Finset (Fin m) := fun i => Finset.univ.filter fun j => D i j = 1
  let I : Fin k → Finset (Fin m) := fun i => Finset.univ.filter fun j => 2 ≤ D i j
  have hpart : ∀ i, (L i).card + (I i).card = m := by
    intro i
    have hdisj : Disjoint (L i) (I i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [L, I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : L i ∪ I i = Finset.univ := by
      ext j
      simp only [L, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hpos i j
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hL_ge2 : ∀ i, 2 ≤ (L i).card := fun i => by
    have := leaf_card_eq (D i) (hpos i) (hsum i)
    dsimp only [L]
    omega
  have hL_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) L := by
    intro i _ l _ hil
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hi hl
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
    exact hil (hleaf j i l hi hl)
  have hsumL_le : ∑ i : Fin k, (L i).card ≤ m := by
    rw [← Finset.card_biUnion hL_disj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  let S : Finset (Fin (k - 1)) := Finset.univ.filter fun t => t ≤ r
  let A : Finset (Fin k) := S.image c
  have hS_card : S.card = r.val + 1 := by
    have hbij : S.card = (Finset.range (r.val + 1)).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ht.2
      · intro t₁ _ t₂ _ h
        exact Fin.ext h
      · intro a ha
        rw [Finset.mem_range] at ha
        have hlt : a < k - 1 := lt_of_lt_of_le ha (Nat.succ_le_of_lt r.isLt)
        refine ⟨⟨a, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ ha⟩, rfl⟩
    rwa [Finset.card_range] at hbij
  have hA_card : A.card = r.val + 1 := by
    rw [Finset.card_image_of_injective S hc_inj, hS_card]
  have hsum_A : (r.val + 1) * (L (c r)).card ≤ ∑ i ∈ A, (L i).card := by
    have hle : ∀ i ∈ A, (L (c r)).card ≤ (L i).card := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      have htr : t ≤ r := (Finset.mem_filter.mp ht).2
      have hI : (I (c t)).card ≤ (I (c r)).card := hc_mono htr
      have hp1 := hpart (c t)
      have hp2 := hpart (c r)
      omega
    calc (r.val + 1) * (L (c r)).card = ∑ _ ∈ A, (L (c r)).card := by
          rw [Finset.sum_const, hA_card, smul_eq_mul]
      _ ≤ ∑ i ∈ A, (L i).card := Finset.sum_le_sum hle
  have hcomp_card : (Finset.univ \ A).card = k - 1 - r.val := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hA_card]
    omega
  have hsum_comp : 2 * (k - 1 - r.val) ≤ ∑ i ∈ Finset.univ \ A, (L i).card := by
    calc 2 * (k - 1 - r.val) = ∑ _ ∈ Finset.univ \ A, 2 := by
          rw [Finset.sum_const, hcomp_card, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ \ A, (L i).card := Finset.sum_le_sum fun i _ => hL_ge2 i
  have hsplit : ∑ i ∈ A, (L i).card + ∑ i ∈ Finset.univ \ A, (L i).card =
      ∑ i : Fin k, (L i).card := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ A)]
  have hpr := hpart (c r)
  dsimp only [I] at hpr ⊢
  have hL_bound : (r.val + 1) * (L (c r)).card + 2 * (k - 1 - r.val) ≤ m := by omega
  nlinarith

private lemma never_leaf_backbone_ge {m k : ℕ} (D : Fin k → Fin m → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * m)
    (hleaf : ∀ (j : Fin m) (i l : Fin k), D i j = 1 → D l j = 1 → i = l)
    (i₀ : Fin k) :
    (Finset.univ.filter fun j : Fin m => ∀ i : Fin k, 2 ≤ D i j).card + 2 * (k - 1) ≤
      (Finset.univ.filter fun j : Fin m => 2 ≤ D i₀ j).card := by
  let N := Finset.univ.filter fun j : Fin m => ∀ i : Fin k, 2 ≤ D i j
  let L : Fin k → Finset (Fin m) := fun i => Finset.univ.filter fun j => D i j = 1
  let I₀ := Finset.univ.filter fun j : Fin m => 2 ≤ D i₀ j
  let E := (Finset.univ.erase i₀).biUnion L
  have hL_ge2 : ∀ i, 2 ≤ (L i).card := fun i => by
    have := leaf_card_eq (D i) (hpos i) (hsum i)
    dsimp only [L]
    omega
  have hL_disj : Set.PairwiseDisjoint (Finset.univ.erase i₀ : Finset (Fin k)) L := by
    intro i _ l _ hil
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hi hl
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
    exact hil (hleaf j i l hi hl)
  have hNE_disj : Disjoint N E := by
    rw [Finset.disjoint_left]
    intro j hjN hjE
    obtain ⟨i, _, hji⟩ := Finset.mem_biUnion.mp hjE
    have h1 := (Finset.mem_filter.mp hjN).2 i
    have h2 := (Finset.mem_filter.mp hji).2
    omega
  have hsub : N ∪ E ⊆ I₀ := by
    intro j hj
    rw [Finset.mem_union] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    rcases hj with hjN | hjE
    · exact (Finset.mem_filter.mp hjN).2 i₀
    · obtain ⟨i, hi_erase, hji⟩ := Finset.mem_biUnion.mp hjE
      have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi_erase).1
      have hDi : D i j = 1 := (Finset.mem_filter.mp hji).2
      have hne1 : D i₀ j ≠ 1 := fun h => hii₀ (hleaf j i i₀ hDi h)
      have hp := hpos i₀ j
      omega
  have hE_card : 2 * (k - 1) ≤ E.card := by
    rw [Finset.card_biUnion hL_disj]
    calc 2 * (k - 1) = ∑ _ ∈ Finset.univ.erase i₀, 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, (L i).card := Finset.sum_le_sum fun i _ => hL_ge2 i
  have hU_card : N.card + E.card ≤ I₀.card := by
    rw [← Finset.card_union_of_disjoint hNE_disj]
    exact Finset.card_le_card hsub
  dsimp only [N, I₀] at hU_card
  omega

private lemma disjoint_deleteIncidenceSet_deg_sum_ge {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ P₂ : SimpleGraph V) (hdisj : Disjoint P₁.edgeSet P₂.edgeSet)
    (w u : V) (huw : u ≠ w)
    (hd1 : (P₁.neighborSet u).ncard = 2) (hd2 : (P₂.neighborSet u).ncard = 2) :
    3 ≤ ((P₁.deleteIncidenceSet w).neighborSet u).ncard +
      ((P₂.deleteIncidenceSet w).neighborSet u).ncard := by
  have h1 := ncard_neighborSet_deleteIncidenceSet_ge P₁ w u huw
  have h2 := ncard_neighborSet_deleteIncidenceSet_ge P₂ w u huw
  by_contra hlt
  have hlt1 : ((P₁.deleteIncidenceSet w).neighborSet u).ncard = 1 := by omega
  have hlt2 : ((P₂.deleteIncidenceSet w).neighborSet u).ncard = 1 := by omega
  classical
  have hnot1 : w ∈ P₁.neighborFinset u := by
    by_contra hnm
    have hn : (P₁.deleteIncidenceSet w).neighborFinset u = P₁.neighborFinset u := by
      ext y; simp only [mem_neighborFinset, SimpleGraph.deleteIncidenceSet_adj]
      exact ⟨fun h => h.1, fun h => ⟨h, huw, fun hy => hnm (hy ▸ (P₁.mem_neighborFinset _ _).mpr h)⟩⟩
    rw [ncard_neighborSet_eq_degree, SimpleGraph.degree, hn, ← SimpleGraph.degree,
      ← ncard_neighborSet_eq_degree, hd1] at hlt1
    omega
  have hnot2 : w ∈ P₂.neighborFinset u := by
    by_contra hnm
    have hn : (P₂.deleteIncidenceSet w).neighborFinset u = P₂.neighborFinset u := by
      ext y; simp only [mem_neighborFinset, SimpleGraph.deleteIncidenceSet_adj]
      exact ⟨fun h => h.1, fun h => ⟨h, huw, fun hy => hnm (hy ▸ (P₂.mem_neighborFinset _ _).mpr h)⟩⟩
    rw [ncard_neighborSet_eq_degree, SimpleGraph.degree, hn, ← SimpleGraph.degree,
      ← ncard_neighborSet_eq_degree, hd2] at hlt2
    omega
  rw [P₁.mem_neighborFinset] at hnot1
  rw [P₂.mem_neighborFinset] at hnot2
  exact (Set.disjoint_left.mp hdisj) (P₁.mem_edgeSet.mpr hnot1) (P₂.mem_edgeSet.mpr hnot2)

private lemma disjoint3_deleteIncidenceSet_deg_sum_ge {V : Type*} [Fintype V] [DecidableEq V]
    (P₀ P₁ P₂ : SimpleGraph V)
    (h01 : Disjoint P₀.edgeSet P₁.edgeSet) (h02 : Disjoint P₀.edgeSet P₂.edgeSet)
    (h12 : Disjoint P₁.edgeSet P₂.edgeSet)
    (w u : V) (huw : u ≠ w)
    (hd0 : (P₀.neighborSet u).ncard = 2) (hd1 : (P₁.neighborSet u).ncard = 2)
    (hd2 : (P₂.neighborSet u).ncard = 2) :
    5 ≤ ((P₀.deleteIncidenceSet w).neighborSet u).ncard +
      ((P₁.deleteIncidenceSet w).neighborSet u).ncard +
      ((P₂.deleteIncidenceSet w).neighborSet u).ncard := by
  have s01 := disjoint_deleteIncidenceSet_deg_sum_ge P₀ P₁ h01 w u huw hd0 hd1
  have s02 := disjoint_deleteIncidenceSet_deg_sum_ge P₀ P₂ h02 w u huw hd0 hd2
  have s12 := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ h12 w u huw hd1 hd2
  omega

private lemma exists_adj_ne_of_deg_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u x : V) (hdeg : 2 ≤ (G.neighborSet u).ncard) :
    ∃ y : V, G.Adj u y ∧ y ≠ x := by
  classical
  rw [ncard_neighborSet_eq_degree, SimpleGraph.degree] at hdeg
  have hpos : 0 < ((G.neighborFinset u).erase x).card := by
    by_cases hx : x ∈ G.neighborFinset u
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase, mem_neighborFinset] at hy
  exact ⟨y, hy.2, hy.1⟩

private lemma fin3_exhaust (a b c x : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x = a ∨ x = b ∨ x = c := by
  by_contra h
  push Not at h
  have h1 : x.val ≠ a.val := Fin.val_ne_of_ne h.1
  have h2 : x.val ≠ b.val := Fin.val_ne_of_ne h.2.1
  have h3 : x.val ≠ c.val := Fin.val_ne_of_ne h.2.2
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have hac' : a.val ≠ c.val := Fin.val_ne_of_ne hac
  have hbc' : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  omega

private lemma fin3_other_one (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact (hab rfl).elim
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact (hab rfl).elim

private lemma fin3_sum_perm (f : Fin 3 → ℕ) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f 0 + f 1 + f 2 = f a + f b + f c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> omega

private lemma ncard_delete_four_hit_ge {V : Type*} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V) (hdeg : ∀ z, (P.neighborSet z).ncard ≤ 2)
    (α β w : V) (hPα : (P.neighborSet α).ncard = 1) (hPβ : (P.neighborSet β).ncard = 1)
    (u₁ v₁ u₂ v₂ : V)
    (hhit : u₁ = α ∨ u₁ = β ∨ v₁ = α ∨ v₁ = β ∨ u₂ = α ∨ u₂ = β ∨ v₂ = α ∨ v₂ = β) :
    P.edgeSet.ncard - 9 ≤
      ([u₁, v₁, u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
        (P.deleteIncidenceSet w)).edgeSet.ncard := by
  let F := P.deleteIncidenceSet w
  have hF_le : F ≤ P := SimpleGraph.deleteIncidenceSet_le P w
  have hF_deg : ∀ z, (F.neighborSet z).ncard ≤ 2 := fun z =>
    (ncard_neighborSet_le_of_le hF_le z).trans (hdeg z)
  have hF_card : P.edgeSet.ncard - 2 ≤ F.edgeSet.ncard := by
    have := ncard_deleteIncidenceSet_ge P w
    have := hdeg w
    dsimp only [F]
    omega
  have hFα : (F.neighborSet α).ncard ≤ 1 := (ncard_neighborSet_le_of_le hF_le α).trans_eq hPα
  have hFβ : (F.neighborSet β).ncard ≤ 1 := (ncard_neighborSet_le_of_le hF_le β).trans_eq hPβ
  have h_ex : ∃ a ∈ [u₁, v₁, u₂, v₂], (F.neighborSet a).ncard ≤ 1 := by
    rcases hhit with h | h | h | h | h | h | h | h
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
  have hsum := (list_sum_le_of_exists_le_one (fun z => (F.neighborSet z).ncard) hF_deg
    [u₁, v₁, u₂, v₂]).2 h_ex (by simp)
  have hdel := foldl_deleteIncidenceSet_ncard_ge F [u₁, v₁, u₂, v₂]
  simp only [List.length_cons, List.length_nil] at hsum
  dsimp only [F] at *
  omega

private lemma ncard_delete_six_hit_ge {V : Type*} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V) (hdeg : ∀ z, (P.neighborSet z).ncard ≤ 2)
    (α β w : V) (hPα : (P.neighborSet α).ncard = 1) (hPβ : (P.neighborSet β).ncard = 1)
    (u₀ v₀ u₁ v₁ u₂ v₂ : V)
    (hhit : u₀ = α ∨ u₀ = β ∨ v₀ = α ∨ v₀ = β ∨ u₁ = α ∨ u₁ = β ∨ v₁ = α ∨ v₁ = β ∨
      u₂ = α ∨ u₂ = β ∨ v₂ = α ∨ v₂ = β) :
    P.edgeSet.ncard - 13 ≤
      ([u₀, v₀, u₁, v₁, u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
        (P.deleteIncidenceSet w)).edgeSet.ncard := by
  let F := P.deleteIncidenceSet w
  have hF_le : F ≤ P := SimpleGraph.deleteIncidenceSet_le P w
  have hF_deg : ∀ z, (F.neighborSet z).ncard ≤ 2 := fun z =>
    (ncard_neighborSet_le_of_le hF_le z).trans (hdeg z)
  have hF_card : P.edgeSet.ncard - 2 ≤ F.edgeSet.ncard := by
    have := ncard_deleteIncidenceSet_ge P w
    have := hdeg w
    dsimp only [F]
    omega
  have hFα : (F.neighborSet α).ncard ≤ 1 := (ncard_neighborSet_le_of_le hF_le α).trans_eq hPα
  have hFβ : (F.neighborSet β).ncard ≤ 1 := (ncard_neighborSet_le_of_le hF_le β).trans_eq hPβ
  have h_ex : ∃ a ∈ [u₀, v₀, u₁, v₁, u₂, v₂], (F.neighborSet a).ncard ≤ 1 := by
    rcases hhit with h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
    · exact ⟨α, by simp [h], hFα⟩
    · exact ⟨β, by simp [h], hFβ⟩
  have hsum := (list_sum_le_of_exists_le_one (fun z => (F.neighborSet z).ncard) hF_deg
    [u₀, v₀, u₁, v₁, u₂, v₂]).2 h_ex (by simp)
  have hdel := foldl_deleteIncidenceSet_ncard_ge F [u₀, v₀, u₁, v₁, u₂, v₂]
  simp only [List.length_cons, List.length_nil] at hsum
  dsimp only [F] at *
  omega

private lemma lemmaB_double_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ P₂ P₃ : SimpleGraph V)
    (hdisj12 : Disjoint P₁.edgeSet P₂.edgeSet)
    (hdeg1 : ∀ z, (P₁.neighborSet z).ncard ≤ 2)
    (hdeg2 : ∀ z, (P₂.neighborSet z).ncard ≤ 2)
    (hdeg3 : ∀ z, (P₃.neighborSet z).ncard ≤ 2)
    (he1 : 7 ≤ P₁.edgeSet.ncard) (he2 : 7 ≤ P₂.edgeSet.ncard)
    (α β w : V) (hαβ : α ≠ β)
    (h3α : (P₃.neighborSet α).ncard = 1) (h3β : (P₃.neighborSet β).ncard = 1)
    (h1α : (P₁.neighborSet α).ncard = 2) (h1β : (P₁.neighborSet β).ncard = 2)
    (h2α : (P₂.neighborSet α).ncard = 2) (h2β : (P₂.neighborSet β).ncard = 2) :
    ∃ u₁ v₁ u₂ v₂ : V,
      (P₁.deleteIncidenceSet w).Adj u₁ v₁ ∧
      (P₂.deleteIncidenceSet w).Adj u₂ v₂ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      P₃.edgeSet.ncard - 8 ≤
        ([u₁, v₁, u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
          (P₃.deleteIncidenceSet w)).edgeSet.ncard := by
  let F₁ := P₁.deleteIncidenceSet w
  let F₂ := P₂.deleteIncidenceSet w
  let F₃ := P₃.deleteIncidenceSet w
  have hF1_le : F₁ ≤ P₁ := SimpleGraph.deleteIncidenceSet_le P₁ w
  have hF2_le : F₂ ≤ P₂ := SimpleGraph.deleteIncidenceSet_le P₂ w
  have hF3_le : F₃ ≤ P₃ := SimpleGraph.deleteIncidenceSet_le P₃ w
  have hF1_deg : ∀ z, (F₁.neighborSet z).ncard ≤ 2 := fun z =>
    (ncard_neighborSet_le_of_le hF1_le z).trans (hdeg1 z)
  have hF2_deg : ∀ z, (F₂.neighborSet z).ncard ≤ 2 := fun z =>
    (ncard_neighborSet_le_of_le hF2_le z).trans (hdeg2 z)
  have hF3_deg : ∀ z, (F₃.neighborSet z).ncard ≤ 2 := fun z =>
    (ncard_neighborSet_le_of_le hF3_le z).trans (hdeg3 z)
  have hF1_card : 5 ≤ F₁.edgeSet.ncard := by
    have := ncard_deleteIncidenceSet_ge P₁ w; have := hdeg1 w; dsimp only [F₁]; omega
  have hF2_card : 5 ≤ F₂.edgeSet.ncard := by
    have := ncard_deleteIncidenceSet_ge P₂ w; have := hdeg2 w; dsimp only [F₂]; omega
  have hF3α : (F₃.neighborSet α).ncard ≤ 1 := (ncard_neighborSet_le_of_le hF3_le α).trans_eq h3α
  have hF3β : (F₃.neighborSet β).ncard ≤ 1 := (ncard_neighborSet_le_of_le hF3_le β).trans_eq h3β
  by_cases hw0 : (P₃.neighborSet w).ncard = 0
  · obtain ⟨u₁, v₁, huv1⟩ := exists_adj_of_one_le_edgeSet_ncard F₁ (by omega)
    have hF2_del : 1 ≤ ([u₁, v₁].foldl SimpleGraph.deleteIncidenceSet F₂).edgeSet.ncard := by
      have := foldl_deleteIncidenceSet_maxdeg_ge F₂ hF2_deg [u₁, v₁]
      simp only [List.length_cons, List.length_nil] at this
      omega
    obtain ⟨u₂, v₂, huv2⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF2_del
    rw [foldl_deleteIncidenceSet_adj] at huv2
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv2
    obtain ⟨⟨hu2_1, hu2_2⟩, ⟨hv2_1, hv2_2⟩⟩ := huv2.2
    have hF3_card : P₃.edgeSet.ncard ≤ F₃.edgeSet.ncard := by
      have := ncard_deleteIncidenceSet_ge P₃ w; dsimp only [F₃]; omega
    have hF3_del := foldl_deleteIncidenceSet_maxdeg_ge F₃ hF3_deg [u₁, v₁, u₂, v₂]
    simp only [List.length_cons, List.length_nil] at hF3_del
    dsimp only [F₃] at *
    exact ⟨u₁, v₁, u₂, v₂, huv1, huv2.1, Ne.symm hu2_1, Ne.symm hv2_1,
      Ne.symm hu2_2, Ne.symm hv2_2, by omega⟩
  · by_cases hw1 : (P₃.neighborSet w).ncard = 1
    · have hF3_card : P₃.edgeSet.ncard - 1 ≤ F₃.edgeSet.ncard := by
        have := ncard_deleteIncidenceSet_ge P₃ w; dsimp only [F₃]; omega
      have h_nonw : ∃ a : V, a ≠ w ∧ (P₃.neighborSet a).ncard = 1 ∧ (P₁.neighborSet a).ncard = 2 := by
        by_cases hαw : α = w
        · exact ⟨β, fun h => hαβ (hαw.trans h.symm), h3β, h1β⟩
        · exact ⟨α, hαw, h3α, h1α⟩
      obtain ⟨a, haw, ha3, ha1⟩ := h_nonw
      have hF1a : 1 ≤ (F₁.neighborSet a).ncard := by
        have := ncard_neighborSet_deleteIncidenceSet_ge P₁ w a haw; dsimp only [F₁]; omega
      obtain ⟨v₁, hav1⟩ := exists_adj_of_one_le_neighborSet_ncard F₁ a hF1a
      have hF2_del : 1 ≤ ([a, v₁].foldl SimpleGraph.deleteIncidenceSet F₂).edgeSet.ncard := by
        have := foldl_deleteIncidenceSet_maxdeg_ge F₂ hF2_deg [a, v₁]
        simp only [List.length_cons, List.length_nil] at this
        omega
      obtain ⟨u₂, v₂, huv2⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF2_del
      rw [foldl_deleteIncidenceSet_adj] at huv2
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv2
      obtain ⟨⟨hu2_1, hu2_2⟩, ⟨hv2_1, hv2_2⟩⟩ := huv2.2
      have hF3_del := foldl_deleteIncidenceSet_ncard_ge F₃ [a, v₁, u₂, v₂]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hF3_del
      have hF3a : (F₃.neighborSet a).ncard ≤ 1 := (ncard_neighborSet_le_of_le hF3_le a).trans_eq ha3
      have := hF3_deg v₁; have := hF3_deg u₂; have := hF3_deg v₂
      dsimp only [F₃] at *
      exact ⟨a, v₁, u₂, v₂, hav1, huv2.1, Ne.symm hu2_1, Ne.symm hv2_1,
        Ne.symm hu2_2, Ne.symm hv2_2, by omega⟩
    · have hF3_card : P₃.edgeSet.ncard - 2 ≤ F₃.edgeSet.ncard := by
        have := ncard_deleteIncidenceSet_ge P₃ w; have := hdeg3 w; dsimp only [F₃]; omega
      have hαw : α ≠ w := by
        intro h; subst h; have := hdeg3 α; omega
      have hβw : β ≠ w := by
        intro h; subst h; have := hdeg3 β; omega
      by_cases h1_edge : F₁.Adj α β
      · have hF2_del : 1 ≤ ([α, β].foldl SimpleGraph.deleteIncidenceSet F₂).edgeSet.ncard := by
          have := foldl_deleteIncidenceSet_maxdeg_ge F₂ hF2_deg [α, β]
          simp only [List.length_cons, List.length_nil] at this
          omega
        obtain ⟨u₂, v₂, huv2⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF2_del
        rw [foldl_deleteIncidenceSet_adj] at huv2
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv2
        obtain ⟨⟨hu2_1, hu2_2⟩, ⟨hv2_1, hv2_2⟩⟩ := huv2.2
        have hF3_del := foldl_deleteIncidenceSet_ncard_ge F₃ [α, β, u₂, v₂]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hF3_del
        have := hF3_deg u₂; have := hF3_deg v₂
        dsimp only [F₃] at *
        exact ⟨α, β, u₂, v₂, h1_edge, huv2.1, Ne.symm hu2_1, Ne.symm hv2_1,
          Ne.symm hu2_2, Ne.symm hv2_2, by omega⟩
      · by_cases h2_edge : F₂.Adj α β
        · have hF1_del : 1 ≤ ([α, β].foldl SimpleGraph.deleteIncidenceSet F₁).edgeSet.ncard := by
            have := foldl_deleteIncidenceSet_maxdeg_ge F₁ hF1_deg [α, β]
            simp only [List.length_cons, List.length_nil] at this
            omega
          obtain ⟨u₁, v₁, huv1⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF1_del
          rw [foldl_deleteIncidenceSet_adj] at huv1
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv1
          obtain ⟨⟨hu1_1, hu1_2⟩, ⟨hv1_1, hv1_2⟩⟩ := huv1.2
          have hF3_del := foldl_deleteIncidenceSet_ncard_ge F₃ [u₁, v₁, α, β]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hF3_del
          have := hF3_deg u₁; have := hF3_deg v₁
          dsimp only [F₃] at *
          exact ⟨u₁, v₁, α, β, huv1.1, h2_edge, hu1_1, hu1_2, hv1_1, hv1_2, by omega⟩
        · have hsα := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w α hαw h1α h2α
          have hsβ := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w β hβw h1β h2β
          dsimp only [F₁, F₂] at *
          have h1α_ge1 : 1 ≤ (F₁.neighborSet α).ncard := by
            have := hF2_deg α; dsimp only [F₁, F₂] at *; omega
          have h2β_ge1 : 1 ≤ (F₂.neighborSet β).ncard := by
            have := hF1_deg β; dsimp only [F₁, F₂] at *; omega
          by_cases hex : ∃ x y, F₁.Adj α x ∧ F₂.Adj β y ∧ x ≠ y
          · obtain ⟨x, y, hαx, hβy, hxy⟩ := hex
            have hxβ : x ≠ β := fun h => h1_edge (h ▸ hαx)
            have hyα : y ≠ α := fun h => h2_edge (h ▸ hβy).symm
            have hF3_del := foldl_deleteIncidenceSet_ncard_ge F₃ [α, x, β, y]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hF3_del
            have := hF3_deg x; have := hF3_deg y
            dsimp only [F₃] at *
            exact ⟨α, x, β, y, hαx, hβy, hαβ, hyα.symm, hxβ, hxy, by omega⟩
          · push Not at hex
            obtain ⟨x₀, hx₀⟩ := exists_adj_of_one_le_neighborSet_ncard F₁ α h1α_ge1
            have h2β_le1 : (F₂.neighborSet β).ncard ≤ 1 := by
              classical
              rw [ncard_neighborSet_eq_degree, SimpleGraph.degree]
              have hsub : F₂.neighborFinset β ⊆ {x₀} := by
                intro y hy
                rw [mem_neighborFinset] at hy
                rw [Finset.mem_singleton]
                exact (hex x₀ y hx₀ hy).symm
              exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x₀)
            have h1β_eq2 : 2 ≤ (F₁.neighborSet β).ncard := by dsimp only [F₁, F₂] at *; omega
            have h1α_le1 : (F₁.neighborSet α).ncard ≤ 1 := by
              by_contra h2
              have h1α_ge2 : 2 ≤ (F₁.neighborSet α).ncard := by omega
              obtain ⟨x', hx', hx'ne⟩ := exists_adj_ne_of_deg_eq_two F₁ α x₀ h1α_ge2
              obtain ⟨y₀, hy₀⟩ := exists_adj_of_one_le_neighborSet_ncard F₂ β h2β_ge1
              have hy₀x : y₀ = x₀ := (hex x₀ y₀ hx₀ hy₀).symm
              exact hx'ne ((hex x' y₀ hx' hy₀).trans hy₀x)
            have h2α_ge2 : 2 ≤ (F₂.neighborSet α).ncard := by dsimp only [F₁, F₂] at *; omega
            obtain ⟨y, hβy⟩ := exists_adj_of_one_le_neighborSet_ncard F₁ β (by omega)
            obtain ⟨x, hαx, hxy⟩ := exists_adj_ne_of_deg_eq_two F₂ α y h2α_ge2
            have hyα : y ≠ α := fun h => h1_edge (h ▸ hβy).symm
            have hxβ : x ≠ β := fun h => h2_edge (h ▸ hαx)
            have hF3_del := foldl_deleteIncidenceSet_ncard_ge F₃ [β, y, α, x]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hF3_del
            have := hF3_deg x; have := hF3_deg y
            dsimp only [F₃] at *
            exact ⟨β, y, α, x, hβy, hαx, hαβ.symm, hxβ.symm, hyα, hxy.symm, by omega⟩

private lemma lemmaC_dual_target {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ P₂ P₃ P₄ : SimpleGraph V)
    (hdisj12 : Disjoint P₁.edgeSet P₂.edgeSet)
    (hdeg1 : ∀ z, (P₁.neighborSet z).ncard ≤ 2)
    (hdeg2 : ∀ z, (P₂.neighborSet z).ncard ≤ 2)
    (hdeg3 : ∀ z, (P₃.neighborSet z).ncard ≤ 2)
    (hdeg4 : ∀ z, (P₄.neighborSet z).ncard ≤ 2)
    (he1 : 7 ≤ P₁.edgeSet.ncard) (he2 : 7 ≤ P₂.edgeSet.ncard)
    (α₃ β₃ α₄ β₄ w : V) (h3 : α₃ ≠ β₃) (h4 : α₄ ≠ β₄)
    (hd1 : α₃ ≠ α₄) (hd2 : α₃ ≠ β₄) (hd3 : β₃ ≠ α₄) (hd4 : β₃ ≠ β₄)
    (h3α : (P₃.neighborSet α₃).ncard = 1) (h3β : (P₃.neighborSet β₃).ncard = 1)
    (h4α : (P₄.neighborSet α₄).ncard = 1) (h4β : (P₄.neighborSet β₄).ncard = 1)
    (h1_3α : (P₁.neighborSet α₃).ncard = 2) (h1_3β : (P₁.neighborSet β₃).ncard = 2)
    (h1_4α : (P₁.neighborSet α₄).ncard = 2) (h1_4β : (P₁.neighborSet β₄).ncard = 2)
    (h2_3α : (P₂.neighborSet α₃).ncard = 2) (h2_3β : (P₂.neighborSet β₃).ncard = 2)
    (h2_4α : (P₂.neighborSet α₄).ncard = 2) (h2_4β : (P₂.neighborSet β₄).ncard = 2) :
    ∃ u₁ v₁ u₂ v₂ : V,
      (P₁.deleteIncidenceSet w).Adj u₁ v₁ ∧
      (P₂.deleteIncidenceSet w).Adj u₂ v₂ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      P₃.edgeSet.ncard - 9 ≤
        ([u₁, v₁, u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
          (P₃.deleteIncidenceSet w)).edgeSet.ncard ∧
      P₄.edgeSet.ncard - 9 ≤
        ([u₁, v₁, u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
          (P₄.deleteIncidenceSet w)).edgeSet.ncard := by
  let F₁ := P₁.deleteIncidenceSet w
  let F₂ := P₂.deleteIncidenceSet w
  have hF1_le : F₁ ≤ P₁ := SimpleGraph.deleteIncidenceSet_le P₁ w
  have hF2_le : F₂ ≤ P₂ := SimpleGraph.deleteIncidenceSet_le P₂ w
  have hF1_deg : ∀ z, (F₁.neighborSet z).ncard ≤ 2 := fun z =>
    (ncard_neighborSet_le_of_le hF1_le z).trans (hdeg1 z)
  have hF2_deg : ∀ z, (F₂.neighborSet z).ncard ≤ 2 := fun z =>
    (ncard_neighborSet_le_of_le hF2_le z).trans (hdeg2 z)
  have hF1_card : 5 ≤ F₁.edgeSet.ncard := by
    have := ncard_deleteIncidenceSet_ge P₁ w; have := hdeg1 w; dsimp only [F₁]; omega
  have hF2_card : 5 ≤ F₂.edgeSet.ncard := by
    have := ncard_deleteIncidenceSet_ge P₂ w; have := hdeg2 w; dsimp only [F₂]; omega
  have hdisjF : Disjoint F₁.edgeSet F₂.edgeSet :=
    hdisj12.mono (SimpleGraph.edgeSet_mono hF1_le) (SimpleGraph.edgeSet_mono hF2_le)
  by_cases hw3 : (P₃.neighborSet w).ncard ≤ 1
  · obtain ⟨u₁, v₁, u₂, v₂, h1, h2, h12, h13, h14, h15, h4b⟩ :=
      lemmaB_double_endpoint P₁ P₂ P₄ hdisj12 hdeg1 hdeg2 hdeg4 he1 he2 α₄ β₄ w h4
        h4α h4β h1_4α h1_4β h2_4α h2_4β
    have hF3_card : P₃.edgeSet.ncard - 1 ≤ (P₃.deleteIncidenceSet w).edgeSet.ncard := by
      have := ncard_deleteIncidenceSet_ge P₃ w; omega
    have hF3_le : P₃.deleteIncidenceSet w ≤ P₃ := SimpleGraph.deleteIncidenceSet_le P₃ w
    have hF3_deg : ∀ z, ((P₃.deleteIncidenceSet w).neighborSet z).ncard ≤ 2 := fun z =>
      (ncard_neighborSet_le_of_le hF3_le z).trans (hdeg3 z)
    have h3b := foldl_deleteIncidenceSet_maxdeg_ge (P₃.deleteIncidenceSet w) hF3_deg [u₁, v₁, u₂, v₂]
    simp only [List.length_cons, List.length_nil] at h3b
    exact ⟨u₁, v₁, u₂, v₂, h1, h2, h12, h13, h14, h15, by omega, by omega⟩
  · by_cases hw4 : (P₄.neighborSet w).ncard ≤ 1
    · obtain ⟨u₁, v₁, u₂, v₂, h1, h2, h12, h13, h14, h15, h3b⟩ :=
        lemmaB_double_endpoint P₁ P₂ P₃ hdisj12 hdeg1 hdeg2 hdeg3 he1 he2 α₃ β₃ w h3
          h3α h3β h1_3α h1_3β h2_3α h2_3β
      have hF4_card : P₄.edgeSet.ncard - 1 ≤ (P₄.deleteIncidenceSet w).edgeSet.ncard := by
        have := ncard_deleteIncidenceSet_ge P₄ w; omega
      have hF4_le : P₄.deleteIncidenceSet w ≤ P₄ := SimpleGraph.deleteIncidenceSet_le P₄ w
      have hF4_deg : ∀ z, ((P₄.deleteIncidenceSet w).neighborSet z).ncard ≤ 2 := fun z =>
        (ncard_neighborSet_le_of_le hF4_le z).trans (hdeg4 z)
      have h4b := foldl_deleteIncidenceSet_maxdeg_ge (P₄.deleteIncidenceSet w) hF4_deg [u₁, v₁, u₂, v₂]
      simp only [List.length_cons, List.length_nil] at h4b
      exact ⟨u₁, v₁, u₂, v₂, h1, h2, h12, h13, h14, h15, by omega, by omega⟩
    · have hwα₃ : α₃ ≠ w := fun h => hw3 (by rw [← h, h3α])
      have hwβ₃ : β₃ ≠ w := fun h => hw3 (by rw [← h, h3β])
      have hwα₄ : α₄ ≠ w := fun h => hw4 (by rw [← h, h4α])
      have hwβ₄ : β₄ ≠ w := fun h => hw4 (by rw [← h, h4β])
      have finish_hit : ∀ u₁ v₁ u₂ v₂, F₁.Adj u₁ v₁ → F₂.Adj u₂ v₂ →
          u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
          (u₁ = α₃ ∨ u₁ = β₃ ∨ v₁ = α₃ ∨ v₁ = β₃ ∨ u₂ = α₃ ∨ u₂ = β₃ ∨ v₂ = α₃ ∨ v₂ = β₃) →
          (u₁ = α₄ ∨ u₁ = β₄ ∨ v₁ = α₄ ∨ v₁ = β₄ ∨ u₂ = α₄ ∨ u₂ = β₄ ∨ v₂ = α₄ ∨ v₂ = β₄) →
          ∃ u₁ v₁ u₂ v₂ : V,
            (P₁.deleteIncidenceSet w).Adj u₁ v₁ ∧
            (P₂.deleteIncidenceSet w).Adj u₂ v₂ ∧
            u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
            P₃.edgeSet.ncard - 9 ≤
              ([u₁, v₁, u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
                (P₃.deleteIncidenceSet w)).edgeSet.ncard ∧
            P₄.edgeSet.ncard - 9 ≤
              ([u₁, v₁, u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
                (P₄.deleteIncidenceSet w)).edgeSet.ncard :=
        fun u₁ v₁ u₂ v₂ h1 h2 h12 h13 h14 h15 hh3 hh4 =>
          ⟨u₁, v₁, u₂, v₂, h1, h2, h12, h13, h14, h15,
            ncard_delete_four_hit_ge P₃ hdeg3 α₃ β₃ w h3α h3β u₁ v₁ u₂ v₂ hh3,
            ncard_delete_four_hit_ge P₄ hdeg4 α₄ β₄ w h4α h4β u₁ v₁ u₂ v₂ hh4⟩
      by_cases hcross : ∃ (a b : V), (a = α₃ ∨ a = β₃) ∧ (b = α₄ ∨ b = β₄) ∧
          (F₁.Adj a b ∨ F₂.Adj a b)
      · obtain ⟨a, b, ha, hb, hab⟩ := hcross
        rcases hab with h1 | h2
        · have hF2_del : 1 ≤ ([a, b].foldl SimpleGraph.deleteIncidenceSet F₂).edgeSet.ncard := by
            have := foldl_deleteIncidenceSet_maxdeg_ge F₂ hF2_deg [a, b]
            simp only [List.length_cons, List.length_nil] at this; omega
          obtain ⟨u₂, v₂, huv2⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF2_del
          rw [foldl_deleteIncidenceSet_adj] at huv2
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv2
          obtain ⟨⟨hu2_1, hu2_2⟩, ⟨hv2_1, hv2_2⟩⟩ := huv2.2
          exact finish_hit a b u₂ v₂ h1 huv2.1 (Ne.symm hu2_1) (Ne.symm hv2_1)
            (Ne.symm hu2_2) (Ne.symm hv2_2)
            (by rcases ha with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl))
            (by rcases hb with rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · have hF1_del : 1 ≤ ([a, b].foldl SimpleGraph.deleteIncidenceSet F₁).edgeSet.ncard := by
            have := foldl_deleteIncidenceSet_maxdeg_ge F₁ hF1_deg [a, b]
            simp only [List.length_cons, List.length_nil] at this; omega
          obtain ⟨u₁, v₁, huv1⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF1_del
          rw [foldl_deleteIncidenceSet_adj] at huv1
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv1
          obtain ⟨⟨hu1_1, hu1_2⟩, ⟨hv1_1, hv1_2⟩⟩ := huv1.2
          exact finish_hit u₁ v₁ a b huv1.1 h2 hu1_1 hu1_2 hv1_1 hv1_2
            (by rcases ha with rfl | rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            (by rcases hb with rfl | rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · push Not at hcross
        by_cases h3_1 : F₁.Adj α₃ β₃
        · have hF2_4α : 1 ≤ (F₂.neighborSet α₄).ncard := by
            have := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w α₄ hwα₄ h1_4α h2_4α
            have := hF1_deg α₄; dsimp only [F₁, F₂] at *; omega
          obtain ⟨v₂, hv2⟩ := exists_adj_of_one_le_neighborSet_ncard F₂ α₄ hF2_4α
          have hvα₃ : v₂ ≠ α₃ := fun h => (hcross α₃ α₄ (Or.inl rfl) (Or.inl rfl)).2 (h ▸ hv2.symm)
          have hvβ₃ : v₂ ≠ β₃ := fun h => (hcross β₃ α₄ (Or.inr rfl) (Or.inl rfl)).2 (h ▸ hv2.symm)
          exact finish_hit α₃ β₃ α₄ v₂ h3_1 hv2 hd1 hvα₃.symm hd3 hvβ₃.symm
            (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · by_cases h3_2 : F₂.Adj α₃ β₃
          · have hF1_4α : 1 ≤ (F₁.neighborSet α₄).ncard := by
              have := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w α₄ hwα₄ h1_4α h2_4α
              have := hF2_deg α₄; dsimp only [F₁, F₂] at *; omega
            obtain ⟨v₁, hv1⟩ := exists_adj_of_one_le_neighborSet_ncard F₁ α₄ hF1_4α
            have hvα₃ : v₁ ≠ α₃ := fun h => (hcross α₃ α₄ (Or.inl rfl) (Or.inl rfl)).1 (h ▸ hv1.symm)
            have hvβ₃ : v₁ ≠ β₃ := fun h => (hcross β₃ α₄ (Or.inr rfl) (Or.inl rfl)).1 (h ▸ hv1.symm)
            exact finish_hit α₄ v₁ α₃ β₃ hv1 h3_2 hd1.symm hd3.symm hvα₃ hvβ₃
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Or.inl rfl)
          · by_cases h4_1 : F₁.Adj α₄ β₄
            · have hF2_3α : 1 ≤ (F₂.neighborSet α₃).ncard := by
                have := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w α₃ hwα₃ h1_3α h2_3α
                have := hF1_deg α₃; dsimp only [F₁, F₂] at *; omega
              obtain ⟨v₂, hv2⟩ := exists_adj_of_one_le_neighborSet_ncard F₂ α₃ hF2_3α
              have hvα₄ : v₂ ≠ α₄ := fun h => (hcross α₃ α₄ (Or.inl rfl) (Or.inl rfl)).2 (h ▸ hv2)
              have hvβ₄ : v₂ ≠ β₄ := fun h => (hcross α₃ β₄ (Or.inl rfl) (Or.inr rfl)).2 (h ▸ hv2)
              exact finish_hit α₄ β₄ α₃ v₂ h4_1 hv2 hd1.symm hvα₄.symm hd2.symm hvβ₄.symm
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Or.inl rfl)
            · by_cases h4_2 : F₂.Adj α₄ β₄
              · have hF1_3α : 1 ≤ (F₁.neighborSet α₃).ncard := by
                  have := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w α₃ hwα₃ h1_3α h2_3α
                  have := hF2_deg α₃; dsimp only [F₁, F₂] at *; omega
                obtain ⟨v₁, hv1⟩ := exists_adj_of_one_le_neighborSet_ncard F₁ α₃ hF1_3α
                have hvα₄ : v₁ ≠ α₄ := fun h => (hcross α₃ α₄ (Or.inl rfl) (Or.inl rfl)).1 (h ▸ hv1)
                have hvβ₄ : v₁ ≠ β₄ := fun h => (hcross α₃ β₄ (Or.inl rfl) (Or.inr rfl)).1 (h ▸ hv1)
                exact finish_hit α₃ v₁ α₄ β₄ hv1 h4_2 hd1 hd2 hvα₄ hvβ₄
                  (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              · have hs4α := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w α₄ hwα₄ h1_4α h2_4α
                have hs4β := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w β₄ hwβ₄ h1_4β h2_4β
                have hs3α := disjoint_deleteIncidenceSet_deg_sum_ge P₁ P₂ hdisj12 w α₃ hwα₃ h1_3α h2_3α
                have step : ∀ (G₁ G₂ : SimpleGraph V),
                    (∀ z, (G₁.neighborSet z).ncard ≤ 2) →
                    (∀ z, (G₂.neighborSet z).ncard ≤ 2) →
                    1 ≤ (G₁.neighborSet α₃).ncard →
                    3 ≤ (G₂.neighborSet α₄).ncard + (G₂.neighborSet β₄).ncard →
                    (∀ a b, (a = α₃ ∨ a = β₃) → (b = α₄ ∨ b = β₄) → ¬ G₁.Adj a b ∧ ¬ G₂.Adj a b) →
                    ¬ G₁.Adj α₃ β₃ → ¬ G₂.Adj α₄ β₄ →
                    ∃ u₁ v₁ u₂ v₂ : V, G₁.Adj u₁ v₁ ∧ G₂.Adj u₂ v₂ ∧
                      u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
                      (u₁ = α₃ ∨ u₁ = β₃ ∨ v₁ = α₃ ∨ v₁ = β₃ ∨ u₂ = α₃ ∨ u₂ = β₃ ∨ v₂ = α₃ ∨ v₂ = β₃) ∧
                      (u₁ = α₄ ∨ u₁ = β₄ ∨ v₁ = α₄ ∨ v₁ = β₄ ∨ u₂ = α₄ ∨ u₂ = β₄ ∨ v₂ = α₄ ∨ v₂ = β₄) := by
                  intro G₁ G₂ _ hG2 hG1_3 hG2_4 hnc hna3 hna4
                  obtain ⟨x, hx⟩ := exists_adj_of_one_le_neighborSet_ncard G₁ α₃ hG1_3
                  have hx_not : x ≠ α₄ ∧ x ≠ β₄ :=
                    ⟨fun h => (hnc α₃ α₄ (Or.inl rfl) (Or.inl rfl)).1 (h ▸ hx),
                     fun h => (hnc α₃ β₄ (Or.inl rfl) (Or.inr rfl)).1 (h ▸ hx)⟩
                  have hchoose : ∃ u₂ v₂, G₂.Adj u₂ v₂ ∧ (u₂ = α₄ ∨ u₂ = β₄) ∧ v₂ ≠ x := by
                    by_cases ha4 : 2 ≤ (G₂.neighborSet α₄).ncard
                    · obtain ⟨v₂, hv2, hne⟩ := exists_adj_ne_of_deg_eq_two G₂ α₄ x ha4
                      exact ⟨α₄, v₂, hv2, Or.inl rfl, hne⟩
                    · have hb4 : 2 ≤ (G₂.neighborSet β₄).ncard := by omega
                      obtain ⟨v₂, hv2, hne⟩ := exists_adj_ne_of_deg_eq_two G₂ β₄ x hb4
                      exact ⟨β₄, v₂, hv2, Or.inr rfl, hne⟩
                  obtain ⟨u₂, v₂, hu2v2, hu2mem, hv2x⟩ := hchoose
                  have hu2_ne_a3 : α₃ ≠ u₂ := by
                    rcases hu2mem with rfl | rfl <;> [exact hd1; exact hd2]
                  have hv2_ne_a3 : α₃ ≠ v₂ := by
                    rcases hu2mem with h | h
                    · exact fun h' => (hnc α₃ α₄ (Or.inl rfl) (Or.inl rfl)).2 (h ▸ h' ▸ hu2v2.symm)
                    · exact fun h' => (hnc α₃ β₄ (Or.inl rfl) (Or.inr rfl)).2 (h ▸ h' ▸ hu2v2.symm)
                  have hx_ne_u2 : x ≠ u₂ := by
                    rcases hu2mem with rfl | rfl <;> [exact hx_not.1; exact hx_not.2]
                  exact ⟨α₃, x, u₂, v₂, hx, hu2v2, hu2_ne_a3, hv2_ne_a3, hx_ne_u2, hv2x.symm,
                    Or.inl rfl,
                    by rcases hu2mem with rfl | rfl
                       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
                by_cases hs24 : 3 ≤ (F₂.neighborSet α₄).ncard + (F₂.neighborSet β₄).ncard
                · obtain ⟨u₁, v₁, u₂, v₂, h1, h2, h12, h13, h14, h15, hh3, hh4⟩ :=
                    step F₁ F₂ hF1_deg hF2_deg
                      (by have := hF2_deg α₃; dsimp only [F₁, F₂] at *; omega) hs24
                      (fun a b ha hb => hcross a b ha hb) h3_1 h4_2
                  exact finish_hit u₁ v₁ u₂ v₂ h1 h2 h12 h13 h14 h15 hh3 hh4
                · have hs14 : 3 ≤ (F₁.neighborSet α₄).ncard + (F₁.neighborSet β₄).ncard := by
                    dsimp only [F₁, F₂] at *; omega
                  obtain ⟨u₂, v₂, u₁, v₁, h2, h1, h21, h23, h24, h25, hh3, hh4⟩ :=
                    step F₂ F₁ hF2_deg hF1_deg
                      (by have := hF1_deg α₃; dsimp only [F₁, F₂] at *; omega) hs14
                      (fun a b ha hb => ⟨(hcross a b ha hb).2, (hcross a b ha hb).1⟩) h3_2 h4_1
                  exact finish_hit u₁ v₁ u₂ v₂ h1 h2 h21.symm h24.symm h23.symm h25.symm
                    (by rcases hh3 with h | h | h | h | h | h | h | h
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                        · exact Or.inl h
                        · exact Or.inr (Or.inl h)
                        · exact Or.inr (Or.inr (Or.inl h))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
                    (by rcases hh4 with h | h | h | h | h | h | h | h
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                        · exact Or.inl h
                        · exact Or.inr (Or.inl h)
                        · exact Or.inr (Or.inr (Or.inl h))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl h))))

private lemma lemmaC'_triple_target_aux {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin 6 → SimpleGraph V)
    (hdisj : ∀ i l : Fin 6, i ≠ l → Disjoint (P i).edgeSet (P l).edgeSet)
    (hacyc : ∀ i : Fin 6, (P i).IsAcyclic)
    (hdeg : ∀ i : Fin 6, ∀ z, ((P i).neighborSet z).ncard ≤ 2)
    (he_src : ∀ i : Fin 3, 11 ≤ (P (i.castAdd 3)).edgeSet.ncard)
    (α β : Fin 6 → V)
    (hαβ : ∀ i : Fin 6, α i ≠ β i)
    (hend_disj : ∀ i l : Fin 6, i ≠ l → α i ≠ α l ∧ α i ≠ β l ∧ β i ≠ β l)
    (hend_deg1 : ∀ i : Fin 6,
      ((P i).neighborSet (α i)).ncard = 1 ∧ ((P i).neighborSet (β i)).ncard = 1)
    (hend_deg2 : ∀ i l : Fin 6, i ≠ l →
      ((P i).neighborSet (α l)).ncard = 2 ∧ ((P i).neighborSet (β l)).ncard = 2)
    (w : V)
    (h_int : ∀ j : Fin 3, 2 ≤ ((P (Fin.natAdd 3 j)).neighborSet w).ncard) :
    ∃ u v : Fin 3 → V,
      (∀ i : Fin 3, ((P (i.castAdd 3)).deleteIncidenceSet w).Adj (u i) (v i)) ∧
      (∀ i l : Fin 3, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l) ∧
      ∀ j : Fin 3,
        ∃ i : Fin 3, u i = α (Fin.natAdd 3 j) ∨ u i = β (Fin.natAdd 3 j) ∨
          v i = α (Fin.natAdd 3 j) ∨ v i = β (Fin.natAdd 3 j) := by
  let F : Fin 6 → SimpleGraph V := fun i => (P i).deleteIncidenceSet w
  have hF_le : ∀ i, F i ≤ P i := fun i => SimpleGraph.deleteIncidenceSet_le (P i) w
  have hF_deg : ∀ i z, ((F i).neighborSet z).ncard ≤ 2 := fun i z =>
    (ncard_neighborSet_le_of_le (hF_le i) z).trans (hdeg i z)
  have hF_card : ∀ i : Fin 3, 9 ≤ (F (i.castAdd 3)).edgeSet.ncard := fun i => by
    have := ncard_deleteIncidenceSet_ge (P (i.castAdd 3)) w
    have := hdeg (i.castAdd 3) w
    have := he_src i
    dsimp only [F]
    omega
  have hw_ne : ∀ j : Fin 3, α (Fin.natAdd 3 j) ≠ w ∧ β (Fin.natAdd 3 j) ≠ w := by
    intro j
    have hj := h_int j
    have h1 := hend_deg1 (Fin.natAdd 3 j)
    exact ⟨fun h => by rw [h] at h1; omega, fun h => by rw [h] at h1; omega⟩
  have hdisj_src : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ →
      Disjoint (F (i₁.castAdd 3)).edgeSet (F (i₂.castAdd 3)).edgeSet := by
    intro i₁ i₂ hne
    have hne' : i₁.castAdd 3 ≠ i₂.castAdd 3 := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
    exact (hdisj _ _ hne').mono (SimpleGraph.edgeSet_mono (hF_le _)) (SimpleGraph.edgeSet_mono (hF_le _))
  have build_from_fn : ∀ (u₀ v₀ u₁ v₁ u₂ v₂ : V) (i₀ i₁ i₂ : Fin 3),
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      (F (i₀.castAdd 3)).Adj u₀ v₀ → (F (i₁.castAdd 3)).Adj u₁ v₁ → (F (i₂.castAdd 3)).Adj u₂ v₂ →
      u₀ ≠ u₁ → u₀ ≠ v₁ → v₀ ≠ u₁ → v₀ ≠ v₁ →
      u₀ ≠ u₂ → u₀ ≠ v₂ → v₀ ≠ u₂ → v₀ ≠ v₂ →
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      (∀ j : Fin 3, ∃ a ∈ [u₀, v₀, u₁, v₁, u₂, v₂],
        a = α (Fin.natAdd 3 j) ∨ a = β (Fin.natAdd 3 j)) →
      ∃ u v : Fin 3 → V,
        (∀ i : Fin 3, (F (i.castAdd 3)).Adj (u i) (v i)) ∧
        (∀ i l : Fin 3, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l) ∧
        ∀ j : Fin 3,
          ∃ i : Fin 3, u i = α (Fin.natAdd 3 j) ∨ u i = β (Fin.natAdd 3 j) ∨
            v i = α (Fin.natAdd 3 j) ∨ v i = β (Fin.natAdd 3 j) := by
    intro u₀ v₀ u₁ v₁ u₂ v₂ i₀ i₁ i₂ h01 h02 h12 ha0 ha1 ha2
      d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 hhit
    let u : Fin 3 → V := fun i => if i = i₀ then u₀ else if i = i₁ then u₁ else u₂
    let v : Fin 3 → V := fun i => if i = i₀ then v₀ else if i = i₁ then v₁ else v₂
    have hi_cases : ∀ i : Fin 3, i = i₀ ∨ i = i₁ ∨ i = i₂ :=
      fun i => fin3_exhaust i₀ i₁ i₂ i h01 h02 h12
    refine ⟨u, v, fun i => ?_, fun i l hil => ?_, fun j => ?_⟩
    · rcases hi_cases i with rfl | rfl | rfl
      · simpa [u, v] using ha0
      · simpa [u, v, h01.symm] using ha1
      · simpa [u, v, h02.symm, h12.symm] using ha2
    · rcases hi_cases i with rfl | rfl | rfl <;> rcases hi_cases l with rfl | rfl | rfl
      · exact (hil rfl).elim
      · simpa [u, v, h01.symm] using ⟨d1, d2, d4⟩
      · simpa [u, v, h02.symm, h12.symm] using ⟨d5, d6, d8⟩
      · simpa [u, v, h01.symm] using ⟨d1.symm, d3.symm, d4.symm⟩
      · exact (hil rfl).elim
      · simpa [u, v, h01.symm, h02.symm, h12.symm] using ⟨d9, d10, d12⟩
      · simpa [u, v, h02.symm, h12.symm] using ⟨d5.symm, d7.symm, d8.symm⟩
      · simpa [u, v, h01.symm, h02.symm, h12.symm] using ⟨d9.symm, d11.symm, d12.symm⟩
      · exact (hil rfl).elim
    · obtain ⟨a, ha_mem, ha_eq⟩ := hhit j
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨i₀, by dsimp only [u]; rw [if_pos rfl]; rcases ha_eq with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
      · exact ⟨i₀, by dsimp only [v]; rw [if_pos rfl]; rcases ha_eq with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))⟩
      · exact ⟨i₁, by dsimp only [u]; rw [if_neg h01.symm, if_pos rfl]; rcases ha_eq with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
      · exact ⟨i₁, by dsimp only [v]; rw [if_neg h01.symm, if_pos rfl]; rcases ha_eq with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))⟩
      · exact ⟨i₂, by dsimp only [u]; rw [if_neg h02.symm, if_neg h12.symm]; rcases ha_eq with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
      · exact ⟨i₂, by dsimp only [v]; rw [if_neg h02.symm, if_neg h12.symm]; rcases ha_eq with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))⟩
  have hcross_solve : ∀ (i₀ i₁ i₂ j₀ j₁ j₂ : Fin 3),
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ → j₀ ≠ j₁ → j₀ ≠ j₂ → j₁ ≠ j₂ →
      ∀ a b : V, (a = α (Fin.natAdd 3 j₁) ∨ a = β (Fin.natAdd 3 j₁)) →
        (b = α (Fin.natAdd 3 j₂) ∨ b = β (Fin.natAdd 3 j₂)) →
        (F (i₀.castAdd 3)).Adj a b →
        ∃ u v : Fin 3 → V,
          (∀ i : Fin 3, (F (i.castAdd 3)).Adj (u i) (v i)) ∧
          (∀ i l : Fin 3, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l) ∧
          ∀ j : Fin 3,
            ∃ i : Fin 3, u i = α (Fin.natAdd 3 j) ∨ u i = β (Fin.natAdd 3 j) ∨
              v i = α (Fin.natAdd 3 j) ∨ v i = β (Fin.natAdd 3 j) := by
    intro i₀ i₁ i₂ j₀ j₁ j₂ h01 h02 h12 hj01 hj02 hj12 a b ha hb hab
    let α₀ := α (Fin.natAdd 3 j₀)
    have hα₀_ab : α₀ ≠ a ∧ α₀ ≠ b := by
      have hj01' : Fin.natAdd 3 j₀ ≠ Fin.natAdd 3 j₁ := fun h =>
        hj01 (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
      have hj02' : Fin.natAdd 3 j₀ ≠ Fin.natAdd 3 j₂ := fun h =>
        hj02 (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
      have d01 := hend_disj _ _ hj01'
      have d02 := hend_disj _ _ hj02'
      refine ⟨?_, ?_⟩
      · rcases ha with rfl | rfl <;> [exact d01.1; exact d01.2.1]
      · rcases hb with rfl | rfl <;> [exact d02.1; exact d02.2.1]
    have hsum_deg : 3 ≤ ((F (i₁.castAdd 3)).neighborSet α₀).ncard +
        ((F (i₂.castAdd 3)).neighborSet α₀).ncard := by
      have h12' : i₁.castAdd 3 ≠ i₂.castAdd 3 := fun h =>
        h12 (Fin.ext (by simpa using congrArg Fin.val h))
      have hi1j : i₁.castAdd 3 ≠ Fin.natAdd 3 j₀ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hi2j : i₂.castAdd 3 ≠ Fin.natAdd 3 j₀ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      exact disjoint_deleteIncidenceSet_deg_sum_ge (P (i₁.castAdd 3)) (P (i₂.castAdd 3))
        (hdisj _ _ h12') w α₀ (hw_ne j₀).1 (hend_deg2 _ _ hi1j).1 (hend_deg2 _ _ hi2j).1
    have hex_y : ∃ y : V, y ≠ a ∧ y ≠ b ∧
        ((F (i₁.castAdd 3)).Adj α₀ y ∨ (F (i₂.castAdd 3)).Adj α₀ y) := by
      classical
      by_contra hnone
      push Not at hnone
      have hsub1 : (F (i₁.castAdd 3)).neighborFinset α₀ ⊆ {a, b} := by
        intro y hy
        rw [mem_neighborFinset] at hy
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact (hnone y hnot.1 hnot.2).1 hy
      have hsub2 : (F (i₂.castAdd 3)).neighborFinset α₀ ⊆ {a, b} := by
        intro y hy
        rw [mem_neighborFinset] at hy
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact (hnone y hnot.1 hnot.2).2 hy
      have hdisj_ab : Disjoint ((F (i₁.castAdd 3)).neighborFinset α₀)
          ((F (i₂.castAdd 3)).neighborFinset α₀) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [mem_neighborFinset] at hy1 hy2
        exact Set.disjoint_left.mp (hdisj_src i₁ i₂ h12)
          ((F (i₁.castAdd 3)).mem_edgeSet.mpr hy1) ((F (i₂.castAdd 3)).mem_edgeSet.mpr hy2)
      have hcard_u := (Finset.card_le_card (Finset.union_subset hsub1 hsub2)).trans Finset.card_le_two
      rw [Finset.card_union_of_disjoint hdisj_ab, ← SimpleGraph.degree, ← SimpleGraph.degree,
        ← ncard_neighborSet_eq_degree, ← ncard_neighborSet_eq_degree] at hcard_u
      omega
    obtain ⟨y, hya, hyb, hyadj⟩ := hex_y
    have hj_cases : ∀ j : Fin 3, j = j₀ ∨ j = j₁ ∨ j = j₂ :=
      fun j => fin3_exhaust j₀ j₁ j₂ j hj01 hj02 hj12
    rcases hyadj with hy1 | hy2
    · have hF2_del : 1 ≤ ([a, b, α₀, y].foldl SimpleGraph.deleteIncidenceSet
          (F (i₂.castAdd 3))).edgeSet.ncard := by
        have := foldl_deleteIncidenceSet_maxdeg_ge (F (i₂.castAdd 3)) (hF_deg _) [a, b, α₀, y]
        simp only [List.length_cons, List.length_nil] at this
        have := hF_card i₂
        omega
      obtain ⟨u₂, v₂, huv2⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF2_del
      rw [foldl_deleteIncidenceSet_adj] at huv2
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv2
      obtain ⟨⟨hu2_a, hu2_b, hu2_α, hu2_y⟩, ⟨hv2_a, hv2_b, hv2_α, hv2_y⟩⟩ := huv2.2
      exact build_from_fn a b α₀ y u₂ v₂ i₀ i₁ i₂ h01 h02 h12 hab hy1 huv2.1
        hα₀_ab.1.symm hya.symm hα₀_ab.2.symm hyb.symm
        (Ne.symm hu2_a) (Ne.symm hv2_a) (Ne.symm hu2_b) (Ne.symm hv2_b)
        (Ne.symm hu2_α) (Ne.symm hv2_α) (Ne.symm hu2_y) (Ne.symm hv2_y)
        (fun j => by
          rcases hj_cases j with hj | hj | hj
          · exact ⟨α₀, by simp, Or.inl (by rw [hj])⟩
          · exact ⟨a, by simp, by rw [hj]; exact ha⟩
          · exact ⟨b, by simp, by rw [hj]; exact hb⟩)
    · have hF1_del : 1 ≤ ([a, b, α₀, y].foldl SimpleGraph.deleteIncidenceSet
          (F (i₁.castAdd 3))).edgeSet.ncard := by
        have := foldl_deleteIncidenceSet_maxdeg_ge (F (i₁.castAdd 3)) (hF_deg _) [a, b, α₀, y]
        simp only [List.length_cons, List.length_nil] at this
        have := hF_card i₁
        omega
      obtain ⟨u₁, v₁, huv1⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF1_del
      rw [foldl_deleteIncidenceSet_adj] at huv1
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv1
      obtain ⟨⟨hu1_a, hu1_b, hu1_α, hu1_y⟩, ⟨hv1_a, hv1_b, hv1_α, hv1_y⟩⟩ := huv1.2
      exact build_from_fn a b u₁ v₁ α₀ y i₀ i₁ i₂ h01 h02 h12 hab huv1.1 hy2
        (Ne.symm hu1_a) (Ne.symm hv1_a) (Ne.symm hu1_b) (Ne.symm hv1_b)
        hα₀_ab.1.symm hya.symm hα₀_ab.2.symm hyb.symm
        hu1_α hu1_y hv1_α hv1_y
        (fun j => by
          rcases hj_cases j with hj | hj | hj
          · exact ⟨α₀, by simp, Or.inl (by rw [hj])⟩
          · exact ⟨a, by simp, by rw [hj]; exact ha⟩
          · exact ⟨b, by simp, by rw [hj]; exact hb⟩)
  by_cases hsub1 : ∃ (i₀ j₁ j₂ : Fin 3) (a b : V), j₁ ≠ j₂ ∧
      (a = α (Fin.natAdd 3 j₁) ∨ a = β (Fin.natAdd 3 j₁)) ∧
      (b = α (Fin.natAdd 3 j₂) ∨ b = β (Fin.natAdd 3 j₂)) ∧
      (F (i₀.castAdd 3)).Adj a b
  · obtain ⟨i₀, j₁, j₂, a, b, hj12, ha, hb, hab⟩ := hsub1
    have h_other_i : ∃ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
      fin_cases i₀
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨j₀, hj01, hj02⟩ := fin3_other_one j₁ j₂ hj12
    obtain ⟨i₁, i₂, h01, h02, h12⟩ := h_other_i
    exact hcross_solve i₀ i₁ i₂ j₀ j₁ j₂ h01 h02 h12 hj01 hj02 hj12 a b ha hb hab
  · push Not at hsub1
    have hno_cross : ∀ (i : Fin 3) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
        ∀ a b : V, (a = α (Fin.natAdd 3 j₁) ∨ a = β (Fin.natAdd 3 j₁)) →
        (b = α (Fin.natAdd 3 j₂) ∨ b = β (Fin.natAdd 3 j₂)) → ¬ (F (i.castAdd 3)).Adj a b :=
      fun i j₁ j₂ hj a b ha hb => hsub1 i j₁ j₂ a b hj ha hb
    by_cases hsub2 : ∃ (i₀ j₀ : Fin 3),
        (F (i₀.castAdd 3)).Adj (α (Fin.natAdd 3 j₀)) (β (Fin.natAdd 3 j₀))
    · obtain ⟨i₀, j₀, hadj0⟩ := hsub2
      have h_other_i : ∃ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
        fin_cases i₀
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      have h_other_j : ∃ j₁ j₂ : Fin 3, j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ := by
        fin_cases j₀
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      obtain ⟨i₁, i₂, h01, h02, h12⟩ := h_other_i
      obtain ⟨j₁, j₂, hj01, hj02, hj12⟩ := h_other_j
      have h12' : i₁.castAdd 3 ≠ i₂.castAdd 3 := fun h =>
        h12 (Fin.ext (by simpa using congrArg Fin.val h))
      have hd_end : ∀ ja jb : Fin 3, ja ≠ jb →
          α (Fin.natAdd 3 ja) ≠ α (Fin.natAdd 3 jb) ∧
          α (Fin.natAdd 3 ja) ≠ β (Fin.natAdd 3 jb) ∧
          β (Fin.natAdd 3 ja) ≠ α (Fin.natAdd 3 jb) ∧
          β (Fin.natAdd 3 ja) ≠ β (Fin.natAdd 3 jb) := by
        intro ja jb hne
        have hne' : Fin.natAdd 3 ja ≠ Fin.natAdd 3 jb := fun h =>
          hne (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
        have d1 := hend_disj _ _ hne'
        have d2 := hend_disj _ _ hne'.symm
        exact ⟨d1.1, d1.2.1, d2.2.1.symm, d1.2.2⟩
      have hdj01 := hd_end j₀ j₁ hj01
      have hdj02 := hd_end j₀ j₂ hj02
      have hdj12 := hd_end j₁ j₂ hj12
      have hj_cases : ∀ j : Fin 3, j = j₀ ∨ j = j₁ ∨ j = j₂ :=
        fun j => fin3_exhaust j₀ j₁ j₂ j hj01 hj02 hj12
      have hit_from_two : ∀ (ia ib : Fin 3), ia ≠ ib →
          ∀ u₁ v₁ u₂ v₂ : V, (F (ia.castAdd 3)).Adj u₁ v₁ → (F (ib.castAdd 3)).Adj u₂ v₂ →
          u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
          u₁ ≠ α (Fin.natAdd 3 j₀) → u₁ ≠ β (Fin.natAdd 3 j₀) →
          v₁ ≠ α (Fin.natAdd 3 j₀) → v₁ ≠ β (Fin.natAdd 3 j₀) →
          u₂ ≠ α (Fin.natAdd 3 j₀) → u₂ ≠ β (Fin.natAdd 3 j₀) →
          v₂ ≠ α (Fin.natAdd 3 j₀) → v₂ ≠ β (Fin.natAdd 3 j₀) →
          (u₁ = α (Fin.natAdd 3 j₁) ∨ u₁ = β (Fin.natAdd 3 j₁) ∨
            v₁ = α (Fin.natAdd 3 j₁) ∨ v₁ = β (Fin.natAdd 3 j₁) ∨
            u₂ = α (Fin.natAdd 3 j₁) ∨ u₂ = β (Fin.natAdd 3 j₁) ∨
            v₂ = α (Fin.natAdd 3 j₁) ∨ v₂ = β (Fin.natAdd 3 j₁)) →
          (u₁ = α (Fin.natAdd 3 j₂) ∨ u₁ = β (Fin.natAdd 3 j₂) ∨
            v₁ = α (Fin.natAdd 3 j₂) ∨ v₁ = β (Fin.natAdd 3 j₂) ∨
            u₂ = α (Fin.natAdd 3 j₂) ∨ u₂ = β (Fin.natAdd 3 j₂) ∨
            v₂ = α (Fin.natAdd 3 j₂) ∨ v₂ = β (Fin.natAdd 3 j₂)) →
          ia ≠ i₀ → ib ≠ i₀ →
          ∃ u v : Fin 3 → V,
            (∀ i : Fin 3, (F (i.castAdd 3)).Adj (u i) (v i)) ∧
            (∀ i l : Fin 3, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l) ∧
            ∀ j : Fin 3,
              ∃ i : Fin 3, u i = α (Fin.natAdd 3 j) ∨ u i = β (Fin.natAdd 3 j) ∨
                v i = α (Fin.natAdd 3 j) ∨ v i = β (Fin.natAdd 3 j) := by
        intro ia ib hab u₁ v₁ u₂ v₂ ha hb d1 d2 d3 d4 c1 c2 c3 c4 c5 c6 c7 c8 hh1 hh2 ha0 hb0
        exact build_from_fn (α (Fin.natAdd 3 j₀)) (β (Fin.natAdd 3 j₀)) u₁ v₁ u₂ v₂
          i₀ ia ib ha0.symm hb0.symm hab hadj0 ha hb
          c1.symm c3.symm c2.symm c4.symm c5.symm c7.symm c6.symm c8.symm d1 d2 d3 d4
          (fun j => by
            rcases hj_cases j with hj | hj | hj
            · exact ⟨α (Fin.natAdd 3 j₀), by simp, Or.inl (by rw [hj])⟩
            · rw [hj]
              rcases hh1 with h | h | h | h | h | h | h | h
              · exact ⟨u₁, by simp, Or.inl h⟩
              · exact ⟨u₁, by simp, Or.inr h⟩
              · exact ⟨v₁, by simp, Or.inl h⟩
              · exact ⟨v₁, by simp, Or.inr h⟩
              · exact ⟨u₂, by simp, Or.inl h⟩
              · exact ⟨u₂, by simp, Or.inr h⟩
              · exact ⟨v₂, by simp, Or.inl h⟩
              · exact ⟨v₂, by simp, Or.inr h⟩
            · rw [hj]
              rcases hh2 with h | h | h | h | h | h | h | h
              · exact ⟨u₁, by simp, Or.inl h⟩
              · exact ⟨u₁, by simp, Or.inr h⟩
              · exact ⟨v₁, by simp, Or.inl h⟩
              · exact ⟨v₁, by simp, Or.inr h⟩
              · exact ⟨u₂, by simp, Or.inl h⟩
              · exact ⟨u₂, by simp, Or.inr h⟩
              · exact ⟨v₂, by simp, Or.inl h⟩
              · exact ⟨v₂, by simp, Or.inr h⟩)
      have hi1j1 : i₁.castAdd 3 ≠ Fin.natAdd 3 j₁ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hi2j1 : i₂.castAdd 3 ≠ Fin.natAdd 3 j₁ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hi1j2 : i₁.castAdd 3 ≠ Fin.natAdd 3 j₂ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hi2j2 : i₂.castAdd 3 ≠ Fin.natAdd 3 j₂ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hs1_a := disjoint_deleteIncidenceSet_deg_sum_ge (P (i₁.castAdd 3)) (P (i₂.castAdd 3))
        (hdisj _ _ h12') w (α (Fin.natAdd 3 j₁)) (hw_ne j₁).1
        (hend_deg2 _ _ hi1j1).1 (hend_deg2 _ _ hi2j1).1
      have hs2_a := disjoint_deleteIncidenceSet_deg_sum_ge (P (i₁.castAdd 3)) (P (i₂.castAdd 3))
        (hdisj _ _ h12') w (α (Fin.natAdd 3 j₂)) (hw_ne j₂).1
        (hend_deg2 _ _ hi1j2).1 (hend_deg2 _ _ hi2j2).1
      have hs2_b := disjoint_deleteIncidenceSet_deg_sum_ge (P (i₁.castAdd 3)) (P (i₂.castAdd 3))
        (hdisj _ _ h12') w (β (Fin.natAdd 3 j₂)) (hw_ne j₂).2
        (hend_deg2 _ _ hi1j2).2 (hend_deg2 _ _ hi2j2).2
      have h1_j1 : 1 ≤ ((F (i₁.castAdd 3)).neighborSet (α (Fin.natAdd 3 j₁))).ncard := by
        have := hF_deg (i₂.castAdd 3) (α (Fin.natAdd 3 j₁)); dsimp only [F] at *; omega
      have h2_j1 : 1 ≤ ((F (i₂.castAdd 3)).neighborSet (α (Fin.natAdd 3 j₁))).ncard := by
        have := hF_deg (i₁.castAdd 3) (α (Fin.natAdd 3 j₁)); dsimp only [F] at *; omega
      have h1_j2 : 1 ≤ ((F (i₁.castAdd 3)).neighborSet (α (Fin.natAdd 3 j₂))).ncard := by
        have := hF_deg (i₂.castAdd 3) (α (Fin.natAdd 3 j₂)); dsimp only [F] at *; omega
      have h2_j2 : 1 ≤ ((F (i₂.castAdd 3)).neighborSet (α (Fin.natAdd 3 j₂))).ncard := by
        have := hF_deg (i₁.castAdd 3) (α (Fin.natAdd 3 j₂)); dsimp only [F] at *; omega
      by_cases h11 : (F (i₁.castAdd 3)).Adj (α (Fin.natAdd 3 j₁)) (β (Fin.natAdd 3 j₁))
      · obtain ⟨y, hy⟩ := exists_adj_of_one_le_neighborSet_ncard _ _ h2_j2
        have hya0 : y ≠ α (Fin.natAdd 3 j₀) := fun h =>
          hno_cross i₂ j₂ j₀ hj02.symm _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hy)
        have hyb0 : y ≠ β (Fin.natAdd 3 j₀) := fun h =>
          hno_cross i₂ j₂ j₀ hj02.symm _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hy)
        have hya1 : y ≠ α (Fin.natAdd 3 j₁) := fun h =>
          hno_cross i₂ j₂ j₁ hj12.symm _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hy)
        have hyb1 : y ≠ β (Fin.natAdd 3 j₁) := fun h =>
          hno_cross i₂ j₂ j₁ hj12.symm _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hy)
        exact hit_from_two i₁ i₂ h12 _ _ _ _ h11 hy
          hdj12.1 hya1.symm hdj12.2.2.1 hyb1.symm
          hdj01.1.symm hdj01.2.2.1.symm hdj01.2.1.symm hdj01.2.2.2.symm
          hdj02.1.symm hdj02.2.2.1.symm hya0 hyb0
          (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h01.symm h02.symm
      · by_cases h21 : (F (i₂.castAdd 3)).Adj (α (Fin.natAdd 3 j₁)) (β (Fin.natAdd 3 j₁))
        · obtain ⟨y, hy⟩ := exists_adj_of_one_le_neighborSet_ncard _ _ h1_j2
          have hya0 : y ≠ α (Fin.natAdd 3 j₀) := fun h =>
            hno_cross i₁ j₂ j₀ hj02.symm _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hy)
          have hyb0 : y ≠ β (Fin.natAdd 3 j₀) := fun h =>
            hno_cross i₁ j₂ j₀ hj02.symm _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hy)
          have hya1 : y ≠ α (Fin.natAdd 3 j₁) := fun h =>
            hno_cross i₁ j₂ j₁ hj12.symm _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hy)
          have hyb1 : y ≠ β (Fin.natAdd 3 j₁) := fun h =>
            hno_cross i₁ j₂ j₁ hj12.symm _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hy)
          exact hit_from_two i₂ i₁ h12.symm _ _ _ _ h21 hy
            hdj12.1 hya1.symm hdj12.2.2.1 hyb1.symm
            hdj01.1.symm hdj01.2.2.1.symm hdj01.2.1.symm hdj01.2.2.2.symm
            hdj02.1.symm hdj02.2.2.1.symm hya0 hyb0
            (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h02.symm h01.symm
        · have step2 : ∀ (ia ib : Fin 3), ia ≠ ib → ia ≠ i₀ → ib ≠ i₀ →
              1 ≤ ((F (ia.castAdd 3)).neighborSet (α (Fin.natAdd 3 j₁))).ncard →
              3 ≤ ((F (ib.castAdd 3)).neighborSet (α (Fin.natAdd 3 j₂))).ncard +
                ((F (ib.castAdd 3)).neighborSet (β (Fin.natAdd 3 j₂))).ncard →
              ∃ u v : Fin 3 → V,
                (∀ i : Fin 3, (F (i.castAdd 3)).Adj (u i) (v i)) ∧
                (∀ i l : Fin 3, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l) ∧
                ∀ j : Fin 3,
                  ∃ i : Fin 3, u i = α (Fin.natAdd 3 j) ∨ u i = β (Fin.natAdd 3 j) ∨
                    v i = α (Fin.natAdd 3 j) ∨ v i = β (Fin.natAdd 3 j) := by
            intro ia ib hab ha0 hb0 ha_j1 hb_j2
            obtain ⟨x, hx⟩ := exists_adj_of_one_le_neighborSet_ncard _ _ ha_j1
            have hxa0 : x ≠ α (Fin.natAdd 3 j₀) := fun h =>
              hno_cross ia j₁ j₀ hj01.symm _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hx)
            have hxb0 : x ≠ β (Fin.natAdd 3 j₀) := fun h =>
              hno_cross ia j₁ j₀ hj01.symm _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hx)
            have hxa2 : x ≠ α (Fin.natAdd 3 j₂) := fun h =>
              hno_cross ia j₁ j₂ hj12 _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hx)
            have hxb2 : x ≠ β (Fin.natAdd 3 j₂) := fun h =>
              hno_cross ia j₁ j₂ hj12 _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hx)
            have hch : ∃ u₂ v₂, (F (ib.castAdd 3)).Adj u₂ v₂ ∧
                (u₂ = α (Fin.natAdd 3 j₂) ∨ u₂ = β (Fin.natAdd 3 j₂)) ∧ v₂ ≠ x := by
              by_cases ha : 2 ≤ ((F (ib.castAdd 3)).neighborSet (α (Fin.natAdd 3 j₂))).ncard
              · obtain ⟨v₂, hv2, hne⟩ := exists_adj_ne_of_deg_eq_two _ _ x ha
                exact ⟨_, v₂, hv2, Or.inl rfl, hne⟩
              · have hb : 2 ≤ ((F (ib.castAdd 3)).neighborSet (β (Fin.natAdd 3 j₂))).ncard := by omega
                obtain ⟨v₂, hv2, hne⟩ := exists_adj_ne_of_deg_eq_two _ _ x hb
                exact ⟨_, v₂, hv2, Or.inr rfl, hne⟩
            obtain ⟨u₂, v₂, hu2v2, hu2mem, hv2x⟩ := hch
            have hu2_ne_a1 : α (Fin.natAdd 3 j₁) ≠ u₂ := by
              rcases hu2mem with rfl | rfl <;> [exact hdj12.1; exact hdj12.2.1]
            have hv2_ne_a1 : α (Fin.natAdd 3 j₁) ≠ v₂ := by
              rcases hu2mem with rfl | rfl
              · exact fun h => hno_cross ib j₂ j₁ hj12.symm _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hu2v2)
              · exact fun h => hno_cross ib j₂ j₁ hj12.symm _ _ (Or.inr rfl) (Or.inl rfl) (h ▸ hu2v2)
            have hx_ne_u2 : x ≠ u₂ := by
              rcases hu2mem with rfl | rfl <;> [exact hxa2; exact hxb2]
            have hu2_ne_0 : u₂ ≠ α (Fin.natAdd 3 j₀) ∧ u₂ ≠ β (Fin.natAdd 3 j₀) := by
              rcases hu2mem with rfl | rfl <;> [exact ⟨hdj02.1.symm, hdj02.2.2.1.symm⟩;
                exact ⟨hdj02.2.1.symm, hdj02.2.2.2.symm⟩]
            have hv2_ne_0 : v₂ ≠ α (Fin.natAdd 3 j₀) ∧ v₂ ≠ β (Fin.natAdd 3 j₀) := by
              rcases hu2mem with rfl | rfl
              · exact ⟨fun h => hno_cross ib j₂ j₀ hj02.symm _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hu2v2),
                  fun h => hno_cross ib j₂ j₀ hj02.symm _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hu2v2)⟩
              · exact ⟨fun h => hno_cross ib j₂ j₀ hj02.symm _ _ (Or.inr rfl) (Or.inl rfl) (h ▸ hu2v2),
                  fun h => hno_cross ib j₂ j₀ hj02.symm _ _ (Or.inr rfl) (Or.inr rfl) (h ▸ hu2v2)⟩
            exact hit_from_two ia ib hab _ _ _ _ hx hu2v2
              hu2_ne_a1 hv2_ne_a1 hx_ne_u2 hv2x.symm
              hdj01.1.symm hdj01.2.2.1.symm hxa0 hxb0
              hu2_ne_0.1 hu2_ne_0.2 hv2_ne_0.1 hv2_ne_0.2
              (Or.inl rfl)
              (by rcases hu2mem with rfl | rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ha0 hb0
          by_cases hsum2 : 3 ≤ ((F (i₂.castAdd 3)).neighborSet (α (Fin.natAdd 3 j₂))).ncard +
              ((F (i₂.castAdd 3)).neighborSet (β (Fin.natAdd 3 j₂))).ncard
          · exact step2 i₁ i₂ h12 h01.symm h02.symm h1_j1 hsum2
          · exact step2 i₂ i₁ h12.symm h02.symm h01.symm h2_j1 (by dsimp only [F] at *; omega)
    · push Not at hsub2
      have hno_same : ∀ (i j : Fin 3),
          ¬ (F (i.castAdd 3)).Adj (α (Fin.natAdd 3 j)) (β (Fin.natAdd 3 j)) := hsub2
      let M : Fin 3 → Fin 3 → ℕ := fun i j =>
        ((F (i.castAdd 3)).neighborSet (α (Fin.natAdd 3 j))).ncard +
        ((F (i.castAdd 3)).neighborSet (β (Fin.natAdd 3 j))).ncard
      have hM_le4 : ∀ i j, M i j ≤ 4 := fun i j => by
        dsimp only [M]
        have := hF_deg (i.castAdd 3) (α (Fin.natAdd 3 j))
        have := hF_deg (i.castAdd 3) (β (Fin.natAdd 3 j))
        omega
      have hM_sum : ∀ j : Fin 3, 10 ≤ M 0 j + M 1 j + M 2 j := fun j => by
        dsimp only [M, F]
        have h0_ne : ((0 : Fin 3).castAdd 3) ≠ Fin.natAdd 3 j := fun h => by
          have := congrArg Fin.val h; simp at this
        have h1_ne : ((1 : Fin 3).castAdd 3) ≠ Fin.natAdd 3 j := fun h => by
          have := congrArg Fin.val h; simp at this
        have h2_ne : ((2 : Fin 3).castAdd 3) ≠ Fin.natAdd 3 j := fun h => by
          have := congrArg Fin.val h; simp at this
        have ha := disjoint3_deleteIncidenceSet_deg_sum_ge
          (P ((0 : Fin 3).castAdd 3)) (P ((1 : Fin 3).castAdd 3)) (P ((2 : Fin 3).castAdd 3))
          (hdisj _ _ (by decide)) (hdisj _ _ (by decide)) (hdisj _ _ (by decide))
          w (α (Fin.natAdd 3 j)) (hw_ne j).1
          (hend_deg2 _ _ h0_ne).1 (hend_deg2 _ _ h1_ne).1 (hend_deg2 _ _ h2_ne).1
        have hb := disjoint3_deleteIncidenceSet_deg_sum_ge
          (P ((0 : Fin 3).castAdd 3)) (P ((1 : Fin 3).castAdd 3)) (P ((2 : Fin 3).castAdd 3))
          (hdisj _ _ (by decide)) (hdisj _ _ (by decide)) (hdisj _ _ (by decide))
          w (β (Fin.natAdd 3 j)) (hw_ne j).2
          (hend_deg2 _ _ h0_ne).2 (hend_deg2 _ _ h1_ne).2 (hend_deg2 _ _ h2_ne).2
        omega
      have hex_i2 : ∃ i₂ : Fin 3, M i₂ 2 = 4 := by
        have hsum2 := hM_sum 2
        have h0 := hM_le4 0 2; have h1 := hM_le4 1 2; have h2 := hM_le4 2 2
        by_cases h : M 0 2 = 4
        · exact ⟨0, h⟩
        · by_cases h' : M 1 2 = 4
          · exact ⟨1, h'⟩
          · exact ⟨2, by omega⟩
      obtain ⟨i₂, hi2_eq4⟩ := hex_i2
      have hex_i1 : ∃ i₁ : Fin 3, i₁ ≠ i₂ ∧ 3 ≤ M i₁ 1 := by
        have hsum1 := hM_sum 1
        have h0 := hM_le4 0 1; have h1 := hM_le4 1 1; have h2 := hM_le4 2 1
        fin_cases i₂
        · by_cases h : 3 ≤ M 1 1
          · exact ⟨1, by decide, h⟩
          · exact ⟨2, by decide, by omega⟩
        · by_cases h : 3 ≤ M 0 1
          · exact ⟨0, by decide, h⟩
          · exact ⟨2, by decide, by omega⟩
        · by_cases h : 3 ≤ M 0 1
          · exact ⟨0, by decide, h⟩
          · exact ⟨1, by decide, by omega⟩
      obtain ⟨i₁, hi12, hi1_ge3⟩ := hex_i1
      obtain ⟨i₀, hi01, hi02⟩ := fin3_other_one i₁ i₂ hi12
      have hM0_ge2 : 2 ≤ M i₀ 0 := by
        have hsum0 := hM_sum 0
        have h1 := hM_le4 i₁ 0; have h2 := hM_le4 i₂ 0
        have hperm := fin3_sum_perm (fun i => M i 0) i₀ i₁ i₂ hi01 hi02 hi12
        omega
      have hch0 : ∃ u₀ x₀ : V, (F (i₀.castAdd 3)).Adj u₀ x₀ ∧
          (u₀ = α (Fin.natAdd 3 (0 : Fin 3)) ∨ u₀ = β (Fin.natAdd 3 (0 : Fin 3))) := by
        dsimp only [M] at hM0_ge2
        by_cases ha : 1 ≤ ((F (i₀.castAdd 3)).neighborSet (α (Fin.natAdd 3 (0 : Fin 3)))).ncard
        · obtain ⟨x₀, hx0⟩ := exists_adj_of_one_le_neighborSet_ncard _ _ ha
          exact ⟨α (Fin.natAdd 3 (0 : Fin 3)), x₀, hx0, Or.inl rfl⟩
        · have hb : 1 ≤ ((F (i₀.castAdd 3)).neighborSet (β (Fin.natAdd 3 (0 : Fin 3)))).ncard := by omega
          obtain ⟨x₀, hx0⟩ := exists_adj_of_one_le_neighborSet_ncard _ _ hb
          exact ⟨β (Fin.natAdd 3 (0 : Fin 3)), x₀, hx0, Or.inr rfl⟩
      obtain ⟨u₀, x₀, hu0x0, hu0mem⟩ := hch0
      have hx₀_out : ∀ j : Fin 3, x₀ ≠ α (Fin.natAdd 3 j) ∧ x₀ ≠ β (Fin.natAdd 3 j) := by
        intro j
        rcases hu0mem with rfl | rfl
        · by_cases hj : j = 0
          · subst hj
            exact ⟨hu0x0.ne.symm, fun h => hno_same i₀ 0 (h ▸ hu0x0)⟩
          · exact ⟨fun h => hno_cross i₀ 0 j (Ne.symm hj) _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hu0x0),
              fun h => hno_cross i₀ 0 j (Ne.symm hj) _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hu0x0)⟩
        · by_cases hj : j = 0
          · subst hj
            exact ⟨fun h => hno_same i₀ 0 (h ▸ hu0x0).symm, hu0x0.ne.symm⟩
          · exact ⟨fun h => hno_cross i₀ 0 j (Ne.symm hj) _ _ (Or.inr rfl) (Or.inl rfl) (h ▸ hu0x0),
              fun h => hno_cross i₀ 0 j (Ne.symm hj) _ _ (Or.inr rfl) (Or.inr rfl) (h ▸ hu0x0)⟩
      have hch1 : ∃ u₁ x₁ : V, (F (i₁.castAdd 3)).Adj u₁ x₁ ∧
          (u₁ = α (Fin.natAdd 3 (1 : Fin 3)) ∨ u₁ = β (Fin.natAdd 3 (1 : Fin 3))) ∧ x₁ ≠ x₀ := by
        dsimp only [M] at hi1_ge3
        by_cases ha : 2 ≤ ((F (i₁.castAdd 3)).neighborSet (α (Fin.natAdd 3 (1 : Fin 3)))).ncard
        · obtain ⟨x₁, hx1, hne⟩ := exists_adj_ne_of_deg_eq_two _ _ x₀ ha
          exact ⟨α (Fin.natAdd 3 (1 : Fin 3)), x₁, hx1, Or.inl rfl, hne⟩
        · have hb : 2 ≤ ((F (i₁.castAdd 3)).neighborSet (β (Fin.natAdd 3 (1 : Fin 3)))).ncard := by omega
          obtain ⟨x₁, hx1, hne⟩ := exists_adj_ne_of_deg_eq_two _ _ x₀ hb
          exact ⟨β (Fin.natAdd 3 (1 : Fin 3)), x₁, hx1, Or.inr rfl, hne⟩
      obtain ⟨u₁, x₁, hu1x1, hu1mem, hx10⟩ := hch1
      have hx₁_out : ∀ j : Fin 3, x₁ ≠ α (Fin.natAdd 3 j) ∧ x₁ ≠ β (Fin.natAdd 3 j) := by
        intro j
        rcases hu1mem with rfl | rfl
        · by_cases hj : j = 1
          · subst hj
            exact ⟨hu1x1.ne.symm, fun h => hno_same i₁ 1 (h ▸ hu1x1)⟩
          · exact ⟨fun h => hno_cross i₁ 1 j (Ne.symm hj) _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hu1x1),
              fun h => hno_cross i₁ 1 j (Ne.symm hj) _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hu1x1)⟩
        · by_cases hj : j = 1
          · subst hj
            exact ⟨fun h => hno_same i₁ 1 (h ▸ hu1x1).symm, hu1x1.ne.symm⟩
          · exact ⟨fun h => hno_cross i₁ 1 j (Ne.symm hj) _ _ (Or.inr rfl) (Or.inl rfl) (h ▸ hu1x1),
              fun h => hno_cross i₁ 1 j (Ne.symm hj) _ _ (Or.inr rfl) (Or.inr rfl) (h ▸ hu1x1)⟩
      have hi2α : ((F (i₂.castAdd 3)).neighborSet (α (Fin.natAdd 3 (2 : Fin 3)))).ncard = 2 := by
        dsimp only [M] at hi2_eq4
        have := hF_deg (i₂.castAdd 3) (α (Fin.natAdd 3 (2 : Fin 3)))
        have := hF_deg (i₂.castAdd 3) (β (Fin.natAdd 3 (2 : Fin 3)))
        omega
      have hi2β : ((F (i₂.castAdd 3)).neighborSet (β (Fin.natAdd 3 (2 : Fin 3)))).ncard = 2 := by
        dsimp only [M] at hi2_eq4
        omega
      have hch2 : ∃ u₂ x₂ : V, (F (i₂.castAdd 3)).Adj u₂ x₂ ∧
          (u₂ = α (Fin.natAdd 3 (2 : Fin 3)) ∨ u₂ = β (Fin.natAdd 3 (2 : Fin 3))) ∧ x₂ ≠ x₀ ∧ x₂ ≠ x₁ := by
        classical
        by_contra hnone
        push Not at hnone
        have hsubα : (F (i₂.castAdd 3)).neighborFinset (α (Fin.natAdd 3 (2 : Fin 3))) ⊆ {x₀, x₁} := by
          intro z hz
          rw [mem_neighborFinset] at hz
          rw [Finset.mem_insert, Finset.mem_singleton]
          by_contra hbad
          push Not at hbad
          exact hbad.2 (hnone (α (Fin.natAdd 3 (2 : Fin 3))) z hz (Or.inl rfl) hbad.1)
        have hsubβ : (F (i₂.castAdd 3)).neighborFinset (β (Fin.natAdd 3 (2 : Fin 3))) ⊆ {x₀, x₁} := by
          intro z hz
          rw [mem_neighborFinset] at hz
          rw [Finset.mem_insert, Finset.mem_singleton]
          by_contra hbad
          push Not at hbad
          exact hbad.2 (hnone (β (Fin.natAdd 3 (2 : Fin 3))) z hz (Or.inr rfl) hbad.1)
        have hcα : (F (i₂.castAdd 3)).neighborFinset (α (Fin.natAdd 3 (2 : Fin 3))) = {x₀, x₁} := by
          apply Finset.eq_of_subset_of_card_le hsubα
          rw [← SimpleGraph.degree, ← ncard_neighborSet_eq_degree, hi2α]
          exact Finset.card_le_two
        have hcβ : (F (i₂.castAdd 3)).neighborFinset (β (Fin.natAdd 3 (2 : Fin 3))) = {x₀, x₁} := by
          apply Finset.eq_of_subset_of_card_le hsubβ
          rw [← SimpleGraph.degree, ← ncard_neighborSet_eq_degree, hi2β]
          exact Finset.card_le_two
        have hadj_ax0 : (P (i₂.castAdd 3)).Adj (α (Fin.natAdd 3 (2 : Fin 3))) x₀ :=
          hF_le _ ((by rw [← mem_neighborFinset, hcα]; simp) :
            (F (i₂.castAdd 3)).Adj (α (Fin.natAdd 3 (2 : Fin 3))) x₀)
        have hadj_ax1 : (P (i₂.castAdd 3)).Adj (α (Fin.natAdd 3 (2 : Fin 3))) x₁ :=
          hF_le _ ((by rw [← mem_neighborFinset, hcα]; simp) :
            (F (i₂.castAdd 3)).Adj (α (Fin.natAdd 3 (2 : Fin 3))) x₁)
        have hadj_bx0 : (P (i₂.castAdd 3)).Adj (β (Fin.natAdd 3 (2 : Fin 3))) x₀ :=
          hF_le _ ((by rw [← mem_neighborFinset, hcβ]; simp) :
            (F (i₂.castAdd 3)).Adj (β (Fin.natAdd 3 (2 : Fin 3))) x₀)
        have hadj_bx1 : (P (i₂.castAdd 3)).Adj (β (Fin.natAdd 3 (2 : Fin 3))) x₁ :=
          hF_le _ ((by rw [← mem_neighborFinset, hcβ]; simp) :
            (F (i₂.castAdd 3)).Adj (β (Fin.natAdd 3 (2 : Fin 3))) x₁)
        exact not_isAcyclic_of_four_cycle hadj_ax0.ne (hαβ (Fin.natAdd 3 (2 : Fin 3))) hadj_ax1.ne
          (hx₀_out 2).2 hx10.symm (hx₁_out 2).2.symm
          hadj_ax0 hadj_bx0.symm hadj_bx1 hadj_ax1.symm (hacyc _)
      obtain ⟨u₂, x₂, hu2x2, hu2mem, hx20, hx21⟩ := hch2
      have hx₂_out : ∀ j : Fin 3, x₂ ≠ α (Fin.natAdd 3 j) ∧ x₂ ≠ β (Fin.natAdd 3 j) := by
        intro j
        rcases hu2mem with rfl | rfl
        · by_cases hj : j = 2
          · subst hj
            exact ⟨hu2x2.ne.symm, fun h => hno_same i₂ 2 (h ▸ hu2x2)⟩
          · exact ⟨fun h => hno_cross i₂ 2 j (Ne.symm hj) _ _ (Or.inl rfl) (Or.inl rfl) (h ▸ hu2x2),
              fun h => hno_cross i₂ 2 j (Ne.symm hj) _ _ (Or.inl rfl) (Or.inr rfl) (h ▸ hu2x2)⟩
        · by_cases hj : j = 2
          · subst hj
            exact ⟨fun h => hno_same i₂ 2 (h ▸ hu2x2).symm, hu2x2.ne.symm⟩
          · exact ⟨fun h => hno_cross i₂ 2 j (Ne.symm hj) _ _ (Or.inr rfl) (Or.inl rfl) (h ▸ hu2x2),
              fun h => hno_cross i₂ 2 j (Ne.symm hj) _ _ (Or.inr rfl) (Or.inr rfl) (h ▸ hu2x2)⟩
      have hd01 := hend_disj (Fin.natAdd 3 (0 : Fin 3)) (Fin.natAdd 3 (1 : Fin 3)) (by decide)
      have hd10 := hend_disj (Fin.natAdd 3 (1 : Fin 3)) (Fin.natAdd 3 (0 : Fin 3)) (by decide)
      have hd02 := hend_disj (Fin.natAdd 3 (0 : Fin 3)) (Fin.natAdd 3 (2 : Fin 3)) (by decide)
      have hd20 := hend_disj (Fin.natAdd 3 (2 : Fin 3)) (Fin.natAdd 3 (0 : Fin 3)) (by decide)
      have hd12 := hend_disj (Fin.natAdd 3 (1 : Fin 3)) (Fin.natAdd 3 (2 : Fin 3)) (by decide)
      have hd21 := hend_disj (Fin.natAdd 3 (2 : Fin 3)) (Fin.natAdd 3 (1 : Fin 3)) (by decide)
      have h_u0_u1 : u₀ ≠ u₁ := by
        rcases hu0mem with rfl | rfl <;> rcases hu1mem with rfl | rfl
        · exact hd01.1
        · exact hd01.2.1
        · exact hd10.2.1.symm
        · exact hd01.2.2
      have h_u0_u2 : u₀ ≠ u₂ := by
        rcases hu0mem with rfl | rfl <;> rcases hu2mem with rfl | rfl
        · exact hd02.1
        · exact hd02.2.1
        · exact hd20.2.1.symm
        · exact hd02.2.2
      have h_u1_u2 : u₁ ≠ u₂ := by
        rcases hu1mem with rfl | rfl <;> rcases hu2mem with rfl | rfl
        · exact hd12.1
        · exact hd12.2.1
        · exact hd21.2.1.symm
        · exact hd12.2.2
      have h_u0_x1 : u₀ ≠ x₁ := by
        rcases hu0mem with rfl | rfl <;> [exact (hx₁_out 0).1.symm; exact (hx₁_out 0).2.symm]
      have h_u0_x2 : u₀ ≠ x₂ := by
        rcases hu0mem with rfl | rfl <;> [exact (hx₂_out 0).1.symm; exact (hx₂_out 0).2.symm]
      have h_u1_x0 : u₁ ≠ x₀ := by
        rcases hu1mem with rfl | rfl <;> [exact (hx₀_out 1).1.symm; exact (hx₀_out 1).2.symm]
      have h_u1_x2 : u₁ ≠ x₂ := by
        rcases hu1mem with rfl | rfl <;> [exact (hx₂_out 1).1.symm; exact (hx₂_out 1).2.symm]
      have h_u2_x0 : u₂ ≠ x₀ := by
        rcases hu2mem with rfl | rfl <;> [exact (hx₀_out 2).1.symm; exact (hx₀_out 2).2.symm]
      have h_u2_x1 : u₂ ≠ x₁ := by
        rcases hu2mem with rfl | rfl <;> [exact (hx₁_out 2).1.symm; exact (hx₁_out 2).2.symm]
      exact build_from_fn u₀ x₀ u₁ x₁ u₂ x₂ i₀ i₁ i₂ hi01 hi02 hi12 hu0x0 hu1x1 hu2x2
        h_u0_u1 h_u0_x1 h_u1_x0.symm hx10.symm
        h_u0_u2 h_u0_x2 h_u2_x0.symm hx20.symm
        h_u1_u2 h_u1_x2 h_u2_x1.symm hx21.symm
        (fun j => by
          rcases fin3_exhaust 0 1 2 j (by decide) (by decide) (by decide) with rfl | rfl | rfl
          · exact ⟨u₀, by simp, hu0mem⟩
          · exact ⟨u₁, by simp, hu1mem⟩
          · exact ⟨u₂, by simp, hu2mem⟩)

private lemma lemmaC'_triple_target {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin 6 → SimpleGraph V)
    (hdisj : ∀ i l : Fin 6, i ≠ l → Disjoint (P i).edgeSet (P l).edgeSet)
    (hacyc : ∀ i : Fin 6, (P i).IsAcyclic)
    (hdeg : ∀ i : Fin 6, ∀ z, ((P i).neighborSet z).ncard ≤ 2)
    (he_src : ∀ i : Fin 3, 11 ≤ (P (i.castAdd 3)).edgeSet.ncard)
    (α β : Fin 6 → V)
    (hαβ : ∀ i : Fin 6, α i ≠ β i)
    (hend_disj : ∀ i l : Fin 6, i ≠ l → α i ≠ α l ∧ α i ≠ β l ∧ β i ≠ β l)
    (hend_deg1 : ∀ i : Fin 6,
      ((P i).neighborSet (α i)).ncard = 1 ∧ ((P i).neighborSet (β i)).ncard = 1)
    (hend_deg2 : ∀ i l : Fin 6, i ≠ l →
      ((P i).neighborSet (α l)).ncard = 2 ∧ ((P i).neighborSet (β l)).ncard = 2)
    (w : V) :
    ∃ u v : Fin 3 → V,
      (∀ i : Fin 3, ((P (i.castAdd 3)).deleteIncidenceSet w).Adj (u i) (v i)) ∧
      (∀ i l : Fin 3, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l) ∧
      ∀ j : Fin 3, (P (Fin.natAdd 3 j)).edgeSet.ncard - 13 ≤
        ([u 0, v 0, u 1, v 1, u 2, v 2].foldl SimpleGraph.deleteIncidenceSet
          ((P (Fin.natAdd 3 j)).deleteIncidenceSet w)).edgeSet.ncard := by
  by_cases h_int : ∀ j : Fin 3, 2 ≤ ((P (Fin.natAdd 3 j)).neighborSet w).ncard
  · obtain ⟨u, v, hadj, hdisj_uv, hhit⟩ :=
      lemmaC'_triple_target_aux P hdisj hacyc hdeg he_src α β hαβ hend_disj hend_deg1 hend_deg2 w h_int
    refine ⟨u, v, hadj, hdisj_uv, fun j => ?_⟩
    obtain ⟨i, hi⟩ := hhit j
    apply ncard_delete_six_hit_ge (P (Fin.natAdd 3 j)) (hdeg _) (α _) (β _) w
      (hend_deg1 _).1 (hend_deg1 _).2
    rcases fin3_exhaust 0 1 2 i (by decide) (by decide) (by decide) with rfl | rfl | rfl
    · rcases hi with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hi with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · rcases hi with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))
  · push Not at h_int
    obtain ⟨j₀, hj0_lt⟩ := h_int
    have h_other_j : ∃ j₁ j₂ : Fin 3, j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ := by
      fin_cases j₀
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨j₁, j₂, hj01, hj02, hj12⟩ := h_other_j
    have hj12' : Fin.natAdd 3 j₁ ≠ Fin.natAdd 3 j₂ := fun h =>
      hj12 (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
    have d12 := hend_disj _ _ hj12'
    have d21 := hend_disj _ _ hj12'.symm
    have h0_ne : ∀ j : Fin 3, (0 : Fin 6) ≠ Fin.natAdd 3 j := fun j h => by
      have := congrArg Fin.val h; simp at this
    have h1_ne : ∀ j : Fin 3, (1 : Fin 6) ≠ Fin.natAdd 3 j := fun j h => by
      have := congrArg Fin.val h; simp at this
    have h0e : 11 ≤ (P 0).edgeSet.ncard := he_src 0
    have h1e : 11 ≤ (P 1).edgeSet.ncard := he_src 1
    have h2e : 11 ≤ (P 2).edgeSet.ncard := he_src 2
    obtain ⟨u₀, v₀, u₁, v₁, ha0, ha1, d1, d2, d3, d4, hb1, hb2⟩ :=
      lemmaC_dual_target (P 0) (P 1) (P (Fin.natAdd 3 j₁)) (P (Fin.natAdd 3 j₂))
        (hdisj 0 1 (by decide)) (hdeg 0) (hdeg 1) (hdeg _) (hdeg _)
        (by omega) (by omega)
        (α _) (β _) (α _) (β _) w (hαβ _) (hαβ _)
        d12.1 d12.2.1 d21.2.1.symm d12.2.2
        (hend_deg1 _).1 (hend_deg1 _).2 (hend_deg1 _).1 (hend_deg1 _).2
        (hend_deg2 0 _ (h0_ne j₁)).1 (hend_deg2 0 _ (h0_ne j₁)).2
        (hend_deg2 0 _ (h0_ne j₂)).1 (hend_deg2 0 _ (h0_ne j₂)).2
        (hend_deg2 1 _ (h1_ne j₁)).1 (hend_deg2 1 _ (h1_ne j₁)).2
        (hend_deg2 1 _ (h1_ne j₂)).1 (hend_deg2 1 _ (h1_ne j₂)).2
    let F₂ := (P 2).deleteIncidenceSet w
    have hF2_le : F₂ ≤ P 2 := SimpleGraph.deleteIncidenceSet_le (P 2) w
    have hF2_deg : ∀ z, (F₂.neighborSet z).ncard ≤ 2 := fun z =>
      (ncard_neighborSet_le_of_le hF2_le z).trans (hdeg 2 z)
    have hF2_card : 9 ≤ F₂.edgeSet.ncard := by
      have := ncard_deleteIncidenceSet_ge (P 2) w; have := hdeg 2 w
      dsimp only [F₂]; omega
    have hF2_del : 1 ≤ ([u₀, v₀, u₁, v₁].foldl SimpleGraph.deleteIncidenceSet F₂).edgeSet.ncard := by
      have := foldl_deleteIncidenceSet_maxdeg_ge F₂ hF2_deg [u₀, v₀, u₁, v₁]
      simp only [List.length_cons, List.length_nil] at this
      omega
    obtain ⟨u₂, v₂, huv2⟩ := exists_adj_of_one_le_edgeSet_ncard _ hF2_del
    rw [foldl_deleteIncidenceSet_adj] at huv2
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huv2
    obtain ⟨⟨hu2_u0, hu2_v0, hu2_u1, hu2_v1⟩, ⟨hv2_u0, hv2_v0, hv2_u1, hv2_v1⟩⟩ := huv2.2
    let u : Fin 3 → V := ![u₀, u₁, u₂]
    let v : Fin 3 → V := ![v₀, v₁, v₂]
    refine ⟨u, v, fun i => ?_, fun i l hil => ?_, fun j => ?_⟩
    · rcases fin3_exhaust 0 1 2 i (by decide) (by decide) (by decide) with rfl | rfl | rfl
      · exact ha0
      · exact ha1
      · exact huv2.1
    · rcases fin3_exhaust 0 1 2 i (by decide) (by decide) (by decide) with rfl | rfl | rfl <;>
        rcases fin3_exhaust 0 1 2 l (by decide) (by decide) (by decide) with rfl | rfl | rfl
      · exact (hil rfl).elim
      · exact ⟨d1, d2, d4⟩
      · exact ⟨Ne.symm hu2_u0, Ne.symm hv2_u0, Ne.symm hv2_v0⟩
      · exact ⟨d1.symm, d3.symm, d4.symm⟩
      · exact (hil rfl).elim
      · exact ⟨Ne.symm hu2_u1, Ne.symm hv2_u1, Ne.symm hv2_v1⟩
      · exact ⟨hu2_u0, hu2_v0, hv2_v0⟩
      · exact ⟨hu2_u1, hu2_v1, hv2_v1⟩
      · exact (hil rfl).elim
    · have hF_le : (P (Fin.natAdd 3 j)).deleteIncidenceSet w ≤ P (Fin.natAdd 3 j) :=
        SimpleGraph.deleteIncidenceSet_le _ w
      have hF_deg : ∀ z, (((P (Fin.natAdd 3 j)).deleteIncidenceSet w).neighborSet z).ncard ≤ 2 :=
        fun z => (ncard_neighborSet_le_of_le hF_le z).trans (hdeg _ z)
      have hj_cases : j = j₀ ∨ j = j₁ ∨ j = j₂ :=
        fin3_exhaust j₀ j₁ j₂ j hj01 hj02 hj12
      rcases hj_cases with rfl | rfl | rfl
      · have h0c : (P (Fin.natAdd 3 j)).edgeSet.ncard - 1 ≤
            ((P (Fin.natAdd 3 j)).deleteIncidenceSet w).edgeSet.ncard := by
          have := ncard_deleteIncidenceSet_ge (P (Fin.natAdd 3 j)) w
          omega
        have hdel := foldl_deleteIncidenceSet_maxdeg_ge
          ((P (Fin.natAdd 3 j)).deleteIncidenceSet w) hF_deg [u 0, v 0, u 1, v 1, u 2, v 2]
        simp only [List.length_cons, List.length_nil] at hdel
        omega
      · have hdel := foldl_deleteIncidenceSet_maxdeg_ge
          ([u₀, v₀, u₁, v₁].foldl SimpleGraph.deleteIncidenceSet
            ((P (Fin.natAdd 3 j)).deleteIncidenceSet w))
          (fun z => (ncard_neighborSet_le_of_le (foldl_deleteIncidenceSet_le _ _) z).trans (hF_deg z))
          [u₂, v₂]
        simp only [List.length_cons, List.length_nil] at hdel
        have hfold : [u 0, v 0, u 1, v 1, u 2, v 2].foldl SimpleGraph.deleteIncidenceSet
              ((P (Fin.natAdd 3 j)).deleteIncidenceSet w) =
            [u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
              ([u₀, v₀, u₁, v₁].foldl SimpleGraph.deleteIncidenceSet
                ((P (Fin.natAdd 3 j)).deleteIncidenceSet w)) := rfl
        rw [hfold]
        omega
      · have hdel := foldl_deleteIncidenceSet_maxdeg_ge
          ([u₀, v₀, u₁, v₁].foldl SimpleGraph.deleteIncidenceSet
            ((P (Fin.natAdd 3 j)).deleteIncidenceSet w))
          (fun z => (ncard_neighborSet_le_of_le (foldl_deleteIncidenceSet_le _ _) z).trans (hF_deg z))
          [u₂, v₂]
        simp only [List.length_cons, List.length_nil] at hdel
        have hfold : [u 0, v 0, u 1, v 1, u 2, v 2].foldl SimpleGraph.deleteIncidenceSet
              ((P (Fin.natAdd 3 j)).deleteIncidenceSet w) =
            [u₂, v₂].foldl SimpleGraph.deleteIncidenceSet
              ([u₀, v₀, u₁, v₁].foldl SimpleGraph.deleteIncidenceSet
                ((P (Fin.natAdd 3 j)).deleteIncidenceSet w)) := rfl
        rw [hfold]
        omega

private lemma greedy_rainbow_matching {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (r : ℕ) (L₀ : List V) (F : Fin r → SimpleGraph V),
      (∀ i z, ((F i).neighborSet z).ncard ≤ 2) →
      (∀ i : Fin r, 2 * L₀.length + 4 * i.val + 1 ≤ (F i).edgeSet.ncard) →
      ∃ u v : Fin r → V,
        (∀ i, (F i).Adj (u i) (v i)) ∧
        (∀ i, u i ∉ L₀ ∧ v i ∉ L₀) ∧
        (∀ i l, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l) := by
  intro r
  induction r with
  | zero =>
    intro L₀ F _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    intro L₀ F hdeg hcard
    have hdel0 : 1 ≤ (L₀.foldl SimpleGraph.deleteIncidenceSet (F 0)).edgeSet.ncard := by
      have h1 := foldl_deleteIncidenceSet_maxdeg_ge (F 0) (hdeg 0) L₀
      have h2 := hcard 0
      simp only [Fin.val_zero, mul_zero, add_zero] at h2
      omega
    obtain ⟨u₀, v₀, huv0⟩ := exists_adj_of_one_le_edgeSet_ncard _ hdel0
    rw [foldl_deleteIncidenceSet_adj] at huv0
    have hL₁ : ∀ i : Fin r,
        2 * (u₀ :: v₀ :: L₀).length + 4 * i.val + 1 ≤ (F i.succ).edgeSet.ncard := by
      intro i
      have h2 := hcard i.succ
      simp only [List.length_cons, Fin.val_succ] at h2 ⊢
      omega
    obtain ⟨u', v', hadj', hnot', hdisj'⟩ := ih (u₀ :: v₀ :: L₀) (fun i => F i.succ)
      (fun i z => hdeg i.succ z) hL₁
    let u : Fin (r + 1) → V := Fin.cons u₀ u'
    let v : Fin (r + 1) → V := Fin.cons v₀ v'
    refine ⟨u, v, fun i => ?_, fun i => ?_, fun i l hil => ?_⟩
    · refine Fin.cases ?_ ?_ i
      · exact huv0.1
      · intro i'; exact hadj' i'
    · refine Fin.cases ?_ ?_ i
      · exact huv0.2
      · intro i'
        have hi' := hnot' i'
        simp only [List.mem_cons, not_or] at hi'
        exact ⟨hi'.1.2.2, hi'.2.2.2⟩
    · refine Fin.cases (motive := fun x => ∀ y, x ≠ y → u x ≠ u y ∧ u x ≠ v y ∧ v x ≠ v y)
        ?_ ?_ i l hil
      · intro l hl
        refine Fin.cases ?_ ?_ l hl
        · intro h; exact (h rfl).elim
        · intro l' _
          have hl' := hnot' l'
          simp only [List.mem_cons, not_or] at hl'
          exact ⟨Ne.symm hl'.1.1, Ne.symm hl'.2.1, Ne.symm hl'.2.2.1⟩
      · intro i' l hil
        refine Fin.cases ?_ ?_ l hil
        · intro _
          have hi' := hnot' i'
          simp only [List.mem_cons, not_or] at hi'
          exact ⟨hi'.1.1, hi'.1.2.1, hi'.2.2.1⟩
        · intro l' hil'
          exact hdisj' i' l' (fun h => hil' (congrArg Fin.succ h))

private lemma rainbow_matching_exists {m k : ℕ} (hk : 2 ≤ k)
    (hm : 2 * k + 2 ≤ m)
    (D' : Fin k → Fin m → ℕ)
    (hpos : ∀ i j, 0 < D' i j)
    (hsum : ∀ i, ∑ j, D' i j + 2 = 2 * m)
    (hleaf : ∀ (j : Fin m) (i l : Fin k), D' i j = 1 → D' l j = 1 → i = l)
    (hregime : k ≤ 5 ∨ 4 * k - 8 ≤ m ∨
      2 * k - 4 ≤ (Finset.univ.filter fun j : Fin m => ∀ i : Fin k, 2 ≤ D' i j).card)
    (hH2 : H2)
    (i₀ : Fin k) (w' : Fin m)
    (P : Fin k → SimpleGraph (Fin m))
    (hP_disj : ∀ i l : Fin k, i ≠ l → Disjoint (P i).edgeSet (P l).edgeSet)
    (hP_acyc : ∀ i, (P i).IsAcyclic)
    (hP_maxdeg : ∀ i z, ((P i).neighborSet z).ncard ≤ 2)
    (α β : Fin k → Fin m)
    (hαβ : ∀ i, α i ≠ β i)
    (hα_leaf : ∀ i, D' i (α i) = 1 ∧ D' i (β i) = 1)
    (hP_end_deg1 : ∀ i,
      ((P i).neighborSet (α i)).ncard = 1 ∧ ((P i).neighborSet (β i)).ncard = 1)
    (hP_end_deg2 : ∀ i z, 2 ≤ D' i z → ((P i).neighborSet z).ncard = 2)
    (hP_card : ∀ i,
      (P i).edgeSet.ncard = (Finset.univ.filter fun z => 2 ≤ D' i z).card + 1) :
    ∃ u v : Fin k → Fin m,
      (∀ l, l ≠ i₀ → ((P l).deleteIncidenceSet w').Adj (u l) (v l)) ∧
      (∀ l₁ l₂, l₁ ≠ i₀ → l₂ ≠ i₀ → l₁ ≠ l₂ →
        u l₁ ≠ u l₂ ∧ u l₁ ≠ v l₂ ∧ v l₁ ≠ v l₂) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c, hc_inj, hc_ne, hc_surj, hc_mono⟩ := sorted_colors_exists hk1 i₀
    (fun i => (Finset.univ.filter fun z : Fin m => 2 ≤ D' i z).card)
  have hend_disj : ∀ i l : Fin k, i ≠ l → α i ≠ α l ∧ α i ≠ β l ∧ β i ≠ β l := by
    intro i l hil
    have hi := hα_leaf i
    have hl := hα_leaf l
    exact ⟨fun h => hil (hleaf _ i l hi.1 (h ▸ hl.1)),
      fun h => hil (hleaf _ i l hi.1 (h ▸ hl.2)),
      fun h => hil (hleaf _ i l hi.2 (h ▸ hl.2))⟩
  have hend_deg2 : ∀ i l : Fin k, i ≠ l →
      ((P i).neighborSet (α l)).ncard = 2 ∧ ((P i).neighborSet (β l)).ncard = 2 := by
    intro i l hil
    have hl := hα_leaf l
    have hpa := hpos i (α l)
    have hpb := hpos i (β l)
    have hna : D' i (α l) ≠ 1 := fun h => hil (hleaf _ i l h hl.1)
    have hnb : D' i (β l) ≠ 1 := fun h => hil (hleaf _ i l h hl.2)
    exact ⟨hP_end_deg2 i (α l) (by omega), hP_end_deg2 i (β l) (by omega)⟩
  let F : Fin k → SimpleGraph (Fin m) := fun i => (P i).deleteIncidenceSet w'
  have hF_le : ∀ i, F i ≤ P i := fun i => SimpleGraph.deleteIncidenceSet_le (P i) w'
  have hF_acyc : ∀ i, (F i).IsAcyclic := fun i => (hP_acyc i).anti (hF_le i)
  have hF_maxdeg : ∀ i z, ((F i).neighborSet z).ncard ≤ 2 := fun i z =>
    (ncard_neighborSet_le_of_le (hF_le i) z).trans (hP_maxdeg i z)
  have hF_disj : ∀ i l : Fin k, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet := fun i l hil =>
    (hP_disj i l hil).mono (SimpleGraph.edgeSet_mono (hF_le i)) (SimpleGraph.edgeSet_mono (hF_le l))
  have hF_card : ∀ i, (P i).edgeSet.ncard - 2 ≤ (F i).edgeSet.ncard := fun i => by
    have := ncard_deleteIncidenceSet_ge (P i) w'
    have := hP_maxdeg i w'
    dsimp only [F]
    omega
  have lift_from_sorted : ∀ u_c v_c : Fin (k - 1) → Fin m,
      (∀ r, (F (c r)).Adj (u_c r) (v_c r)) →
      (∀ r₁ r₂, r₁ ≠ r₂ → u_c r₁ ≠ u_c r₂ ∧ u_c r₁ ≠ v_c r₂ ∧ v_c r₁ ≠ v_c r₂) →
      ∃ u v : Fin k → Fin m,
        (∀ l, l ≠ i₀ → ((P l).deleteIncidenceSet w').Adj (u l) (v l)) ∧
        (∀ l₁ l₂, l₁ ≠ i₀ → l₂ ≠ i₀ → l₁ ≠ l₂ →
          u l₁ ≠ u l₂ ∧ u l₁ ≠ v l₂ ∧ v l₁ ≠ v l₂) := by
    intro u_c v_c hadj_c hdisj_c
    let u : Fin k → Fin m := fun l => if h : l = i₀ then w' else u_c (Classical.choose (hc_surj l h))
    let v : Fin k → Fin m := fun l => if h : l = i₀ then w' else v_c (Classical.choose (hc_surj l h))
    refine ⟨u, v, fun l hl => ?_, fun l₁ l₂ hl₁ hl₂ hl12 => ?_⟩
    · dsimp only [u, v]
      rw [dif_neg hl, dif_neg hl]
      have hspec : c (Classical.choose (hc_surj l hl)) = l := Classical.choose_spec (hc_surj l hl)
      have h_adj := hadj_c (Classical.choose (hc_surj l hl))
      rwa [hspec] at h_adj
    · dsimp only [u, v]
      rw [dif_neg hl₁, dif_neg hl₂, dif_neg hl₁, dif_neg hl₂]
      have hs1 : c (Classical.choose (hc_surj l₁ hl₁)) = l₁ := Classical.choose_spec (hc_surj l₁ hl₁)
      have hs2 : c (Classical.choose (hc_surj l₂ hl₂)) = l₂ := Classical.choose_spec (hc_surj l₂ hl₂)
      have hr12 : Classical.choose (hc_surj l₁ hl₁) ≠ Classical.choose (hc_surj l₂ hl₂) :=
        fun h => hl12 (by rw [← hs1, ← hs2, h])
      exact hdisj_c _ _ hr12
  by_cases hnl : 2 * k - 4 ≤ (Finset.univ.filter fun j : Fin m => ∀ i : Fin k, 2 ≤ D' i j).card
  · have hF_nl : ∀ r : Fin (k - 1), 2 * ([] : List (Fin m)).length + 4 * r.val + 1 ≤
        (F (c r)).edgeSet.ncard := by
      intro r
      have hnb := never_leaf_backbone_ge D' hpos hsum hleaf (c r)
      have hpc := hP_card (c r)
      have hfc := hF_card (c r)
      simp only [List.length_nil, mul_zero, zero_add]
      omega
    obtain ⟨u_c, v_c, hadj_c, _, hdisj_c⟩ := greedy_rainbow_matching (k - 1) []
      (fun r => F (c r)) (fun r z => hF_maxdeg (c r) z) hF_nl
    exact lift_from_sorted u_c v_c hadj_c hdisj_c
  · have h_m_regime : k ≤ 5 ∨ 4 * k - 8 ≤ m := by
      rcases hregime with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hnl h).elim
    by_cases hk2 : k = 2
    · subst hk2
      have hb0 := lemma0_backbone_ge (by omega) D' hpos hsum hleaf (c 0)
      have hpc := hP_card (c 0)
      have hfc := hF_card (c 0)
      have h1 : 1 ≤ (F (c 0)).edgeSet.ncard := by omega
      obtain ⟨u₀, v₀, huv0⟩ := exists_adj_of_one_le_edgeSet_ncard _ h1
      refine lift_from_sorted (fun _ => u₀) (fun _ => v₀) (fun r => ?_) (fun r₁ r₂ hr => ?_)
      · have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
        subst hr0; exact huv0
      · exact (hr (Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega))).elim
    · by_cases hk3 : k = 3
      · subst hk3
        have h3 : ∀ r : Fin 2, 3 ≤ (F (c r)).edgeSet.ncard := fun r => by
          have hb := lemma0_backbone_ge (by omega) D' hpos hsum hleaf (c r)
          have hpc := hP_card (c r)
          have hfc := hF_card (c r)
          omega
        obtain ⟨u₀, v₀, u₁, v₁, h0, h1, d1, d2, d3, d4⟩ := lemmaA_acyclic_two (F (c 0)) (F (c 1))
          (hF_disj (c 0) (c 1) (fun h => by have := hc_inj h; simp at this))
          (hF_acyc _) (hF_acyc _) (hF_maxdeg _) (hF_maxdeg _)
          (by have := h3 0; omega) (by have := h3 1; omega)
          (by have := h3 0; have := h3 1; omega)
        let u_c : Fin 2 → Fin m := ![u₀, u₁]
        let v_c : Fin 2 → Fin m := ![v₀, v₁]
        refine lift_from_sorted u_c v_c (fun r => ?_) (fun r₁ r₂ hr => ?_)
        · fin_cases r
          · exact h0
          · exact h1
        · fin_cases r₁ <;> fin_cases r₂
          · exact (hr rfl).elim
          · exact ⟨d1, d2, d4⟩
          · exact ⟨d1.symm, d3.symm, d4.symm⟩
          · exact (hr rfl).elim
      · by_cases hk4 : k = 4
        · subst hk4
          have h5 : ∀ r : Fin 3, 5 ≤ (F (c r)).edgeSet.ncard := fun r => by
            have hb := lemma0_backbone_ge (by omega) D' hpos hsum hleaf (c r)
            have hpc := hP_card (c r)
            have hfc := hF_card (c r)
            omega
          obtain ⟨u_c, v_c, hadj_c, hdisj_c⟩ := hH2 m (fun r : Fin 3 => F (c r))
            (fun r₁ r₂ hr => hF_disj (c r₁) (c r₂) (fun h => hr (hc_inj h)))
            (fun r => hF_acyc (c r)) (fun r z => hF_maxdeg (c r) z) h5
          exact lift_from_sorted u_c v_c hadj_c hdisj_c
        · by_cases hk5 : k = 5
          · subst hk5
            have hP0 : 9 ≤ (P (c 0)).edgeSet.ncard := by
              have hb := lemma0_backbone_ge (by omega) D' hpos hsum hleaf (c 0)
              have hpc := hP_card (c 0); omega
            have hP1 : 10 ≤ (P (c 1)).edgeSet.ncard := by
              have hsb := sorted_backbone_bounds (by omega) D' hpos hsum hleaf hc_inj hc_mono 1
              have hpc := hP_card (c 1)
              simp only [Fin.val_one] at hsb
              omega
            have hP2 : 11 ≤ (P (c 2)).edgeSet.ncard := by
              have hsb := sorted_backbone_bounds (by omega) D' hpos hsum hleaf hc_inj hc_mono 2
              have hpc := hP_card (c 2)
              change 2 * m + 2 * (5 - 1 - 2) ≤ (2 + 1) * _ at hsb
              omega
            have hP3 : 11 ≤ (P (c 3)).edgeSet.ncard := by
              have hm23 := hc_mono (by decide : (2 : Fin 4) ≤ 3)
              dsimp only at hm23
              have hpc2 := hP_card (c 2)
              have hpc3 := hP_card (c 3)
              omega
            have hF0_card : 7 ≤ (F (c 0)).edgeSet.ncard := by
              have := hF_card (c 0); omega
            have hF2_card : 9 ≤ (F (c 2)).edgeSet.ncard := by
              have := hF_card (c 2); omega
            have hF3_card : 9 ≤ (F (c 3)).edgeSet.ncard := by
              have := hF_card (c 3); omega
            have hex0 : ∃ u₀ v₀ : Fin m, (F (c 0)).Adj u₀ v₀ ∧
                5 ≤ ([u₀, v₀].foldl SimpleGraph.deleteIncidenceSet (F (c 1))).edgeSet.ncard := by
              by_cases hw1 : ((P (c 1)).neighborSet w').ncard ≤ 1
              · obtain ⟨u₀, v₀, huv0⟩ := exists_adj_of_one_le_edgeSet_ncard _ (by omega : 1 ≤ (F (c 0)).edgeSet.ncard)
                have hF1_c : 9 ≤ (F (c 1)).edgeSet.ncard := by
                  have := ncard_deleteIncidenceSet_ge (P (c 1)) w'
                  dsimp only [F]; omega
                have hdel := foldl_deleteIncidenceSet_maxdeg_ge (F (c 1)) (hF_maxdeg _) [u₀, v₀]
                simp only [List.length_cons, List.length_nil] at hdel
                exact ⟨u₀, v₀, huv0, by omega⟩
              · have hc01 : c 0 ≠ c 1 := fun h => by have := hc_inj h; simp at this
                have ha_deg2 : ((P (c 0)).neighborSet (α (c 1))).ncard = 2 :=
                  (hend_deg2 (c 0) (c 1) hc01).1
                have ha_ne_w : α (c 1) ≠ w' := by
                  intro h; have := (hP_end_deg1 (c 1)).1; rw [h] at this; omega
                have hF0a : 1 ≤ ((F (c 0)).neighborSet (α (c 1))).ncard := by
                  have := ncard_neighborSet_deleteIncidenceSet_ge (P (c 0)) w' (α (c 1)) ha_ne_w
                  dsimp only [F]; omega
                obtain ⟨v₀, hv0⟩ := exists_adj_of_one_le_neighborSet_ncard _ _ hF0a
                have hF1_c : 8 ≤ (F (c 1)).edgeSet.ncard := by
                  have := hF_card (c 1); omega
                have hdel := foldl_deleteIncidenceSet_ncard_ge (F (c 1)) [α (c 1), v₀]
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hdel
                have ha1 : ((F (c 1)).neighborSet (α (c 1))).ncard ≤ 1 :=
                  (ncard_neighborSet_le_of_le (hF_le (c 1)) _).trans_eq (hP_end_deg1 (c 1)).1
                have hv1 := hF_maxdeg (c 1) v₀
                exact ⟨α (c 1), v₀, hv0, by omega⟩
            obtain ⟨u₀, v₀, huv0, hF1_rem⟩ := hex0
            let G : Fin 3 → SimpleGraph (Fin m) := fun s =>
              [u₀, v₀].foldl SimpleGraph.deleteIncidenceSet (F (c s.succ))
            have hG_le : ∀ s : Fin 3, G s ≤ F (c s.succ) := fun s =>
              foldl_deleteIncidenceSet_le _ _
            have hG_card : ∀ s : Fin 3, 5 ≤ (G s).edgeSet.ncard := fun s => by
              fin_cases s
              · exact hF1_rem
              · have := foldl_deleteIncidenceSet_maxdeg_ge (F (c 2)) (hF_maxdeg _) [u₀, v₀]
                simp only [List.length_cons, List.length_nil] at this
                dsimp only [G]; change 5 ≤ ([u₀, v₀].foldl _ (F (c 2))).edgeSet.ncard; omega
              · have := foldl_deleteIncidenceSet_maxdeg_ge (F (c 3)) (hF_maxdeg _) [u₀, v₀]
                simp only [List.length_cons, List.length_nil] at this
                dsimp only [G]; change 5 ≤ ([u₀, v₀].foldl _ (F (c 3))).edgeSet.ncard; omega
            obtain ⟨u', v', hadj', hdisj'⟩ := hH2 m G
              (fun s₁ s₂ hs => (hF_disj (c s₁.succ) (c s₂.succ)
                (fun h => hs (Fin.succ_inj.mp (hc_inj h)))).mono
                (SimpleGraph.edgeSet_mono (hG_le s₁)) (SimpleGraph.edgeSet_mono (hG_le s₂)))
              (fun s => (hF_acyc (c s.succ)).anti (hG_le s))
              (fun s z => (ncard_neighborSet_le_of_le (hG_le s) z).trans (hF_maxdeg (c s.succ) z))
              hG_card
            have hadj'_orig : ∀ s : Fin 3, (F (c s.succ)).Adj (u' s) (v' s) ∧
                u' s ≠ u₀ ∧ u' s ≠ v₀ ∧ v' s ≠ u₀ ∧ v' s ≠ v₀ := fun s => by
              have h := hadj' s
              dsimp only [G] at h
              rw [foldl_deleteIncidenceSet_adj] at h
              simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
              exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩
            refine lift_from_sorted (Fin.cons u₀ u') (Fin.cons v₀ v')
              (fun r => Fin.cases huv0 (fun s => (hadj'_orig s).1) r)
              (fun r₁ r₂ hr => ?_)
            rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨s₁, rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨s₂, rfl⟩
            · exact (hr rfl).elim
            · simp only [Fin.cons_zero, Fin.cons_succ]
              exact ⟨(hadj'_orig s₂).2.1.symm, (hadj'_orig s₂).2.2.2.1.symm, (hadj'_orig s₂).2.2.2.2.symm⟩
            · simp only [Fin.cons_zero, Fin.cons_succ]
              exact ⟨(hadj'_orig s₁).2.1, (hadj'_orig s₁).2.2.1, (hadj'_orig s₁).2.2.2.2⟩
            · simp only [Fin.cons_succ]
              exact hdisj' s₁ s₂ (fun h => hr (congrArg Fin.succ h))
          · have hm_ge : 4 * k - 8 ≤ m := by
              rcases h_m_regime with h | h
              · omega
              · exact h
            by_cases hk6 : k = 6
            · subst hk6
              have hP0 : 11 ≤ (P (c 0)).edgeSet.ncard := by
                have hb := lemma0_backbone_ge (by omega) D' hpos hsum hleaf (c 0)
                have hpc := hP_card (c 0); omega
              have hP1 : 13 ≤ (P (c 1)).edgeSet.ncard := by
                have hsb := sorted_backbone_bounds (by omega) D' hpos hsum hleaf hc_inj hc_mono 1
                have hpc := hP_card (c 1)
                simp only [Fin.val_one] at hsb; omega
              have hP2 : 14 ≤ (P (c 2)).edgeSet.ncard := by
                have hsb := sorted_backbone_bounds (by omega) D' hpos hsum hleaf hc_inj hc_mono 2
                have hpc := hP_card (c 2)
                change 2 * m + 2 * (6 - 1 - 2) ≤ (2 + 1) * _ at hsb; omega
              have hP3 : 14 ≤ (P (c 3)).edgeSet.ncard := by
                have hm23 := hc_mono (by decide : (2 : Fin 5) ≤ 3)
                dsimp only at hm23
                have hpc2 := hP_card (c 2); have hpc3 := hP_card (c 3); omega
              have hP4 : 15 ≤ (P (c 4)).edgeSet.ncard := by
                have hsb := sorted_backbone_bounds (by omega) D' hpos hsum hleaf hc_inj hc_mono 4
                have hpc := hP_card (c 4)
                change 4 * m + 2 * (6 - 1 - 4) ≤ (4 + 1) * _ at hsb; omega
              have hd23 := hend_disj (c 2) (c 3) (fun h => by have := hc_inj h; simp at this)
              have hd32 := hend_disj (c 3) (c 2) (fun h => by have := hc_inj h; simp at this)
              have hc02 : c 0 ≠ c 2 := fun h => by have := hc_inj h; simp at this
              have hc03 : c 0 ≠ c 3 := fun h => by have := hc_inj h; simp at this
              have hc12 : c 1 ≠ c 2 := fun h => by have := hc_inj h; simp at this
              have hc13 : c 1 ≠ c 3 := fun h => by have := hc_inj h; simp at this
              obtain ⟨u₀, v₀, u₁, v₁, ha0, ha1, d1, d2, d3, d4, hb2, hb3⟩ :=
                lemmaC_dual_target (P (c 0)) (P (c 1)) (P (c 2)) (P (c 3))
                  (hP_disj (c 0) (c 1) (fun h => by have := hc_inj h; simp at this))
                  (hP_maxdeg _) (hP_maxdeg _) (hP_maxdeg _) (hP_maxdeg _)
                  (by omega) (by omega)
                  (α (c 2)) (β (c 2)) (α (c 3)) (β (c 3)) w' (hαβ _) (hαβ _)
                  hd23.1 hd23.2.1 hd32.2.1.symm hd23.2.2
                  (hP_end_deg1 _).1 (hP_end_deg1 _).2 (hP_end_deg1 _).1 (hP_end_deg1 _).2
                  (hend_deg2 _ _ hc02).1 (hend_deg2 _ _ hc02).2
                  (hend_deg2 _ _ hc03).1 (hend_deg2 _ _ hc03).2
                  (hend_deg2 _ _ hc12).1 (hend_deg2 _ _ hc12).2
                  (hend_deg2 _ _ hc13).1 (hend_deg2 _ _ hc13).2
              let tailIdx : Fin 3 → Fin 5 := fun s => ⟨s.val + 2, by omega⟩
              let G : Fin 3 → SimpleGraph (Fin m) := fun s =>
                [u₀, v₀, u₁, v₁].foldl SimpleGraph.deleteIncidenceSet (F (c (tailIdx s)))
              have hG_le : ∀ s : Fin 3, G s ≤ F (c (tailIdx s)) := fun s =>
                foldl_deleteIncidenceSet_le _ _
              have hG_card : ∀ s : Fin 3, 5 ≤ (G s).edgeSet.ncard := fun s => by
                fin_cases s
                · dsimp only [G, F, tailIdx]; change 5 ≤ ([u₀, v₀, u₁, v₁].foldl _
                    ((P (c 2)).deleteIncidenceSet w')).edgeSet.ncard; omega
                · dsimp only [G, F, tailIdx]; change 5 ≤ ([u₀, v₀, u₁, v₁].foldl _
                    ((P (c 3)).deleteIncidenceSet w')).edgeSet.ncard; omega
                · have hdel := foldl_deleteIncidenceSet_maxdeg_ge (F (c 4)) (hF_maxdeg _) [u₀, v₀, u₁, v₁]
                  simp only [List.length_cons, List.length_nil] at hdel
                  have hfc := hF_card (c 4)
                  dsimp only [G, tailIdx]; change 5 ≤ ([u₀, v₀, u₁, v₁].foldl _ (F (c 4))).edgeSet.ncard
                  omega
              obtain ⟨u', v', hadj', hdisj'⟩ := hH2 m G
                (fun s₁ s₂ hs => (hF_disj (c (tailIdx s₁)) (c (tailIdx s₂))
                  (fun h => hs (Fin.ext (by have := congrArg Fin.val (hc_inj h); simp [tailIdx] at this; omega)))).mono
                  (SimpleGraph.edgeSet_mono (hG_le s₁)) (SimpleGraph.edgeSet_mono (hG_le s₂)))
                (fun s => (hF_acyc _).anti (hG_le s))
                (fun s z => (ncard_neighborSet_le_of_le (hG_le s) z).trans (hF_maxdeg _ z))
                hG_card
              have hadj'_orig : ∀ s : Fin 3, (F (c (tailIdx s))).Adj (u' s) (v' s) ∧
                  u' s ≠ u₀ ∧ u' s ≠ v₀ ∧ u' s ≠ u₁ ∧ u' s ≠ v₁ ∧
                  v' s ≠ u₀ ∧ v' s ≠ v₀ ∧ v' s ≠ u₁ ∧ v' s ≠ v₁ := fun s => by
                have h := hadj' s
                dsimp only [G] at h
                rw [foldl_deleteIncidenceSet_adj] at h
                simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
                exact ⟨h.1, h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2,
                  h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
              let u_c : Fin 5 → Fin m := ![u₀, u₁, u' 0, u' 1, u' 2]
              let v_c : Fin 5 → Fin m := ![v₀, v₁, v' 0, v' 1, v' 2]
              refine lift_from_sorted u_c v_c (fun r => ?_) (fun r₁ r₂ hr => ?_)
              · fin_cases r
                · exact ha0
                · exact ha1
                · exact (hadj'_orig 0).1
                · exact (hadj'_orig 1).1
                · exact (hadj'_orig 2).1
              · fin_cases r₁ <;> fin_cases r₂
                · exact (hr rfl).elim
                · exact ⟨d1, d2, d4⟩
                · exact ⟨(hadj'_orig 0).2.1.symm, (hadj'_orig 0).2.2.2.2.2.1.symm, (hadj'_orig 0).2.2.2.2.2.2.1.symm⟩
                · exact ⟨(hadj'_orig 1).2.1.symm, (hadj'_orig 1).2.2.2.2.2.1.symm, (hadj'_orig 1).2.2.2.2.2.2.1.symm⟩
                · exact ⟨(hadj'_orig 2).2.1.symm, (hadj'_orig 2).2.2.2.2.2.1.symm, (hadj'_orig 2).2.2.2.2.2.2.1.symm⟩
                · exact ⟨d1.symm, d3.symm, d4.symm⟩
                · exact (hr rfl).elim
                · exact ⟨(hadj'_orig 0).2.2.2.1.symm, (hadj'_orig 0).2.2.2.2.2.2.2.1.symm, (hadj'_orig 0).2.2.2.2.2.2.2.2.symm⟩
                · exact ⟨(hadj'_orig 1).2.2.2.1.symm, (hadj'_orig 1).2.2.2.2.2.2.2.1.symm, (hadj'_orig 1).2.2.2.2.2.2.2.2.symm⟩
                · exact ⟨(hadj'_orig 2).2.2.2.1.symm, (hadj'_orig 2).2.2.2.2.2.2.2.1.symm, (hadj'_orig 2).2.2.2.2.2.2.2.2.symm⟩
                · exact ⟨(hadj'_orig 0).2.1, (hadj'_orig 0).2.2.1, (hadj'_orig 0).2.2.2.2.2.2.1⟩
                · exact ⟨(hadj'_orig 0).2.2.2.1, (hadj'_orig 0).2.2.2.2.1, (hadj'_orig 0).2.2.2.2.2.2.2.2⟩
                · exact (hr rfl).elim
                · exact hdisj' 0 1 (by decide)
                · exact hdisj' 0 2 (by decide)
                · exact ⟨(hadj'_orig 1).2.1, (hadj'_orig 1).2.2.1, (hadj'_orig 1).2.2.2.2.2.2.1⟩
                · exact ⟨(hadj'_orig 1).2.2.2.1, (hadj'_orig 1).2.2.2.2.1, (hadj'_orig 1).2.2.2.2.2.2.2.2⟩
                · exact hdisj' 1 0 (by decide)
                · exact (hr rfl).elim
                · exact hdisj' 1 2 (by decide)
                · exact ⟨(hadj'_orig 2).2.1, (hadj'_orig 2).2.2.1, (hadj'_orig 2).2.2.2.2.2.2.1⟩
                · exact ⟨(hadj'_orig 2).2.2.2.1, (hadj'_orig 2).2.2.2.2.1, (hadj'_orig 2).2.2.2.2.2.2.2.2⟩
                · exact hdisj' 2 0 (by decide)
                · exact hdisj' 2 1 (by decide)
                · exact (hr rfl).elim
            · have hk7 : 7 ≤ k := by omega
              let idx6 : Fin 6 → Fin (k - 1) := fun t =>
                if h : t.val < 3 then ⟨t.val, by omega⟩ else ⟨(k - 4) + (t.val - 3), by omega⟩
              have hidx_inj : Function.Injective idx6 := by
                intro t₁ t₂ heq
                dsimp only [idx6] at heq
                by_cases h1 : t₁.val < 3 <;> by_cases h2 : t₂.val < 3
                · simp only [dif_pos h1, dif_pos h2] at heq
                  exact Fin.ext (by have h := congrArg Fin.val heq; simp at h; exact h)
                · simp only [dif_pos h1, dif_neg h2] at heq
                  have := congrArg Fin.val heq; simp at this; omega
                · simp only [dif_neg h1, dif_pos h2] at heq
                  have := congrArg Fin.val heq; simp at this; omega
                · simp only [dif_neg h1, dif_neg h2] at heq
                  have := congrArg Fin.val heq; simp at this; exact Fin.ext (by omega)
              have hidx_lo : ∀ i : Fin 3, idx6 (i.castAdd 3) = ⟨i.val, by omega⟩ := fun i => by
                dsimp only [idx6]
                have h : (i.castAdd 3).val < 3 := by simp
                rw [dif_pos h]; exact Fin.ext (by simp)
              have hidx_hi : ∀ j : Fin 3, idx6 (Fin.natAdd 3 j) = ⟨(k - 4) + j.val, by omega⟩ := fun j => by
                dsimp only [idx6]
                have h : ¬ (Fin.natAdd 3 j).val < 3 := by simp
                rw [dif_neg h]; exact Fin.ext (by simp)
              have he_src : ∀ i : Fin 3, 11 ≤ (P (c (idx6 (i.castAdd 3)))).edgeSet.ncard := fun i => by
                have hb := lemma0_backbone_ge hk D' hpos hsum hleaf (c (idx6 (i.castAdd 3)))
                have hpc := hP_card (c (idx6 (i.castAdd 3)))
                omega
              obtain ⟨u_c3, v_c3, hadj3, hdisj3, hrem3⟩ := lemmaC'_triple_target
                (fun t => P (c (idx6 t)))
                (fun t₁ t₂ ht => hP_disj _ _ (fun h => ht (hidx_inj (hc_inj h))))
                (fun t => hP_acyc _) (fun t z => hP_maxdeg _ z) he_src
                (fun t => α (c (idx6 t))) (fun t => β (c (idx6 t)))
                (fun t => hαβ _)
                (fun t₁ t₂ ht => hend_disj _ _ (fun h => ht (hidx_inj (hc_inj h))))
                (fun t => hP_end_deg1 _)
                (fun t₁ t₂ ht => hend_deg2 _ _ (fun h => ht (hidx_inj (hc_inj h)))) w'
              let L3 : List (Fin m) := [u_c3 0, v_c3 0, u_c3 1, v_c3 1, u_c3 2, v_c3 2]
              have hL3_len : L3.length = 6 := rfl
              let midIdx : Fin (k - 7) → Fin (k - 1) := fun t => ⟨t.val + 3, by omega⟩
              have hmid_card : ∀ t : Fin (k - 7),
                  2 * L3.length + 4 * t.val + 1 ≤ (F (c (midIdx t))).edgeSet.ncard := by
                intro t
                dsimp only [midIdx]
                have hsb := sorted_backbone_bounds hk D' hpos hsum hleaf hc_inj hc_mono ⟨t.val + 3, by omega⟩
                have hpc := hP_card (c ⟨t.val + 3, by omega⟩)
                have hfc := hF_card (c ⟨t.val + 3, by omega⟩)
                obtain ⟨b, hb⟩ : ∃ b, k = t.val + b + 8 := ⟨k - 8 - t.val, by have := t.isLt; omega⟩
                have hm_ab : 4 * t.val + 4 * b + 24 ≤ m := by omega
                have h_kr : k - 1 - (t.val + 3) = b + 4 := by omega
                have h_rval : (⟨t.val + 3, by omega⟩ : Fin (k - 1)).val = t.val + 3 := rfl
                rw [h_rval, h_kr] at hsb
                have h1 : (t.val + 3) * (4 * t.val + 4 * b + 24) ≤ (t.val + 3) * m :=
                  Nat.mul_le_mul_left _ hm_ab
                have h_ineq : (t.val + 3) * (4 * t.val + 4 * b + 24) + 2 * (b + 4) ≤
                    (t.val + 4) * (Finset.univ.filter fun z => 2 ≤ D' (c ⟨t.val + 3, by omega⟩) z).card := by
                  nlinarith
                have h_card_mid : 4 * t.val + 14 ≤
                    (Finset.univ.filter fun z => 2 ≤ D' (c ⟨t.val + 3, by omega⟩) z).card := by
                  by_contra hlt
                  have hmul : (t.val + 4) * (Finset.univ.filter fun z => 2 ≤ D' (c ⟨t.val + 3, by omega⟩) z).card ≤
                      (t.val + 4) * (4 * t.val + 13) := Nat.mul_le_mul_left _ (by omega)
                  nlinarith
                rw [hL3_len]
                omega
              obtain ⟨u_mid, v_mid, hadj_mid, hnot_mid, hdisj_mid⟩ :=
                greedy_rainbow_matching (k - 7) L3 (fun t => F (c (midIdx t)))
                  (fun t z => hF_maxdeg _ z) hmid_card
              let L_mid : List (Fin m) := (List.finRange (k - 7)).map u_mid ++
                (List.finRange (k - 7)).map v_mid
              have hL_mid_len : L_mid.length = 2 * (k - 7) := by
                simp only [L_mid, List.length_append, List.length_map, List.length_finRange]; omega
              have h_high_P : ∀ j : Fin 3,
                  4 * k - 10 ≤ (P (c (idx6 (Fin.natAdd 3 j)))).edgeSet.ncard := by
                intro j
                have hr_eq : idx6 (Fin.natAdd 3 j) = ⟨(k - 4) + j.val, by omega⟩ := hidx_hi j
                have hm3 : (⟨k - 4, by omega⟩ : Fin (k - 1)) ≤ idx6 (Fin.natAdd 3 j) := by
                  rw [hr_eq]; simp [Fin.le_def]
                have hmono := hc_mono hm3
                dsimp only at hmono
                have hsb := sorted_backbone_bounds hk D' hpos hsum hleaf hc_inj hc_mono ⟨k - 4, by omega⟩
                have hpc := hP_card (c (idx6 (Fin.natAdd 3 j)))
                obtain ⟨q, hq⟩ : ∃ q, k = q + 7 := ⟨k - 7, by omega⟩
                have h_r : (⟨k - 4, by omega⟩ : Fin (k - 1)).val = q + 3 := by simp; omega
                have h_kr : k - 1 - (q + 3) = 3 := by omega
                rw [h_r, h_kr] at hsb
                have hm_q : 4 * q + 20 ≤ m := by omega
                have h_ineq : (q + 3) * (4 * q + 20) + 6 ≤ (q + 4) *
                    (Finset.univ.filter fun z => 2 ≤ D' (c ⟨k - 4, by omega⟩) z).card := by
                  have hmul : (q + 3) * (4 * q + 20) ≤ (q + 3) * m := Nat.mul_le_mul_left _ hm_q
                  nlinarith
                have hI : 4 * q + 17 ≤ (Finset.univ.filter fun z => 2 ≤ D' (c ⟨k - 4, by omega⟩) z).card := by
                  by_contra hlt
                  have hmul : (q + 4) * (Finset.univ.filter fun z => 2 ≤ D' (c ⟨k - 4, by omega⟩) z).card ≤
                      (q + 4) * (4 * q + 16) := Nat.mul_le_mul_left _ (by omega)
                  nlinarith
                omega
              let G_end : Fin 3 → SimpleGraph (Fin m) := fun j =>
                L_mid.foldl SimpleGraph.deleteIncidenceSet
                  (L3.foldl SimpleGraph.deleteIncidenceSet (F (c (idx6 (Fin.natAdd 3 j)))))
              have hG_end_le : ∀ j : Fin 3, G_end j ≤ F (c (idx6 (Fin.natAdd 3 j))) := fun j =>
                (foldl_deleteIncidenceSet_le _ L_mid).trans (foldl_deleteIncidenceSet_le _ L3)
              have hG_end_card : ∀ j : Fin 3, 5 ≤ (G_end j).edgeSet.ncard := fun j => by
                have h1 := hrem3 j
                have h2 := h_high_P j
                let H0 := L3.foldl SimpleGraph.deleteIncidenceSet (F (c (idx6 (Fin.natAdd 3 j))))
                have hH0_deg : ∀ z, (H0.neighborSet z).ncard ≤ 2 := fun z =>
                  (ncard_neighborSet_le_of_le (foldl_deleteIncidenceSet_le _ L3) z).trans (hF_maxdeg _ z)
                have hdel := foldl_deleteIncidenceSet_maxdeg_ge H0 hH0_deg L_mid
                dsimp only [G_end, H0, F, L3] at hdel h1 ⊢
                omega
              obtain ⟨u_end, v_end, hadj_end, hdisj_end⟩ := hH2 m G_end
                (fun j₁ j₂ hj => (hF_disj _ _ (fun h => hj (by
                  have := hidx_inj (hc_inj h)
                  have := congrArg Fin.val this
                  simp at this
                  exact Fin.ext this))).mono
                  (SimpleGraph.edgeSet_mono (hG_end_le j₁)) (SimpleGraph.edgeSet_mono (hG_end_le j₂)))
                (fun j => (hF_acyc _).anti (hG_end_le j))
                (fun j z => (ncard_neighborSet_le_of_le (hG_end_le j) z).trans (hF_maxdeg _ z))
                hG_end_card
              have hadj_end_orig : ∀ j : Fin 3,
                  (F (c (idx6 (Fin.natAdd 3 j)))).Adj (u_end j) (v_end j) ∧
                  u_end j ∉ L3 ∧ v_end j ∉ L3 ∧ u_end j ∉ L_mid ∧ v_end j ∉ L_mid := fun j => by
                have h := hadj_end j
                dsimp only [G_end] at h
                rw [foldl_deleteIncidenceSet_adj, foldl_deleteIncidenceSet_adj] at h
                exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩
              let u_c : Fin (k - 1) → Fin m := fun r =>
                if h1 : r.val < 3 then u_c3 ⟨r.val, h1⟩
                else if h2 : r.val < k - 4 then u_mid ⟨r.val - 3, by omega⟩
                else u_end ⟨r.val - (k - 4), by have := r.isLt; omega⟩
              let v_c : Fin (k - 1) → Fin m := fun r =>
                if h1 : r.val < 3 then v_c3 ⟨r.val, h1⟩
                else if h2 : r.val < k - 4 then v_mid ⟨r.val - 3, by omega⟩
                else v_end ⟨r.val - (k - 4), by have := r.isLt; omega⟩
              refine lift_from_sorted u_c v_c (fun r => ?_) (fun r₁ r₂ hr => ?_)
              · dsimp only [u_c, v_c]
                have hr_lt := r.isLt
                by_cases h1 : r.val < 3
                · rw [dif_pos h1, dif_pos h1]
                  have h_eq : idx6 ((⟨r.val, h1⟩ : Fin 3).castAdd 3) = r := by rw [hidx_lo]
                  have hadj := hadj3 ⟨r.val, h1⟩
                  rwa [h_eq] at hadj
                · by_cases h2 : r.val < k - 4
                  · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
                    have h_eq : midIdx ⟨r.val - 3, by omega⟩ = r := Fin.ext (by simp [midIdx]; omega)
                    have hadj := hadj_mid ⟨r.val - 3, by omega⟩
                    rwa [h_eq] at hadj
                  · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
                    have h_eq : idx6 (Fin.natAdd 3 (⟨r.val - (k - 4), by omega⟩ : Fin 3)) = r := by
                      rw [hidx_hi]; exact Fin.ext (by simp; omega)
                    have hadj := (hadj_end_orig ⟨r.val - (k - 4), by omega⟩).1
                    rwa [h_eq] at hadj
              · have sym_pair : ∀ (x₁ y₁ x₂ y₂ : Fin m),
                    (x₂ ≠ x₁ ∧ x₂ ≠ y₁ ∧ y₂ ≠ x₁ ∧ y₂ ≠ y₁) →
                    (x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ y₂) := fun _ _ _ _ ⟨a, b, c, d⟩ =>
                  ⟨a.symm, c.symm, d.symm⟩
                have sym_pair_flip : ∀ (x₁ y₁ x₂ y₂ : Fin m),
                    (x₂ ≠ x₁ ∧ x₂ ≠ y₁ ∧ y₂ ≠ x₁ ∧ y₂ ≠ y₁) →
                    (x₂ ≠ x₁ ∧ x₂ ≠ y₁ ∧ y₂ ≠ y₁) := fun _ _ _ _ ⟨a, b, _, d⟩ =>
                  ⟨a, b, d⟩
                have pair_disj_L3 : ∀ (x y : Fin m), x ∉ L3 → y ∉ L3 → ∀ i : Fin 3,
                    x ≠ u_c3 i ∧ x ≠ v_c3 i ∧ y ≠ u_c3 i ∧ y ≠ v_c3 i := by
                  intro x y hx hy i
                  have hmem_u : u_c3 i ∈ L3 := by fin_cases i <;> simp [L3]
                  have hmem_v : v_c3 i ∈ L3 := by fin_cases i <;> simp [L3]
                  exact ⟨fun h => hx (h ▸ hmem_u), fun h => hx (h ▸ hmem_v),
                    fun h => hy (h ▸ hmem_u), fun h => hy (h ▸ hmem_v)⟩
                have pair_disj_Lmid : ∀ (x y : Fin m), x ∉ L_mid → y ∉ L_mid → ∀ t : Fin (k - 7),
                    x ≠ u_mid t ∧ x ≠ v_mid t ∧ y ≠ u_mid t ∧ y ≠ v_mid t := by
                  intro x y hx hy t
                  have hmem_u : u_mid t ∈ L_mid := List.mem_append.mpr
                    (Or.inl (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩))
                  have hmem_v : v_mid t ∈ L_mid := List.mem_append.mpr
                    (Or.inr (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩))
                  exact ⟨fun h => hx (h ▸ hmem_u), fun h => hx (h ▸ hmem_v),
                    fun h => hy (h ▸ hmem_u), fun h => hy (h ▸ hmem_v)⟩
                dsimp only [u_c, v_c]
                by_cases h1a : r₁.val < 3 <;> by_cases h1b : r₂.val < 3
                · rw [dif_pos h1a, dif_pos h1b, dif_pos h1a, dif_pos h1b]
                  exact hdisj3 _ _ (fun h => hr (Fin.ext (by have := congrArg Fin.val h; exact this)))
                · by_cases h2b : r₂.val < k - 4
                  · rw [dif_pos h1a, dif_neg h1b, dif_pos h2b, dif_pos h1a, dif_neg h1b, dif_pos h2b]
                    exact sym_pair _ _ _ _ (pair_disj_L3 _ _ (hnot_mid _).1 (hnot_mid _).2 _)
                  · rw [dif_pos h1a, dif_neg h1b, dif_neg h2b, dif_pos h1a, dif_neg h1b, dif_neg h2b]
                    exact sym_pair _ _ _ _ (pair_disj_L3 _ _
                      (hadj_end_orig _).2.1 (hadj_end_orig _).2.2.1 _)
                · by_cases h2a : r₁.val < k - 4
                  · rw [dif_neg h1a, dif_pos h2a, dif_pos h1b, dif_neg h1a, dif_pos h2a, dif_pos h1b]
                    exact sym_pair_flip _ _ _ _ (pair_disj_L3 _ _ (hnot_mid _).1 (hnot_mid _).2 _)
                  · rw [dif_neg h1a, dif_neg h2a, dif_pos h1b, dif_neg h1a, dif_neg h2a, dif_pos h1b]
                    exact sym_pair_flip _ _ _ _ (pair_disj_L3 _ _
                      (hadj_end_orig _).2.1 (hadj_end_orig _).2.2.1 _)
                · by_cases h2a : r₁.val < k - 4 <;> by_cases h2b : r₂.val < k - 4
                  · rw [dif_neg h1a, dif_pos h2a, dif_neg h1b, dif_pos h2b,
                      dif_neg h1a, dif_pos h2a, dif_neg h1b, dif_pos h2b]
                    exact hdisj_mid _ _ (fun h => hr (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))
                  · rw [dif_neg h1a, dif_pos h2a, dif_neg h1b, dif_neg h2b,
                      dif_neg h1a, dif_pos h2a, dif_neg h1b, dif_neg h2b]
                    exact sym_pair _ _ _ _ (pair_disj_Lmid _ _
                      (hadj_end_orig _).2.2.2.1 (hadj_end_orig _).2.2.2.2 _)
                  · rw [dif_neg h1a, dif_neg h2a, dif_neg h1b, dif_pos h2b,
                      dif_neg h1a, dif_neg h2a, dif_neg h1b, dif_pos h2b]
                    exact sym_pair_flip _ _ _ _ (pair_disj_Lmid _ _
                      (hadj_end_orig _).2.2.2.1 (hadj_end_orig _).2.2.2.2 _)
                  · rw [dif_neg h1a, dif_neg h2a, dif_neg h1b, dif_neg h2b,
                      dif_neg h1a, dif_neg h2a, dif_neg h1b, dif_neg h2b]
                    exact hdisj_end _ _ (fun h => hr (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))

private lemma caterpillar_lift_step {m k : ℕ} (hk : 2 ≤ k)
    (hm : 2 * k + 2 ≤ m)
    (D : Fin k → Fin (m + 1) → ℕ)
    (_hpos : ∀ i j, 0 < D i j)
    (_hsum : ∀ i, ∑ j, D i j + 2 = 2 * (m + 1))
    (_hleaf : ∀ (j : Fin (m + 1)) (i l : Fin k), D i j = 1 → D l j = 1 → i = l)
    (hregime : k ≤ 5 ∨ 4 * k - 8 ≤ m ∨
      2 * k - 4 ≤ (Finset.univ.filter fun j : Fin (m + 1) => ∀ i : Fin k, 2 ≤ D i j).card)
    (hH2 : H2)
    (v : Fin (m + 1)) (i₀ : Fin k) (w : Fin (m + 1))
    (hDv : D i₀ v = 1) (hDl : ∀ l, l ≠ i₀ → D l v = 2) (hDw : 3 ≤ D i₀ w)
    (w' : Fin m) (hw' : v.succAbove w' = w)
    (D' : Fin k → Fin m → ℕ)
    (hD'_eq : D' = fun i j => if i = i₀ ∧ j = w' then D i (v.succAbove j) - 1 else D i (v.succAbove j))
    (hpos' : ∀ i j, 0 < D' i j)
    (hsum' : ∀ i, ∑ j, D' i j + 2 = 2 * m)
    (hleaf' : ∀ (j : Fin m) (i l : Fin k), D' i j = 1 → D' l j = 1 → i = l)
    (hu'_eq : (Finset.univ.filter fun j : Fin m => ∀ i : Fin k, 2 ≤ D' i j).card =
      (Finset.univ.filter fun j : Fin (m + 1) => ∀ i : Fin k, 2 ≤ D i j).card)
    (T' : Fin k → SimpleGraph (Fin m))
    (hcat' : ∀ i, OMA.S_arxiv_1905_05986.IsCaterpillar (T' i))
    (hdeg' : ∀ i j, OMA.S_arxiv_1905_05986.deg (T' i) j = D' i j)
    (hdisj' : ∀ i l, i ≠ l → Disjoint (T' i).edgeSet (T' l).edgeSet) :
    ∃ T : Fin k → SimpleGraph (Fin (m + 1)),
      (∀ i, OMA.S_arxiv_1905_05986.IsCaterpillar (T i)) ∧
      (∀ i j, OMA.S_arxiv_1905_05986.deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet := by
  classical
  have hI_ge : ∀ i : Fin k, 2 ≤ (Finset.univ.filter fun z : Fin m =>
      2 ≤ OMA.S_arxiv_1905_05986.deg (T' i) z).card := by
    intro i
    have hf : (Finset.univ.filter fun z : Fin m => 2 ≤ OMA.S_arxiv_1905_05986.deg (T' i) z) =
        (Finset.univ.filter fun z : Fin m => 2 ≤ D' i z) :=
      Finset.filter_congr fun z _ => by rw [hdeg' i z]
    rw [hf]
    have hb := lemma0_backbone_ge hk D' hpos' hsum' hleaf' i
    omega
  choose α β p P hbb using fun i => caterpillar_extended_backbone (T' i) (hcat' i) (hI_ge i)
  have hP_disj : ∀ i l : Fin k, i ≠ l → Disjoint (P i).edgeSet (P l).edgeSet := fun i l hil =>
    (hdisj' i l hil).mono
      (SimpleGraph.edgeSet_mono (hbb i).2.2.2.2.1) (SimpleGraph.edgeSet_mono (hbb l).2.2.2.2.1)
  have hP_maxdeg : ∀ i z, ((P i).neighborSet z).ncard ≤ 2 := fun i z => by
    rw [ncard_neighborSet_eq_degree]
    exact (hbb i).2.2.2.2.2.2.2.2.2.2.1 z
  have hα_leaf : ∀ i, D' i (α i) = 1 ∧ D' i (β i) = 1 := fun i => by
    rw [← hdeg' i (α i), ← hdeg' i (β i)]
    exact ⟨(hbb i).2.2.2.2.2.2.2.1, (hbb i).2.2.2.2.2.2.2.2.1⟩
  have hP_end_deg1 : ∀ i,
      ((P i).neighborSet (α i)).ncard = 1 ∧ ((P i).neighborSet (β i)).ncard = 1 := fun i => by
    rw [ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree]
    exact (hbb i).2.2.2.2.2.2.2.2.2.1
  have hP_end_deg2 : ∀ i z, 2 ≤ D' i z → ((P i).neighborSet z).ncard = 2 := fun i z hz => by
    rw [ncard_neighborSet_eq_degree]
    exact (hbb i).2.2.2.2.2.2.2.2.2.2.2 z (by rw [hdeg' i z]; exact hz)
  have hP_card : ∀ i, (P i).edgeSet.ncard = (Finset.univ.filter fun z => 2 ≤ D' i z).card + 1 := by
    intro i
    rw [ncard_edgeSet_eq_card, (hbb i).2.2.2.2.2.2.1]
    have hf : (Finset.univ.filter fun v : Fin m => 2 ≤ OMA.S_arxiv_1905_05986.deg (T' i) v) =
        (Finset.univ.filter fun z : Fin m => 2 ≤ D' i z) :=
      Finset.filter_congr fun z _ => by rw [hdeg' i z]
    rw [hf]
  have hregime' : k ≤ 5 ∨ 4 * k - 8 ≤ m ∨
      2 * k - 4 ≤ (Finset.univ.filter fun j : Fin m => ∀ i : Fin k, 2 ≤ D' i j).card := by
    rw [hu'_eq]; exact hregime
  obtain ⟨u, v', hadj_uv, hdisj_uv⟩ := rainbow_matching_exists hk hm D' hpos' hsum' hleaf'
    hregime' hH2 i₀ w' P hP_disj (fun i => (hbb i).2.2.2.2.2.1) hP_maxdeg
    α β (fun i => (hbb i).1) hα_leaf hP_end_deg1 hP_end_deg2 hP_card
  have hw'_deg : 2 ≤ OMA.S_arxiv_1905_05986.deg (T' i₀) w' := by
    rw [hdeg' i₀ w', hD'_eq]; dsimp only; rw [if_pos ⟨rfl, rfl⟩, hw']; omega
  have h_att := caterpillar_attach_leaf (T' i₀) (hcat' i₀) w' hw'_deg v
  have h_sub : ∀ (l : Fin k) (hl : l ≠ i₀),
      ∃ T : SimpleGraph (Fin (m + 1)),
        OMA.S_arxiv_1905_05986.IsCaterpillar T ∧
        OMA.S_arxiv_1905_05986.deg T v = 2 ∧
        (∀ z : Fin m, OMA.S_arxiv_1905_05986.deg T (v.succAbove z) =
          OMA.S_arxiv_1905_05986.deg (T' l) z) ∧
        T.edgeSet ⊆ ((Fin.succAboveEmb v).sym2Map '' (T' l).edgeSet) ∪
          {s(v, v.succAbove (u l)), s(v, v.succAbove (v' l))} := fun l hl => by
    have hP_adj : (P l).Adj (u l) (v' l) := (SimpleGraph.deleteIncidenceSet_le (P l) w') (hadj_uv l hl)
    have hedge : s(u l, v' l) ∈ (p l).edges := ((hbb l).2.2.1 (u l) (v' l)).mp hP_adj
    exact caterpillar_subdivide_edge (T' l) (hcat' l) (p l) (hbb l).2.1 (hbb l).2.2.2.1 hedge v
  let T : Fin k → SimpleGraph (Fin (m + 1)) := fun l =>
    if h : l = i₀ then Classical.choose h_att else Classical.choose (h_sub l h)
  refine ⟨T, fun l => ?_, fun l j => ?_, fun l₁ l₂ hl12 => ?_⟩
  · dsimp only [T]
    by_cases h : l = i₀
    · rw [dif_pos h]; exact (Classical.choose_spec h_att).1
    · rw [dif_neg h]; exact (Classical.choose_spec (h_sub l h)).1
  · dsimp only [T]
    by_cases h : l = i₀
    · rw [dif_pos h]
      obtain ⟨_, hdv, hdw, hdz, _⟩ := Classical.choose_spec h_att
      by_cases hj : j = v
      · subst hj; rw [hdv, h]
        exact hDv.symm
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hj
        by_cases hzw : z = w'
        · rw [hzw, hdw, hdeg' i₀ w', hD'_eq]; dsimp only
          rw [if_pos ⟨rfl, rfl⟩, hw', h]; omega
        · rw [hdz z hzw, hdeg' i₀ z, hD'_eq]; dsimp only
          rw [if_neg (by tauto), h]
    · rw [dif_neg h]
      obtain ⟨_, hdv, hdz, _⟩ := Classical.choose_spec (h_sub l h)
      by_cases hj : j = v
      · subst hj; rw [hdv]; exact (hDl l h).symm
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hdz z, hdeg' l z, hD'_eq]; dsimp only
        rw [if_neg (by tauto)]
  · have h_edge_sub : ∀ l : Fin k, (T l).edgeSet ⊆
        ((Fin.succAboveEmb v).sym2Map '' (T' l).edgeSet) ∪
        (if h : l = i₀ then {s(v, v.succAbove w')}
          else {s(v, v.succAbove (u l)), s(v, v.succAbove (v' l))}) := fun l => by
      dsimp only [T]
      by_cases h : l = i₀
      · subst h; rw [dif_pos rfl, dif_pos rfl]; exact (Classical.choose_spec h_att).2.2.2.2
      · rw [dif_neg h, dif_neg h]; exact (Classical.choose_spec (h_sub l h)).2.2.2
    have h_star_disj_map : ∀ (x : Fin m) (S : Set (Sym2 (Fin m))),
        s(v, v.succAbove x) ∉ (Fin.succAboveEmb v).sym2Map '' S := by
      intro x S ⟨e, _, heq⟩
      have hvin : v ∈ s(v, v.succAbove x) := Sym2.mem_mk_left _ _
      rw [← heq] at hvin
      change v ∈ Sym2.map (Fin.succAboveEmb v) e at hvin
      rw [Sym2.mem_map] at hvin
      obtain ⟨z, _, hz⟩ := hvin
      exact Fin.succAbove_ne v z hz
    have h_pair_eq : ∀ a b : Fin m, s(v, v.succAbove a) = s(v, v.succAbove b) → a = b := by
      intro a b hab
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨_, h⟩ | ⟨h, _⟩
      · exact Fin.succAbove_right_injective h
      · exact (Fin.succAbove_ne v b h.symm).elim
    rw [Set.disjoint_left]
    intro e he1 he2
    have hm1 := h_edge_sub l₁ he1
    have hm2 := h_edge_sub l₂ he2
    rcases hm1 with ⟨e₁, he1', rfl⟩ | hs1 <;> rcases hm2 with ⟨e₂, he2', heq2⟩ | hs2
    · have hinj : e₂ = e₁ := (Fin.succAboveEmb v).sym2Map.injective heq2
      exact (Set.disjoint_left.mp (hdisj' l₁ l₂ hl12)) he1' (hinj ▸ he2')
    · by_cases h2 : l₂ = i₀
      · rw [dif_pos h2, Set.mem_singleton_iff] at hs2
        exact h_star_disj_map w' (T' l₁).edgeSet ⟨e₁, he1', hs2⟩
      · rw [dif_neg h2, Set.mem_insert_iff, Set.mem_singleton_iff] at hs2
        rcases hs2 with h | h
        · exact h_star_disj_map (u l₂) (T' l₁).edgeSet ⟨e₁, he1', h⟩
        · exact h_star_disj_map (v' l₂) (T' l₁).edgeSet ⟨e₁, he1', h⟩
    · by_cases h1 : l₁ = i₀
      · rw [dif_pos h1, Set.mem_singleton_iff] at hs1
        rw [hs1] at heq2
        exact h_star_disj_map w' (T' l₂).edgeSet ⟨e₂, he2', heq2⟩
      · rw [dif_neg h1, Set.mem_insert_iff, Set.mem_singleton_iff] at hs1
        rcases hs1 with h | h <;> rw [h] at heq2
        · exact h_star_disj_map (u l₁) (T' l₂).edgeSet ⟨e₂, he2', heq2⟩
        · exact h_star_disj_map (v' l₁) (T' l₂).edgeSet ⟨e₂, he2', heq2⟩
    · by_cases h1 : l₁ = i₀ <;> by_cases h2 : l₂ = i₀
      · exact hl12 (h1.trans h2.symm)
      · rw [dif_pos h1, Set.mem_singleton_iff] at hs1
        rw [dif_neg h2, Set.mem_insert_iff, Set.mem_singleton_iff] at hs2
        have huv := hadj_uv l₂ h2
        rw [SimpleGraph.deleteIncidenceSet_adj] at huv
        rcases hs2 with heq | heq <;> rw [hs1] at heq
        · exact huv.2.1 (h_pair_eq w' (u l₂) heq).symm
        · exact huv.2.2 (h_pair_eq w' (v' l₂) heq).symm
      · rw [dif_neg h1, Set.mem_insert_iff, Set.mem_singleton_iff] at hs1
        rw [dif_pos h2, Set.mem_singleton_iff] at hs2
        have huv := hadj_uv l₁ h1
        rw [SimpleGraph.deleteIncidenceSet_adj] at huv
        rcases hs1 with heq | heq <;> rw [hs2] at heq
        · exact huv.2.1 (h_pair_eq w' (u l₁) heq).symm
        · exact huv.2.2 (h_pair_eq w' (v' l₁) heq).symm
      · rw [dif_neg h1, Set.mem_insert_iff, Set.mem_singleton_iff] at hs1
        rw [dif_neg h2, Set.mem_insert_iff, Set.mem_singleton_iff] at hs2
        have hd := hdisj_uv l₁ l₂ h1 h2 hl12
        rcases hs1 with ha | ha <;> rcases hs2 with hb | hb <;> rw [ha] at hb
        · exact hd.1 (h_pair_eq _ _ hb)
        · exact hd.2.1 (h_pair_eq _ _ hb)
        · exact (hdisj_uv l₂ l₁ h2 h1 hl12.symm).2.1 (h_pair_eq _ _ hb).symm
        · exact hd.2.2 (h_pair_eq _ _ hb)

end Lifting

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1905_05986.main := by
  intro hH1 hH2 hH3 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k D hpos hsum hleaf
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · by_cases hk1 : k = 1
      · subst hk1
        by_cases hbase : (∀ i j, D i j ≤ 2) ∨ n ≤ 2 * 1 + 2
        · exact hH1 n 1 D hpos hsum hleaf hbase
        · push Not at hbase
          obtain ⟨⟨i_ex, j_ex, h_ex⟩, hn_gt⟩ := hbase
          have hex : ∃ i j, 3 ≤ D i j := ⟨i_ex, j_ex, h_ex⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          obtain ⟨v, i₀, w, hDv, hDl, hDw⟩ :=
            lemma3_clean_leaf (by omega) D hpos hsum hleaf hex
          obtain ⟨w', hw', hpos', hsum', hleaf', _⟩ :=
            peeled_matrix_valid D hpos hsum hleaf v i₀ w hDv hDl hDw
          let D' : Fin 1 → Fin m → ℕ :=
            fun i j => if i = i₀ ∧ j = w' then D i (v.succAbove j) - 1 else D i (v.succAbove j)
          obtain ⟨T', hcat', hdeg', _⟩ := ih m (Nat.lt_succ_self m) 1 D' hpos' hsum' hleaf'
          have hw'_deg : 2 ≤ OMA.S_arxiv_1905_05986.deg (T' i₀) w' := by
            rw [hdeg' i₀ w']; dsimp only [D']; rw [if_pos ⟨rfl, rfl⟩, hw']; omega
          obtain ⟨T0, hT0_cat, hT0_v, hT0_w, hT0_rest, _⟩ :=
            caterpillar_attach_leaf (T' i₀) (hcat' i₀) w' hw'_deg v
          refine ⟨fun _ => T0, fun _ => hT0_cat, fun i j => ?_, fun i l hil => ?_⟩
          · have hi : i = i₀ := Subsingleton.elim i i₀
            rw [hi]
            by_cases hj : j = v
            · subst hj; rw [hT0_v, hDv]
            · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hj
              by_cases hzw : z = w'
              · rw [hzw, hT0_w, hdeg' i₀ w']; dsimp only [D']
                rw [if_pos ⟨rfl, rfl⟩, hw']; omega
              · rw [hT0_rest z hzw, hdeg' i₀ z]; dsimp only [D']
                rw [if_neg (by tauto)]
          · exact (hil (Subsingleton.elim i l)).elim
      · have hk2 : 2 ≤ k := by omega
        by_cases hbase : (∀ i j, D i j ≤ 2) ∨ n ≤ 2 * k + 2
        · exact hH1 n k D hpos hsum hleaf hbase
        · push Not at hbase
          obtain ⟨⟨i_ex, j_ex, h_ex⟩, hn_gt⟩ := hbase
          have hex : ∃ i j, 3 ≤ D i j := ⟨i_ex, j_ex, h_ex⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hm : 2 * k + 2 ≤ m := by omega
          by_cases hcore : 6 ≤ k ∧ m + 1 ≤ 4 * k - 8 ∧
              (Finset.univ.filter fun j : Fin (m + 1) => ∀ i : Fin k, 2 ≤ D i j).card ≤ 2 * k - 5
          · exact hH3 (m + 1) k D hpos hsum hleaf hcore.1 (by omega) hcore.2.1 hcore.2.2 hex
          · have hregime : k ≤ 5 ∨ 4 * k - 8 ≤ m ∨
                2 * k - 4 ≤ (Finset.univ.filter fun j : Fin (m + 1) => ∀ i : Fin k, 2 ≤ D i j).card := by
              omega
            obtain ⟨v, i₀, w, hDv, hDl, hDw⟩ :=
              lemma3_clean_leaf (by omega) D hpos hsum hleaf hex
            obtain ⟨w', hw', hpos', hsum', hleaf', hu'_eq⟩ :=
              peeled_matrix_valid D hpos hsum hleaf v i₀ w hDv hDl hDw
            let D' : Fin k → Fin m → ℕ :=
              fun i j => if i = i₀ ∧ j = w' then D i (v.succAbove j) - 1 else D i (v.succAbove j)
            obtain ⟨T', hcat', hdeg', hdisj'⟩ :=
              ih m (Nat.lt_succ_self m) k D' hpos' hsum' hleaf'
            exact caterpillar_lift_step hk2 hm D hpos hsum hleaf hregime hH2 v i₀ w
              hDv hDl hDw w' hw' D' rfl hpos' hsum' hleaf' hu'_eq T' hcat' hdeg' hdisj'

end OMA.R_arxiv_1905_05986_R2
