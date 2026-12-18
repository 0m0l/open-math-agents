import OMAReductions.R_arxiv_2406_16647_R1

/-!
# Proof of `H1` for `arxiv-2406.16647` (The 1965 Erdős–Pósa Theorem for `K_3`-Minors)

-- Credit: @dynamicwebpaige

Proves `OMA.R_arxiv_2406_16647_R1.H1`, i.e., `HasErdosPosaProperty ⟨3, ⊤⟩ Set.univ`:
every finite graph `G` either packs `k` vertex-disjoint `K_3`-minor models or admits a
transversal `S` of size `S.card ≤ 32 * k * (Nat.log 2 (k + 1) + 1) + 2 * k` hitting every
`K_3`-minor model.

Structure of the proof:
1. Canonical graph degree/edge finsets and walk helpers.
2. Equivalence between `K_3`-minor models and cycles:
   - Every cycle yields a `K_3`-minor model inside its vertex support, so `k` pairwise
     vertex-disjoint cycles yield `Packs ⟨3, ⊤⟩ G k`.
   - Every `K_3`-minor model contains a cycle inside `B 0 ∪ B 1 ∪ B 2`, so any feedback
     vertex set `S` satisfies `Covers ⟨3, ⊤⟩ G S`.
3. Arithmetic recurrence for `epBound k = 32 * k * (Nat.log 2 (k + 1) + 1)`.
4. Minimum-degree ≥ 2 cycle existence and Moore girth bound (`g ≤ 2 * Nat.log 2 n + 2`) for
   finite simple graphs of minimum degree ≥ 3.
5. `{0, 2, 3}`-degree subgraphs, `U`-threads, and the short-`U`-cycle lemma: every
   `{0, 2, 3}`-graph with nonempty degree-3 set `U` has a cycle meeting `U` in at most
   `2 * Nat.log 2 |U| + 2` vertices.
6. 2-core integer potential (`∑_{deg ≠ 0} (deg - 2)`): deleting a cycle `C` and iteratively
   pruning degree-1 vertices loses at most `2 * |V(C) ∩ U|` degree-3 vertices, yielding `k`
   pairwise vertex-disjoint cycles whenever `|U| ≥ epBound k`.
7. Maximal `{0, 2, 3}`-subgraph decomposition: taking `H ≤ G` of maximum edge count with all
   degrees in `{0, 2, 3}` yields a feedback vertex set `S = U ∪ Z ∪ I` of size
   `≤ epBound k + 2 * k`.
-/

namespace OMA.H1_arxiv_2406_16647_Aux

open Classical
open OMA.S_arxiv_2406_16647
open OMA.R_arxiv_2406_16647_R1

noncomputable section

/-! ### Section 0: Canonical Graph Degree / Edge Finsets and Walk Helpers -/

/-- Canonical neighbor finset using `Classical.propDecidable`. -/
def nbrs {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  @Finset.filter V (fun w => G.Adj v w) (fun _ => Classical.propDecidable _) Finset.univ

/-- Canonical vertex degree using `nbrs`. -/
def deg {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := (nbrs G v).card

/-- Canonical edge finset using `Classical.propDecidable`. -/
def edgesFin {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (fun e => e ∈ G.edgeSet) (fun _ => Classical.propDecidable _) Finset.univ

/-- Canonical edge count using `edgesFin`. -/
def cardEdges {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := (edgesFin G).card

lemma mem_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ nbrs G v ↔ G.Adj v w := by
  simp [nbrs]

lemma mem_edgesFin {V : Type} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgesFin G ↔ e ∈ G.edgeSet := by
  simp [edgesFin]

lemma deg_mono {V : Type} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) (v : V) :
    deg G v ≤ deg H v :=
  Finset.card_le_card (fun _ hw => mem_nbrs.mpr (h (mem_nbrs.mp hw)))

lemma cardEdges_mono {V : Type} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    cardEdges G ≤ cardEdges H :=
  Finset.card_le_card (fun _ he => mem_edgesFin.mpr (SimpleGraph.edgeSet_mono h (mem_edgesFin.mp he)))

lemma deg_bot {V : Type} [Fintype V] (v : V) : deg (⊥ : SimpleGraph V) v = 0 := by
  unfold deg nbrs
  simp

lemma cardEdges_bot {V : Type} [Fintype V] : cardEdges (⊥ : SimpleGraph V) = 0 := by
  unfold cardEdges edgesFin
  simp

lemma walk_snd_mem_support {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.snd ∈ p.support := by
  cases p with
  | nil => simp
  | cons _ _ => simp

lemma walk_snd_mem_tail {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (h : ¬ p.Nil) :
    p.snd ∈ p.support.tail := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil h
  | cons _ _ => simp

lemma walk_end_mem_tail {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (h : ¬ p.Nil) :
    v ∈ p.support.tail := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil h
  | cons _ _ => simp

lemma walk_reverse_snd_mem_support {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.reverse.snd ∈ p.support := by
  have h := walk_snd_mem_support p.reverse
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
  exact h

lemma walk_not_nil_of_one_le_length {V : Type} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : 1 ≤ p.length) : ¬ p.Nil := fun hn => by
  have h0 := hn.length_eq_zero
  omega

lemma walk_snd_copy {V : Type} {G : SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).snd = p.snd := by
  subst hu
  subst hv
  rfl

lemma ne_of_isPath_length_pos {V : Type} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hl : 1 ≤ p.length) : u ≠ v := by
  rintro rfl
  cases p with
  | nil => simp at hl
  | cons _ q =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 q.end_mem_support

lemma snd_eq_end_of_length_one {V : Type} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hl : p.length = 1) : p.snd = v := by
  cases p with
  | nil => simp at hl
  | cons _ q =>
    cases q with
    | nil => simp
    | cons _ _ => simp at hl

lemma support_mapLe_eq {V : Type} {G H : SimpleGraph V} (h : G ≤ H) {u v : V}
    (p : G.Walk u v) : (p.mapLe h).support = p.support := by
  simp [SimpleGraph.Walk.mapLe]

lemma walk_snd_append_of_not_nil {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (hp : ¬ p.Nil) : (p.append q).snd = p.snd := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | cons _ _ => simp

lemma walk_snd_eq_getD {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : ¬ p.Nil) :
    p.snd = p.support.getD 1 u := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | cons _ _ => simp

/-! ### Section 1: Equivalence between `K_3`-minor models and cycles -/

/-- Every `K_3`-minor model `B` contains a cycle inside `B 0 ∪ B 1 ∪ B 2`. -/
lemma exists_cycle_of_isMinorModel_K3 (G : FiniteGraph) {B : Fin 3 → Set (Fin G.1)}
    (hB : IsMinorModel ⟨3, ⊤⟩ G B) :
    ∃ (v : Fin G.1) (c : G.2.Walk v v),
      c.IsCycle ∧ ∀ x ∈ c.support, x ∈ B 0 ∪ B 1 ∪ B 2 := by
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := hB.2.2 0 1 h01
  obtain ⟨b₂, hb₂, c₁, hc₁, hbc⟩ := hB.2.2 1 2 h12
  obtain ⟨c₂, hc₂, a₂, ha₂, hca⟩ := hB.2.2 2 0 h20
  obtain ⟨pA, hpA⟩ := (hB.1 0 ⟨a₂, ha₂⟩ ⟨a₁, ha₁⟩).exists_isPath
  obtain ⟨pB, hpB⟩ := (hB.1 1 ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩).exists_isPath
  obtain ⟨pC, hpC⟩ := (hB.1 2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩).exists_isPath
  let qA : G.2.Walk a₂ a₁ := pA.map (SimpleGraph.Embedding.induce (B 0)).toHom
  let qB : G.2.Walk b₁ b₂ := pB.map (SimpleGraph.Embedding.induce (B 1)).toHom
  let qC : G.2.Walk c₁ c₂ := pC.map (SimpleGraph.Embedding.induce (B 2)).toHom
  have hqA_path : qA.IsPath := hpA.map Subtype.val_injective
  have hqB_path : qB.IsPath := hpB.map Subtype.val_injective
  have hqC_path : qC.IsPath := hpC.map Subtype.val_injective
  have hqA_supp : qA.support = pA.support.map Subtype.val :=
    SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (B 0)).toHom pA
  have hqB_supp : qB.support = pB.support.map Subtype.val :=
    SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (B 1)).toHom pB
  have hqC_supp : qC.support = pC.support.map Subtype.val :=
    SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (B 2)).toHom pC
  have hqA_sub : ∀ x ∈ qA.support, x ∈ B 0 := by
    intro x hx
    rw [hqA_supp, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hqB_sub : ∀ x ∈ qB.support, x ∈ B 1 := by
    intro x hx
    rw [hqB_supp, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hqC_sub : ∀ x ∈ qC.support, x ∈ B 2 := by
    intro x hx
    rw [hqC_supp, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hd01 : Disjoint (B 0) (B 1) := hB.2.1 0 1 (by decide)
  have hd12 : Disjoint (B 1) (B 2) := hB.2.1 1 2 (by decide)
  have hd20 : Disjoint (B 2) (B 0) := hB.2.1 2 0 (by decide)
  let leg1 : G.2.Walk a₂ c₁ :=
    qA.append (SimpleGraph.Walk.cons hab (qB.append (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil)))
  let leg2 : G.2.Walk c₁ a₂ :=
    qC.append (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil)
  have hleg1_path : leg1.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hsupp : leg1.support = qA.support ++ qB.support ++ [c₁] := by
      simp [leg1, SimpleGraph.Walk.support_append, List.append_assoc]
    rw [hsupp, List.nodup_append, List.nodup_append]
    refine ⟨⟨hqA_path.support_nodup, hqB_path.support_nodup, fun x hx y hy hxy => ?_⟩,
      List.nodup_singleton c₁, fun x hx y hy hxy => ?_⟩
    · rw [hxy] at hx
      exact Set.disjoint_left.mp hd01 (hqA_sub y hx) (hqB_sub y hy)
    · rw [List.mem_singleton] at hy
      rw [hxy, hy] at hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact Set.disjoint_left.mp hd20 hc₁ (hqA_sub c₁ hx)
      · exact Set.disjoint_left.mp hd12 (hqB_sub c₁ hx) hc₁
  have hleg2_path : leg2.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hsupp : leg2.support = qC.support ++ [a₂] := by
      simp [leg2, SimpleGraph.Walk.support_append]
    rw [hsupp, List.nodup_append]
    refine ⟨hqC_path.support_nodup, List.nodup_singleton a₂, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton] at hy
    rw [hxy, hy] at hx
    exact Set.disjoint_left.mp hd20 (hqC_sub a₂ hx) ha₂
  have hdisj_tail : leg1.support.tail.Disjoint leg2.support.tail := by
    intro x hx1 hx2
    have h1 : x ∈ qA.support.tail ++ qB.support ++ [c₁] := by
      have hsupp : leg1.support = qA.support ++ qB.support ++ [c₁] := by
        simp [leg1, SimpleGraph.Walk.support_append, List.append_assoc]
      have hneA : qA.support ≠ [] := SimpleGraph.Walk.support_ne_nil qA
      rw [hsupp, List.append_assoc, List.tail_append_of_ne_nil hneA, ← List.append_assoc] at hx1
      exact hx1
    have h2 : x ∈ qC.support.tail ++ [a₂] := by
      have hsupp : leg2.support = qC.support ++ [a₂] := by
        simp [leg2, SimpleGraph.Walk.support_append]
      have hneC : qC.support ≠ [] := SimpleGraph.Walk.support_ne_nil qC
      rw [hsupp, List.tail_append_of_ne_nil hneC] at hx2
      exact hx2
    rw [List.mem_append, List.mem_singleton] at h2
    rw [List.mem_append, List.mem_append, List.mem_singleton] at h1
    rcases h2 with h2C | hxa₂
    · have hxC : x ∈ B 2 := hqC_sub x (List.mem_of_mem_tail h2C)
      rcases h1 with (h1A | h1B) | hxc₁
      · exact Set.disjoint_left.mp hd20 hxC (hqA_sub x (List.mem_of_mem_tail h1A))
      · exact Set.disjoint_left.mp hd12 (hqB_sub x h1B) hxC
      · have hnd := hqC_path.support_nodup
        rw [← SimpleGraph.Walk.cons_tail_support qC, List.nodup_cons] at hnd
        rw [hxc₁] at h2C
        exact hnd.1 h2C
    · rcases h1 with (h1A | h1B) | hxc₁
      · have hnd := hqA_path.support_nodup
        rw [← SimpleGraph.Walk.cons_tail_support qA, List.nodup_cons] at hnd
        rw [hxa₂] at h1A
        exact hnd.1 h1A
      · rw [hxa₂] at h1B
        exact Set.disjoint_left.mp hd01 ha₂ (hqB_sub a₂ h1B)
      · exact Set.disjoint_left.mp hd20 (hxc₁ ▸ hc₁) (hxa₂ ▸ ha₂)
  have hlen1 : 1 < leg1.length := by
    simp [leg1, SimpleGraph.Walk.length_append]
    omega
  let cyc : G.2.Walk a₂ a₂ := leg1.append leg2
  have hcyc : cyc.IsCycle := hleg1_path.isCycle_append hleg2_path hdisj_tail (Or.inl hlen1)
  refine ⟨a₂, cyc, hcyc, fun x hx => ?_⟩
  simp only [cyc, leg1, leg2, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (hxA | (rfl | hxB | (rfl | rfl))) | (hxC | rfl | rfl)
  · exact Or.inl (Or.inl (hqA_sub x hxA))
  · exact Or.inl (Or.inl ha₁)
  · exact Or.inl (Or.inr (hqB_sub x hxB))
  · exact Or.inl (Or.inr hb₂)
  · exact Or.inr hc₁
  · exact Or.inr (hqC_sub x hxC)
  · exact Or.inr hc₂
  · exact Or.inl (Or.inl ha₂)

/-- Every feedback vertex set `S` covers all `K_3`-minor models of `G`. -/
lemma covers_K3_of_fvs (G : FiniteGraph) (S : Finset (Fin G.1))
    (hS : (G.2.induce ((S : Set (Fin G.1))ᶜ)).IsAcyclic) :
    Covers ⟨3, ⊤⟩ G S := by
  intro B hB
  obtain ⟨v, c, hc, hsub⟩ := exists_cycle_of_isMinorModel_K3 G hB
  by_contra hno
  push Not at hno
  have hc_compl : ∀ x ∈ c.support, x ∈ (S : Set (Fin G.1))ᶜ := by
    intro x hx hxS
    rcases hsub x hx with (h0 | h1) | h2
    · exact hno 0 x hxS h0
    · exact hno 1 x hxS h1
    · exact hno 2 x hxS h2
  let c_ind : (G.2.induce ((S : Set (Fin G.1))ᶜ)).Walk
      ⟨v, hc_compl v c.start_mem_support⟩ ⟨v, hc_compl v c.start_mem_support⟩ :=
    c.induce ((S : Set (Fin G.1))ᶜ) hc_compl
  have hmap : c_ind.map (SimpleGraph.Embedding.induce ((S : Set (Fin G.1))ᶜ)).toHom = c :=
    SimpleGraph.Walk.map_induce c hc_compl
  have hcyc_ind : c_ind.IsCycle := (hmap ▸ hc).of_map
  exact hS c_ind hcyc_ind

/-- Every cycle in `G` yields a `K_3`-minor model contained in its vertex support. -/
lemma exists_isMinorModel_K3_of_cycle (G : FiniteGraph) {v : Fin G.1} (c : G.2.Walk v v)
    (hc : c.IsCycle) :
    ∃ B : Fin 3 → Set (Fin G.1),
      IsMinorModel ⟨3, ⊤⟩ G B ∧ ∀ u : Fin 3, B u ⊆ {x | x ∈ c.support} := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  cases hc_eq : c with
  | nil =>
    rw [hc_eq] at hlen3
    simp at hlen3
  | @cons _ u₁ _ h₁ w₁ =>
    cases hw₁_eq : w₁ with
    | nil =>
      rw [hc_eq, hw₁_eq] at hlen3
      simp at hlen3
    | @cons _ u₂ _ h₂ w₂ =>
      cases hw₂_eq : w₂.reverse with
      | nil =>
        have hlenw₂ : w₂.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hw₂_eq
          simpa using this
        rw [hc_eq, hw₁_eq] at hlen3
        simp [hlenw₂] at hlen3
      | @cons _ u₃ _ h₃ w₃ =>
        have hrev_eq : w₂ = w₃.reverse.append (SimpleGraph.Walk.cons h₃.symm SimpleGraph.Walk.nil) := by
          have h := congrArg SimpleGraph.Walk.reverse hw₂_eq
          simpa [SimpleGraph.Walk.reverse_cons] using h
        have hsupp_tail : c.support.tail = u₁ :: (w₃.reverse.support ++ [v]) := by
          rw [hc_eq, hw₁_eq, hrev_eq]
          simp [SimpleGraph.Walk.support_append]
        rw [hsupp_tail, List.nodup_cons, List.nodup_append] at hnd
        rcases hnd with ⟨hu₁_not_mem, ⟨_, _, hw₃_disj_v⟩⟩
        have hu₁_ne_v : u₁ ≠ v := fun h => hu₁_not_mem (by simp [h])
        have hu₁_not_w₃ : ∀ x ∈ w₃.support, x ≠ u₁ := by
          intro x hx hxu₁
          subst hxu₁
          apply hu₁_not_mem
          exact List.mem_append_left _ (by simpa [SimpleGraph.Walk.support_reverse] using hx)
        have hv_not_w₃ : ∀ x ∈ w₃.support, x ≠ v := by
          intro x hx hxv
          subst x
          exact hw₃_disj_v v (by simpa [SimpleGraph.Walk.support_reverse] using hx)
            v (List.mem_singleton_self _) rfl
        let A : Set (Fin G.1) := {v}
        let B₁ : Set (Fin G.1) := {u₁}
        let C : Set (Fin G.1) := {x | x ∈ w₃.support}
        have hC_conn : (G.2.induce C).Connected := by
          have hto_u₃ : ∀ {a b : Fin G.1} (w : G.2.Walk a b) (hsub : ∀ z ∈ w.support, z ∈ C),
              ∀ (x : C), x.1 ∈ w.support →
                (G.2.induce C).Reachable ⟨a, hsub a w.start_mem_support⟩ x := by
            intro a b w
            induction w with
            | nil =>
              intro hsub ⟨x, hxC⟩ hx
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
              subst hx
              exact SimpleGraph.Reachable.refl _
            | @cons a b d hadj w ih =>
              intro hsub ⟨x, hxC⟩ hx
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact SimpleGraph.Reachable.refl _
              · have hsub' : ∀ z ∈ w.support, z ∈ C := fun z hz =>
                  hsub z (List.mem_cons_of_mem _ hz)
                have hadjC : (G.2.induce C).Adj
                    ⟨a, hsub a (List.mem_cons_self ..)⟩
                    ⟨b, hsub' b w.start_mem_support⟩ := hadj
                exact hadjC.reachable.trans (ih hsub' ⟨x, hxC⟩ hx')
          have : Nonempty C := ⟨⟨u₃, w₃.start_mem_support⟩⟩
          refine ⟨fun x y => ?_⟩
          have hx := hto_u₃ w₃ (fun _ hz => hz) x x.2
          have hy := hto_u₃ w₃ (fun _ hz => hz) y y.2
          exact hx.symm.trans hy
        have hdAB : Disjoint A B₁ := by
          rw [Set.disjoint_left]
          intro x hxA hxB
          rw [Set.mem_singleton_iff] at hxA hxB
          exact hu₁_ne_v (hxB.symm.trans hxA)
        have hdBC : Disjoint B₁ C := by
          rw [Set.disjoint_left]
          intro x hxB hxC
          rw [Set.mem_singleton_iff] at hxB
          exact hu₁_not_w₃ x hxC hxB
        have hdCA : Disjoint C A := by
          rw [Set.disjoint_left]
          intro x hxC hxA
          rw [Set.mem_singleton_iff] at hxA
          exact hv_not_w₃ x hxC hxA
        let M : Fin 3 → Set (Fin G.1) := fun u =>
          match u with
          | ⟨0, _⟩ => A
          | ⟨1, _⟩ => B₁
          | ⟨2, _⟩ => C
        refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro u
          fin_cases u
          · exact connected_induce_singleton G.2 v
          · exact connected_induce_singleton G.2 u₁
          · exact hC_conn
        · intro u u' huu'
          fin_cases u <;> fin_cases u'
          · exact absurd rfl huu'
          · exact hdAB
          · exact hdCA.symm
          · exact hdAB.symm
          · exact absurd rfl huu'
          · exact hdBC
          · exact hdCA
          · exact hdBC.symm
          · exact absurd rfl huu'
        · intro u u' hadj
          fin_cases u <;> fin_cases u'
          · exact False.elim (hadj.ne rfl)
          · exact ⟨v, rfl, u₁, rfl, h₁⟩
          · exact ⟨v, rfl, u₃, w₃.start_mem_support, h₃⟩
          · exact ⟨u₁, rfl, v, rfl, h₁.symm⟩
          · exact False.elim (hadj.ne rfl)
          · exact ⟨u₁, rfl, u₂, w₃.end_mem_support, h₂⟩
          · exact ⟨u₃, w₃.start_mem_support, v, rfl, h₃.symm⟩
          · exact ⟨u₂, w₃.end_mem_support, u₁, rfl, h₂.symm⟩
          · exact False.elim (hadj.ne rfl)
        · intro u x hx
          rw [hrev_eq]
          fin_cases u
          · simp only [M, A, Set.mem_singleton_iff] at hx
            subst hx
            simp
          · simp only [M, B₁, Set.mem_singleton_iff] at hx
            subst hx
            simp
          · simp only [M, C, Set.mem_ofPred_eq] at hx
            simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons,
              SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr (Or.inl (by simpa [SimpleGraph.Walk.support_reverse] using hx)))

/-- `k` pairwise vertex-disjoint cycles in `G` yield `Packs ⟨3, ⊤⟩ G k`. -/
lemma packs_K3_of_disjoint_cycles (G : FiniteGraph) (k : ℕ)
    (hcyc : ∃ (v : Fin k → Fin G.1) (c : ∀ i, G.2.Walk (v i) (v i)),
      (∀ i, (c i).IsCycle) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support)) :
    Packs ⟨3, ⊤⟩ G k := by
  obtain ⟨v, c, hc, hdisj⟩ := hcyc
  have hex : ∀ i : Fin k, ∃ B : Fin 3 → Set (Fin G.1),
      IsMinorModel ⟨3, ⊤⟩ G B ∧ ∀ u : Fin 3, B u ⊆ {x | x ∈ (c i).support} :=
    fun i => exists_isMinorModel_K3_of_cycle G (c i) (hc i)
  choose B hmod hsub using hex
  refine ⟨B, hmod, fun i j hij u w => ?_⟩
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hdisj i j hij x (hsub i u hxi) (hsub j w hxj)

/-! ### Section 2: Arithmetic bounds for the Erdős–Pósa recurrence -/

/-- Explicit `O(r log r)` threshold for the number of degree-3 vertices guaranteeing `r`
pairwise vertex-disjoint cycles in a `{0, 2, 3}`-graph. -/
def epBound (r : ℕ) : ℕ := 32 * r * (Nat.log 2 (r + 1) + 1)

lemma add_one_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

lemma sub_four_log_mono {a b : ℕ} (ha : 16 ≤ a) (hab : a ≤ b) :
    a + 4 * Nat.log 2 b ≤ b + 4 * Nat.log 2 a + 4 := by
  set ka := Nat.log 2 a
  set kb := Nat.log 2 b
  have hka_le_kb : ka ≤ kb := Nat.log_mono_right hab
  have hka4 : 4 ≤ ka := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ a)
  by_cases hstep : kb ≤ ka + 1
  · omega
  · set d := kb - ka
    have hd2 : 2 ≤ d := by omega
    have ha_lt : a < 2 ^ (ka + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have hb_ge : 2 ^ kb ≤ b := Nat.pow_log_le_self 2 (by omega)
    have hpow_ge : 32 ≤ 2 ^ (ka + 1) := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (ka + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_split : 2 ^ kb = 2 ^ (ka + 1) * 2 ^ (d - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hd_pow : d ≤ 2 ^ (d - 1) := by
      have h := add_one_le_two_pow (d - 1)
      omega
    have hdiff : 32 * (d - 1) ≤ 2 ^ kb - 2 ^ (ka + 1) := by
      rw [hpow_split, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul hpow_ge (by omega)
    have h4d : 4 * d ≤ 32 * (d - 1) := by omega
    omega

lemma epBound_step {r n : ℕ} (hr : 1 ≤ r) (hn : epBound (r + 1) ≤ n) :
    epBound r + (4 * Nat.log 2 n + 4) ≤ n := by
  set a := epBound (r + 1)
  set k := Nat.log 2 (r + 2)
  have ha16 : 16 ≤ a := by
    dsimp [a, epBound]
    have h1 : 1 ≤ Nat.log 2 (r + 1 + 1) + 1 := Nat.succ_pos _
    nlinarith
  have hmono := sub_four_log_mono ha16 hn
  have hlog_mono : Nat.log 2 (r + 1) ≤ k := Nat.log_mono_right (by omega)
  have ha_sub : epBound r + 32 * (k + 1) ≤ a := by
    dsimp [a, epBound]
    have h1 : 32 * r * (Nat.log 2 (r + 1) + 1) ≤ 32 * r * (k + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog_mono 1)
    have h2 : Nat.log 2 (r + 1 + 1) = k := rfl
    rw [h2]
    nlinarith
  have hk_le : k + 1 ≤ r + 2 := by
    have hpow : 2 ^ k ≤ r + 2 := Nat.pow_log_le_self 2 (by omega)
    have hlin : k + 1 ≤ 2 ^ k := add_one_le_two_pow k
    omega
  have hr_lt : r + 2 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (r + 2)
  have ha_lt : a < 2 ^ (2 * k + 7) := by
    have h1 : a ≤ 32 * ((r + 2) * (r + 2)) := by
      dsimp [a, epBound]
      have h2 : Nat.log 2 (r + 1 + 1) = k := rfl
      rw [h2]
      have h3 : r + 1 ≤ r + 2 := by omega
      nlinarith
    have h2 : 32 * ((r + 2) * (r + 2)) < 32 * (2 ^ (k + 1) * 2 ^ (k + 1)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr_lt hr_lt) (by norm_num)
    have h3 : 32 * (2 ^ (k + 1) * 2 ^ (k + 1)) = 2 ^ (2 * k + 7) := by
      have : (32 : ℕ) = 2 ^ 5 := by norm_num
      rw [this, ← pow_add, ← pow_add]
      congr 1
      omega
    omega
  have hloga : Nat.log 2 a ≤ 2 * k + 6 := by
    have hlt : Nat.log 2 a < 2 * k + 7 := Nat.log_lt_of_lt_pow (by omega) ha_lt
    omega
  omega

/-! ### Section 3: Cycle existence under min-degree ≥ 2 and Moore girth bound -/

/-- Every finite nonempty simple graph with minimum degree at least `2` contains a cycle. -/
lemma exists_cycle_of_min_deg_two {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, 2 ≤ deg G v) : ¬ G.IsAcyclic := by
  let Lset : Finset ℕ :=
    (Finset.range (Fintype.card V + 1)).filter
      (fun L => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = L)
  have h0_mem : 0 ∈ Lset := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos _, Classical.arbitrary V, Classical.arbitrary V,
      SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  let Lmax := Lset.max' ⟨0, h0_mem⟩
  have hLmax_mem : Lmax ∈ Lset := Finset.max'_mem Lset ⟨0, h0_mem⟩
  rw [Finset.mem_filter] at hLmax_mem
  obtain ⟨_, u, v, p, hp, hplen⟩ := hLmax_mem
  have hle_max : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ Lmax := by
    intro a b q hq
    apply Finset.le_max'
    rw [Finset.mem_filter, Finset.mem_range]
    have hnodup : q.support.Nodup := hq.support_nodup
    have hcard : q.support.length ≤ Fintype.card V := hnodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at hcard
    exact ⟨by omega, a, b, q, hq, rfl⟩
  intro hacyc
  cases p with
  | nil =>
    have hcard : 2 ≤ (nbrs G u).card := hdeg u
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs G u).card)
    rw [mem_nbrs] at hw
    have h1 := hle_max u w (SimpleGraph.Walk.cons hw SimpleGraph.Walk.nil)
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hw.ne]))
    simp at h1 hplen
    omega
  | @cons _ y _ h₁ p₁ =>
    have hcard : 2 ≤ (nbrs G u).card := hdeg u
    have hy_mem : y ∈ nbrs G u := mem_nbrs.mpr h₁
    have herase : 0 < ((nbrs G u).erase y).card := by
      rw [Finset.card_erase_of_mem hy_mem]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp herase
    rw [Finset.mem_erase, mem_nbrs] at hw
    obtain ⟨hwy, huw⟩ := hw
    by_cases hw_supp : w ∈ (SimpleGraph.Walk.cons h₁ p₁).support
    · have hp_take : ((SimpleGraph.Walk.cons h₁ p₁).takeUntil w hw_supp).IsPath :=
        hp.takeUntil hw_supp
      have hq_path : (huw.toWalk : G.Walk u w).IsPath :=
        SimpleGraph.Walk.IsPath.of_adj huw
      have hne_walks : (SimpleGraph.Walk.cons h₁ p₁).takeUntil w hw_supp ≠ huw.toWalk := by
        intro heq
        have hw_ne_u : w ≠ u := huw.ne.symm
        have hw_p₁ : w ∈ p₁.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw_supp
          exact hw_supp.resolve_left hw_ne_u
        have htake_cons :
            (SimpleGraph.Walk.cons h₁ p₁).takeUntil w hw_supp =
              SimpleGraph.Walk.cons h₁ (p₁.takeUntil w hw_p₁) := by
          simp [SimpleGraph.Walk.takeUntil, hw_ne_u.symm]
        rw [htake_cons] at heq
        have hsnd := congrArg SimpleGraph.Walk.snd heq
        simp [SimpleGraph.Adj.toWalk] at hsnd
        exact hwy hsnd.symm
      obtain ⟨u', v', p', q', _, _, hcyc⟩ := hp_take.exists_isCycle_of_ne hq_path hne_walks
      exact hacyc _ hcyc
    · have hnew : (SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons h₁ p₁)).IsPath :=
        SimpleGraph.Walk.IsPath.cons hp hw_supp
      have h1 := hle_max w v _ hnew
      simp at h1 hplen
      omega

/-- A finite `edist` value is realized by a path of that exact length. -/
lemma exists_isPath_of_edist_eq_coe {V : Type} (G : SimpleGraph V) {u v : V} {d : ℕ}
    (h : G.edist u v = (d : ℕ∞)) : ∃ p : G.Walk u v, p.IsPath ∧ p.length = d := by
  obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe h
  let p := w.toPath
  have hle1 : p.1.length ≤ d := by
    have hsub : List.Sublist p.1.support w.support := w.support_bypass_sublist_support
    have hlen := hsub.length_le
    simp only [SimpleGraph.Walk.length_support] at hlen
    omega
  have hle2 : d ≤ p.1.length := by
    have h1 : (d : ℕ∞) ≤ (p.1.length : ℕ∞) := h ▸ p.1.edist_le
    exact_mod_cast h1
  exact ⟨p.1, p.2, le_antisymm hle1 hle2⟩

/-- Moore girth bound: any finite nonempty simple graph of minimum degree ≥ 3 contains a cycle
of length at most `2 * Nat.log 2 (Fintype.card U) + 2`. -/
lemma moore_girth_bound {U : Type} [Fintype U] [Nonempty U] (M : SimpleGraph U)
    (hdeg : ∀ u : U, 3 ≤ deg M u) :
    ∃ (u : U) (c : M.Walk u u), c.IsCycle ∧ c.length ≤ 2 * Nat.log 2 (Fintype.card U) + 2 := by
  have hnotacyc : ¬ M.IsAcyclic :=
    exists_cycle_of_min_deg_two M (fun u => le_trans (by norm_num) (hdeg u))
  obtain ⟨u₀, c₀, hc₀, hg_eq⟩ := SimpleGraph.exists_girth_eq_length.mpr hnotacyc
  refine ⟨u₀, c₀, hc₀, ?_⟩
  rw [← hg_eq]
  set g := M.girth
  have hg3 : 3 ≤ g := SimpleGraph.three_le_girth hnotacyc
  let r₀ : U := Classical.arbitrary U
  let L : ℕ → Finset U := fun d => Finset.univ.filter (fun v => M.edist r₀ v = (d : ℕ∞))
  have hL1_card : 3 ≤ (L 1).card := by
    have hL1_eq : L 1 = nbrs M r₀ := by
      ext v
      simp [L, mem_nbrs, SimpleGraph.edist_eq_one_iff_adj]
    rw [hL1_eq]
    exact hdeg r₀
  have hno_same : ∀ d : ℕ, 2 * d + 1 < g → ∀ u ∈ L d, ∀ v ∈ L d, ¬ M.Adj u v := by
    intro d hdg u hu v hv hadj
    rw [Finset.mem_filter] at hu hv
    obtain ⟨pu, hpu, hpul⟩ := exists_isPath_of_edist_eq_coe M hu.2
    obtain ⟨pv, hpv, hpvl⟩ := exists_isPath_of_edist_eq_coe M hv.2
    have hv_not_pu : v ∉ pu.support := by
      intro hv_mem
      have hlt : (pu.takeUntil v hv_mem).length < pu.length :=
        SimpleGraph.Walk.length_takeUntil_lt_length hv_mem hadj.ne.symm
      have hed : (d : ℕ∞) ≤ ((pu.takeUntil v hv_mem).length : ℕ∞) :=
        hv.2 ▸ (pu.takeUntil v hv_mem).edist_le
      have hle : d ≤ (pu.takeUntil v hv_mem).length := by exact_mod_cast hed
      omega
    let pu' : M.Walk r₀ v := pu.concat hadj
    have hpu' : pu'.IsPath := hpu.concat hv_not_pu hadj
    have hpu'l : pu'.length = d + 1 := by simp [pu', hpul]
    have hne : pu' ≠ pv := fun heq => by
      have := congrArg SimpleGraph.Walk.length heq
      omega
    obtain ⟨w, _, _, c, hc, hcl⟩ := hpu'.exists_isCycle_length_le_add_of_ne hpv hne
    have hgc : g ≤ c.length := M.girth_le_length hc
    omega
  have hone_parent : ∀ d : ℕ, 2 * (d + 1) < g → ∀ w ∈ L (d + 1),
      (nbrs M w ∩ L d).card ≤ 1 := by
    intro d hdg w hw
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rw [Finset.mem_inter, mem_nbrs, Finset.mem_filter] at ha hb
    rw [Finset.mem_filter] at hw
    obtain ⟨pa, hpa, hpal⟩ := exists_isPath_of_edist_eq_coe M ha.2.2
    obtain ⟨pb, hpb, hpbl⟩ := exists_isPath_of_edist_eq_coe M hb.2.2
    have hw_not_pa : w ∉ pa.support := by
      intro hw_mem
      have hle : (pa.takeUntil w hw_mem).length ≤ pa.length :=
        pa.length_takeUntil_le_length hw_mem
      have hed : ((d + 1 : ℕ) : ℕ∞) ≤ ((pa.takeUntil w hw_mem).length : ℕ∞) :=
        hw.2 ▸ (pa.takeUntil w hw_mem).edist_le
      have hge : d + 1 ≤ (pa.takeUntil w hw_mem).length := by exact_mod_cast hed
      omega
    have hw_not_pb : w ∉ pb.support := by
      intro hw_mem
      have hle : (pb.takeUntil w hw_mem).length ≤ pb.length :=
        pb.length_takeUntil_le_length hw_mem
      have hed : ((d + 1 : ℕ) : ℕ∞) ≤ ((pb.takeUntil w hw_mem).length : ℕ∞) :=
        hw.2 ▸ (pb.takeUntil w hw_mem).edist_le
      have hge : d + 1 ≤ (pb.takeUntil w hw_mem).length := by exact_mod_cast hed
      omega
    let qa : M.Walk r₀ w := pa.concat ha.1.symm
    let qb : M.Walk r₀ w := pb.concat hb.1.symm
    have hqa : qa.IsPath := hpa.concat hw_not_pa ha.1.symm
    have hqb : qb.IsPath := hpb.concat hw_not_pb hb.1.symm
    have hqal : qa.length = d + 1 := by simp [qa, hpal]
    have hqbl : qb.length = d + 1 := by simp [qb, hpbl]
    have hne : qa ≠ qb := fun heq => by
      have hpen := congrArg SimpleGraph.Walk.penultimate heq
      have hpa_pen : qa.penultimate = a := by
        dsimp [qa]
        rw [← SimpleGraph.Walk.snd_reverse, SimpleGraph.Walk.reverse_concat]
        simp
      have hpb_pen : qb.penultimate = b := by
        dsimp [qb]
        rw [← SimpleGraph.Walk.snd_reverse, SimpleGraph.Walk.reverse_concat]
        simp
      exact hab (hpa_pen.symm.trans (hpen.trans hpb_pen))
    obtain ⟨z, _, _, c, hc, hcl⟩ := hqa.exists_isCycle_length_le_add_of_ne hqb hne
    have hgc : g ≤ c.length := M.girth_le_length hc
    omega
  have hnbr_layers : ∀ d : ℕ, 1 ≤ d → ∀ v ∈ L d,
      nbrs M v ⊆ L (d - 1) ∪ L d ∪ L (d + 1) := by
    intro d hd v hv w hw
    rw [Finset.mem_filter] at hv
    rw [mem_nbrs] at hw
    have h1 : M.edist r₀ w ≤ ((d + 1 : ℕ) : ℕ∞) := by
      calc M.edist r₀ w ≤ M.edist r₀ v + M.edist v w := M.edist_triangle
        _ = (d : ℕ∞) + 1 := by rw [hv.2, SimpleGraph.edist_eq_one_iff_adj.mpr hw]
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    have h2 : (d : ℕ∞) ≤ M.edist r₀ w + 1 := by
      calc (d : ℕ∞) = M.edist r₀ v := hv.2.symm
        _ ≤ M.edist r₀ w + M.edist w v := M.edist_triangle
        _ = M.edist r₀ w + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hw.symm]
    have hne_top : M.edist r₀ w ≠ ⊤ := by
      intro htop
      rw [htop] at h1
      exact ENat.natCast_ne_top (d + 1) (top_unique h1)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, M.edist r₀ w = (k : ℕ∞) :=
      ⟨(M.edist r₀ w).toNat, (ENat.natCast_toNat hne_top).symm⟩
    rw [hk] at h1 h2
    have h1' : k ≤ d + 1 := by exact_mod_cast h1
    have h2' : d ≤ k + 1 := by exact_mod_cast h2
    simp only [Finset.mem_union, L, Finset.mem_filter, Finset.mem_univ, true_and, hk]
    have hcases : k = d - 1 ∨ k = d ∨ k = d + 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  have hlayer_grow : ∀ d : ℕ, 1 ≤ d → 2 * d + 2 < g →
      2 * (L d).card ≤ (L (d + 1)).card := by
    intro d hd hdg
    have hlow : ∀ v ∈ L d, 2 ≤ (nbrs M v ∩ L (d + 1)).card := by
      intro v hv
      have hsub := hnbr_layers d hd v hv
      have hsub' : nbrs M v ⊆
          (nbrs M v ∩ L (d - 1)) ∪ (nbrs M v ∩ L d) ∪
            (nbrs M v ∩ L (d + 1)) := by
        intro w hw
        have hwl := hsub hw
        simp only [Finset.mem_union, Finset.mem_inter] at hwl ⊢
        rcases hwl with (h1 | h2) | h3
        · exact Or.inl (Or.inl ⟨hw, h1⟩)
        · exact Or.inl (Or.inr ⟨hw, h2⟩)
        · exact Or.inr ⟨hw, h3⟩
      have hcard_le := Finset.card_le_card hsub'
      have h1 := Finset.card_union_le
        ((nbrs M v ∩ L (d - 1)) ∪ (nbrs M v ∩ L d))
        (nbrs M v ∩ L (d + 1))
      have h2 := Finset.card_union_le
        (nbrs M v ∩ L (d - 1)) (nbrs M v ∩ L d)
      have hsame0 : (nbrs M v ∩ L d).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_inter, mem_nbrs] at hw
        exact hno_same d (by omega) v hv w hw.2 hw.1
      have hpar1 : (nbrs M v ∩ L (d - 1)).card ≤ 1 := by
        have hstep : d = (d - 1) + 1 := by omega
        have hv' : v ∈ L ((d - 1) + 1) := hstep ▸ hv
        exact hone_parent (d - 1) (by omega) v hv'
      have hdv : 3 ≤ (nbrs M v).card := hdeg v
      omega
    have hsum1 : 2 * (L d).card ≤ ∑ v ∈ L d, (nbrs M v ∩ L (d + 1)).card := by
      calc 2 * (L d).card = ∑ _v ∈ L d, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ L d, (nbrs M v ∩ L (d + 1)).card := Finset.sum_le_sum hlow
    have hdouble :
        ∑ v ∈ L d, (nbrs M v ∩ L (d + 1)).card =
          ∑ w ∈ L (d + 1), (nbrs M w ∩ L d).card := by
      have hL : ∀ v ∈ L d, (nbrs M v ∩ L (d + 1)).card =
          ∑ w ∈ L (d + 1), if M.Adj v w then 1 else 0 := by
        intro v _
        rw [← Finset.card_filter]
        congr 1
        ext w
        simp [Finset.mem_inter, mem_nbrs, and_comm]
      have hR : ∀ w ∈ L (d + 1), (nbrs M w ∩ L d).card =
          ∑ v ∈ L d, if M.Adj v w then 1 else 0 := by
        intro w _
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp [Finset.mem_inter, mem_nbrs, SimpleGraph.adj_comm, and_comm]
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    have hsum2 : ∑ w ∈ L (d + 1), (nbrs M w ∩ L d).card ≤ (L (d + 1)).card := by
      calc ∑ w ∈ L (d + 1), (nbrs M w ∩ L d).card
          ≤ ∑ _w ∈ L (d + 1), 1 := Finset.sum_le_sum (fun w hw => hone_parent d (by omega) w hw)
        _ = (L (d + 1)).card := by simp
    omega
  set m := (g - 3) / 2
  have hpow_layer : ∀ k : ℕ, k ≤ m → 2 ^ (k + 1) ≤ (L (k + 1)).card := by
    intro k
    induction k with
    | zero =>
      intro _
      show 2 ^ 1 ≤ (L 1).card
      omega
    | succ j ih =>
      intro hjm
      have h1 : 2 ^ (j + 1) ≤ (L (j + 1)).card := ih (by omega)
      have h2 : 2 * (L (j + 1)).card ≤ (L (j + 2)).card :=
        hlayer_grow (j + 1) (by omega) (by omega)
      show 2 ^ (j + 2) ≤ (L (j + 2)).card
      rw [pow_succ']
      omega
  have hcard_ge : 2 ^ (m + 1) ≤ Fintype.card U :=
    le_trans (hpow_layer m le_rfl) (Finset.card_le_univ (L (m + 1)))
  have hlog_ge : m + 1 ≤ Nat.log 2 (Fintype.card U) :=
    Nat.le_log_of_pow_le (by norm_num) hcard_ge
  omega

/-! ### Section 4: `{0, 2, 3}`-graphs, `U`-threads, and the short-`U`-cycle lemma -/

/-- A simple graph whose vertex degrees all belong to `{0, 2, 3}`. -/
def IsSubcubic23 {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∀ v : V, deg H v = 0 ∨ deg H v = 2 ∨ deg H v = 3

/-- The set of degree-3 (branch) vertices of `H`. -/
def deg3Set {V : Type} [Fintype V] (H : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => deg H v = 3)

/-- A `U`-thread in `H`: a path of length ≥ 1 whose endpoints lie in `U` and whose strictly
internal vertices all lie outside `U`. -/
def IsThread {V : Type} (H : SimpleGraph V) (U : Set V) {u v : V} (p : H.Walk u v) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ u ∈ U ∧ v ∈ U ∧ ∀ w ∈ p.support, w ∈ U → w = u ∨ w = v

lemma eq_of_deg_two {V : Type} [Fintype V] (H : SimpleGraph V) {x a b c : V}
    (hx : deg H x = 2) (ha : H.Adj x a) (hb : H.Adj x b) (hc : H.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  have hsub : ({a, b, c} : Finset V) ⊆ nbrs H x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_nbrs]
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hle : 3 ≤ deg H x := hcard ▸ Finset.card_le_card hsub
  omega

lemma deg_eq_two_of_adj_not_deg3 {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    {x y : V} (hxy : H.Adj x y) (hxU : x ∉ deg3Set H) : deg H x = 2 := by
  have hpos : 0 < deg H x := Finset.card_pos.mpr ⟨y, mem_nbrs.mpr hxy⟩
  have hne3 : deg H x ≠ 3 := fun h3 => hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
  rcases hH x with h0 | h2 | h3
  · omega
  · exact h2
  · exact absurd h3 hne3

lemma deg2_walk_unique_next {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    {a b c : V} (p : H.Walk a b) (q : H.Walk a c)
    (hp : p.IsPath) (hq : q.IsPath)
    (hpl : 1 ≤ p.length) (hql : 1 ≤ q.length)
    (hsnd : p.snd = q.snd)
    (hb : b ∈ deg3Set H) (hc : c ∈ deg3Set H)
    (hp_int : ∀ w ∈ p.support.tail, w ≠ b → w ∉ deg3Set H)
    (hq_int : ∀ w ∈ q.support.tail, w ≠ c → w ∉ deg3Set H) :
    b = c ∧ p.support = q.support := by
  induction p generalizing c with
  | nil => simp at hpl
  | @cons a x b hax p' ih =>
    cases q with
    | nil => simp at hql
    | @cons _ x' _ hax' q' =>
      simp only [SimpleGraph.Walk.snd_cons] at hsnd
      subst hsnd
      by_cases hxU : x ∈ deg3Set H
      · have hxb : x = b := by
          by_contra hne
          exact hp_int x (by simp) hne hxU
        have hxc : x = c := by
          by_contra hne
          exact hq_int x (by simp) hne hxU
        subst hxb
        subst hxc
        have hp'nil : p' = SimpleGraph.Walk.nil := by
          cases p' with
          | nil => rfl
          | cons _ p'' =>
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact absurd p''.end_mem_support hnd.2.1
        have hq'nil : q' = SimpleGraph.Walk.nil := by
          cases q' with
          | nil => rfl
          | cons _ q'' =>
            have hnd := hq.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact absurd q''.end_mem_support hnd.2.1
        subst hp'nil
        subst hq'nil
        exact ⟨rfl, rfl⟩
      · have hxb : x ≠ b := fun h => hxU (h ▸ hb)
        have hxc : x ≠ c := fun h => hxU (h ▸ hc)
        have hp'_len : 1 ≤ p'.length := by
          cases p' with
          | nil => exact absurd rfl hxb
          | cons _ _ => simp
        have hq'_len : 1 ≤ q'.length := by
          cases q' with
          | nil => exact absurd rfl hxc
          | cons _ _ => simp
        have hdegx : deg H x = 2 := deg_eq_two_of_adj_not_deg3 H hH hax.symm hxU
        have hp'_not_nil : ¬ p'.Nil := walk_not_nil_of_one_le_length hp'_len
        have hq'_not_nil : ¬ q'.Nil := walk_not_nil_of_one_le_length hq'_len
        have hadj_p : H.Adj x p'.snd := p'.adj_snd hp'_not_nil
        have hadj_q : H.Adj x q'.snd := q'.adj_snd hq'_not_nil
        have ha_ne_p : a ≠ p'.snd := by
          intro heq
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (heq ▸ walk_snd_mem_support p')
        have ha_ne_q : a ≠ q'.snd := by
          intro heq
          have hnd := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (heq ▸ walk_snd_mem_support q')
        have hsnd' : p'.snd = q'.snd :=
          eq_of_deg_two H hdegx hax.symm hadj_p hadj_q ha_ne_p ha_ne_q
        have hp'_int : ∀ w ∈ p'.support.tail, w ≠ b → w ∉ deg3Set H := fun w hw hwb =>
          hp_int w (by simp [List.mem_of_mem_tail hw]) hwb
        have hq'_int : ∀ w ∈ q'.support.tail, w ≠ c → w ∉ deg3Set H := fun w hw hwc =>
          hq_int w (by simp [List.mem_of_mem_tail hw]) hwc
        obtain ⟨hbc, hsupp⟩ := ih q' hp.of_cons hq.of_cons hp'_len hq'_len hsnd' hb hc hp'_int hq'_int
        exact ⟨hbc, by simp [hsupp]⟩

lemma split_thread_internal {V : Type} [Fintype V] (H : SimpleGraph V)
    {u v w : V} {p : H.Walk u v} (hp : IsThread H (deg3Set H : Set V) p)
    (hwp : w ∈ p.support) (hwU : w ∉ deg3Set H) :
    1 ≤ (p.takeUntil w hwp).reverse.length ∧
    1 ≤ (p.dropUntil w hwp).length ∧
    (p.takeUntil w hwp).reverse.snd ≠ (p.dropUntil w hwp).snd ∧
    (∀ x ∈ (p.takeUntil w hwp).reverse.support.tail, x ≠ u → x ∉ deg3Set H) ∧
    (∀ x ∈ (p.dropUntil w hwp).support.tail, x ≠ v → x ∉ deg3Set H) := by
  let p₁ := p.takeUntil w hwp
  let p₂ := p.dropUntil w hwp
  have hwu : w ≠ u := fun h => hwU (h ▸ hp.2.2.1)
  have hwv : w ≠ v := fun h => hwU (h ▸ hp.2.2.2.1)
  have hp₁_len : 1 ≤ p₁.reverse.length := by
    rw [SimpleGraph.Walk.length_reverse]
    cases h : p₁ with
    | nil => exact absurd rfl hwu.symm
    | cons _ _ => simp
  have hp₂_len : 1 ≤ p₂.length := by
    cases h : p₂ with
    | nil => exact absurd rfl hwv
    | cons _ _ => simp
  have hp₂_nn : ¬ p₂.Nil := walk_not_nil_of_one_le_length hp₂_len
  have hspec : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hwp
  have hnd := hp.1.support_nodup
  rw [← hspec, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
  refine ⟨hp₁_len, hp₂_len, ?_, ?_, ?_⟩
  · intro heq
    exact hnd.2.2 _ (walk_reverse_snd_mem_support p₁) _ (walk_snd_mem_tail p₂ hp₂_nn) heq
  · intro x hx hxu hxU
    have hx_p₁ : x ∈ p₁.support := by
      simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail hx
    have hx_p : x ∈ p.support := SimpleGraph.Walk.support_takeUntil_subset_support p hwp hx_p₁
    rcases hp.2.2.2.2 x hx_p hxU with h1 | h2
    · exact hxu h1
    · exact hnd.2.2 x hx_p₁ v (walk_end_mem_tail p₂ hp₂_nn) h2
  · intro x hx hxv hxU
    have hx_p : x ∈ p.support :=
      SimpleGraph.Walk.support_dropUntil_subset_support p hwp (List.mem_of_mem_tail hx)
    rcases hp.2.2.2.2 x hx_p hxU with h1 | h2
    · exact hnd.2.2 u p₁.start_mem_support x hx h1.symm
    · exact hxv h2

lemma isThread_inter_internal {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    {u₁ v₁ u₂ v₂ : V} {p : H.Walk u₁ v₁} {q : H.Walk u₂ v₂}
    (hp : IsThread H (deg3Set H : Set V) p) (hq : IsThread H (deg3Set H : Set V) q)
    {w : V} (hwp : w ∈ p.support) (hwq : w ∈ q.support) (hwU : w ∉ deg3Set H) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  let p₁ : H.Walk u₁ w := p.takeUntil w hwp
  let p₂ : H.Walk w v₁ := p.dropUntil w hwp
  let q₁ : H.Walk u₂ w := q.takeUntil w hwq
  let q₂ : H.Walk w v₂ := q.dropUntil w hwq
  obtain ⟨hp₁_len, hp₂_len, hab_p, hp₁_int, hp₂_int⟩ := split_thread_internal H hp hwp hwU
  obtain ⟨hq₁_len, hq₂_len, hab_q, hq₁_int, hq₂_int⟩ := split_thread_internal H hq hwq hwU
  have hp₁_nn : ¬ p₁.reverse.Nil := walk_not_nil_of_one_le_length hp₁_len
  have hp₂_nn : ¬ p₂.Nil := walk_not_nil_of_one_le_length hp₂_len
  have hq₁_nn : ¬ q₁.reverse.Nil := walk_not_nil_of_one_le_length hq₁_len
  have hq₂_nn : ¬ q₂.Nil := walk_not_nil_of_one_le_length hq₂_len
  have hap : H.Adj w p₁.reverse.snd := p₁.reverse.adj_snd hp₁_nn
  have hbp : H.Adj w p₂.snd := p₂.adj_snd hp₂_nn
  have haq : H.Adj w q₁.reverse.snd := q₁.reverse.adj_snd hq₁_nn
  have hbq : H.Adj w q₂.snd := q₂.adj_snd hq₂_nn
  have hdegw : deg H w = 2 := deg_eq_two_of_adj_not_deg3 H hH hbp hwU
  by_cases hmatch : p₁.reverse.snd = q₁.reverse.snd
  · have hmatch2 : p₂.snd = q₂.snd :=
      eq_of_deg_two H hdegw hap hbp hbq hab_p (hmatch ▸ hab_q)
    have h1 := (deg2_walk_unique_next H hH p₁.reverse q₁.reverse
      (hp.1.takeUntil hwp).reverse (hq.1.takeUntil hwq).reverse hp₁_len hq₁_len hmatch
      hp.2.2.1 hq.2.2.1 hp₁_int hq₁_int).1
    have h2 := (deg2_walk_unique_next H hH p₂ q₂
      (hp.1.dropUntil hwp) (hq.1.dropUntil hwq) hp₂_len hq₂_len hmatch2
      hp.2.2.2.1 hq.2.2.2.1 hp₂_int hq₂_int).1
    exact Or.inl ⟨h1, h2⟩
  · have hmatch1 : p₁.reverse.snd = q₂.snd :=
      (eq_of_deg_two H hdegw haq hbq hap hab_q (Ne.symm hmatch)).symm
    have hmatch2 : p₂.snd = q₁.reverse.snd :=
      eq_of_deg_two H hdegw hap hbp haq hab_p hmatch
    have h1 := (deg2_walk_unique_next H hH p₁.reverse q₂
      (hp.1.takeUntil hwp).reverse (hq.1.dropUntil hwq) hp₁_len hq₂_len hmatch1
      hp.2.2.1 hq.2.2.2.1 hp₁_int hq₂_int).1
    have h2 := (deg2_walk_unique_next H hH p₂ q₁.reverse
      (hp.1.dropUntil hwp) (hq.1.takeUntil hwq).reverse hp₂_len hq₁_len hmatch2
      hp.2.2.2.1 hq.2.2.1 hp₂_int hq₁_int).1
    exact Or.inr ⟨h1, h2⟩

lemma parallel_threads_cycle {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    {a b : V} (p₁ p₂ : H.Walk a b)
    (hp₁ : IsThread H (deg3Set H : Set V) p₁) (hp₂ : IsThread H (deg3Set H : Set V) p₂)
    (hsnd_ne : p₁.snd ≠ p₂.snd) :
    ∃ c : H.Walk a a, c.IsCycle ∧ (c.support.toFinset ∩ deg3Set H).card ≤ 2 := by
  have hab : a ≠ b := ne_of_isPath_length_pos hp₁.1 hp₁.2.1
  have hdisj_tail : p₁.support.tail.Disjoint p₂.reverse.support.tail := by
    intro w hw1 hw2
    have hwp₁ : w ∈ p₁.support := List.mem_of_mem_tail hw1
    have hwp₂ : w ∈ p₂.support := by
      simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail hw2
    by_cases hwU : w ∈ deg3Set H
    · rcases hp₁.2.2.2.2 w hwp₁ hwU with rfl | rfl
      · have hnd := hp₁.1.support_nodup
        rw [← SimpleGraph.Walk.cons_tail_support p₁, List.nodup_cons] at hnd
        exact hnd.1 hw1
      · have hnd := hp₂.1.reverse.support_nodup
        rw [← SimpleGraph.Walk.cons_tail_support p₂.reverse, List.nodup_cons] at hnd
        exact hnd.1 hw2
    · let p₁a : H.Walk a w := p₁.takeUntil w hwp₁
      let p₁b : H.Walk w b := p₁.dropUntil w hwp₁
      let p₂a : H.Walk a w := p₂.takeUntil w hwp₂
      let p₂b : H.Walk w b := p₂.dropUntil w hwp₂
      obtain ⟨h1a_len, h1b_len, _, h1a_int, _⟩ := split_thread_internal H hp₁ hwp₁ hwU
      obtain ⟨h2a_len, h2b_len, hab2, h2a_int, h2b_int⟩ := split_thread_internal H hp₂ hwp₂ hwU
      have h1a_nn : ¬ p₁a.reverse.Nil := walk_not_nil_of_one_le_length h1a_len
      have h1b_nn : ¬ p₁b.Nil := walk_not_nil_of_one_le_length h1b_len
      have h2a_nn : ¬ p₂a.reverse.Nil := walk_not_nil_of_one_le_length h2a_len
      have h2b_nn : ¬ p₂b.Nil := walk_not_nil_of_one_le_length h2b_len
      have h1a_nn' : ¬ p₁a.Nil := fun h => h1a_nn (by simpa using h)
      have h2a_nn' : ¬ p₂a.Nil := fun h => h2a_nn (by simpa using h)
      have hdegw : deg H w = 2 := deg_eq_two_of_adj_not_deg3 H hH (p₁b.adj_snd h1b_nn) hwU
      by_cases hm : p₁a.reverse.snd = p₂a.reverse.snd
      · have hsupp := (deg2_walk_unique_next H hH p₁a.reverse p₂a.reverse
          (hp₁.1.takeUntil hwp₁).reverse (hp₂.1.takeUntil hwp₂).reverse
          h1a_len h2a_len hm hp₁.2.2.1 hp₂.2.2.1 h1a_int h2a_int).2
        have hsupp_eq : p₁a.support = p₂a.support := by
          have := congrArg List.reverse hsupp
          simpa [SimpleGraph.Walk.support_reverse] using this
        have hs1 : p₁.snd = p₁a.snd := by
          rw [← SimpleGraph.Walk.take_spec p₁ hwp₁]
          exact walk_snd_append_of_not_nil p₁a p₁b h1a_nn'
        have hs2 : p₂.snd = p₂a.snd := by
          rw [← SimpleGraph.Walk.take_spec p₂ hwp₂]
          exact walk_snd_append_of_not_nil p₂a p₂b h2a_nn'
        apply hsnd_ne
        rw [hs1, hs2, walk_snd_eq_getD p₁a h1a_nn', walk_snd_eq_getD p₂a h2a_nn', hsupp_eq]
      · have hm2 : p₁a.reverse.snd = p₂b.snd :=
          (eq_of_deg_two H hdegw (p₂a.reverse.adj_snd h2a_nn) (p₂b.adj_snd h2b_nn)
            (p₁a.reverse.adj_snd h1a_nn) hab2 (Ne.symm hm)).symm
        have hcontr := (deg2_walk_unique_next H hH p₁a.reverse p₂b
          (hp₁.1.takeUntil hwp₁).reverse (hp₂.1.dropUntil hwp₂)
          h1a_len h2b_len hm2 hp₁.2.2.1 hp₂.2.2.2.1 h1a_int h2b_int).1
        exact hab hcontr
  have hlen_gt : 1 < p₁.length ∨ 1 < p₂.reverse.length := by
    by_contra hnot
    push Not at hnot
    have hl1 : p₁.length = 1 := by have := hp₁.2.1; omega
    have hl2 : p₂.length = 1 := by
      have := hp₂.2.1
      rw [SimpleGraph.Walk.length_reverse] at hnot
      omega
    exact hsnd_ne ((snd_eq_end_of_length_one hl1).trans (snd_eq_end_of_length_one hl2).symm)
  let cyc : H.Walk a a := p₁.append p₂.reverse
  have hcyc : cyc.IsCycle := hp₁.1.isCycle_append hp₂.1.reverse hdisj_tail hlen_gt
  refine ⟨cyc, hcyc, ?_⟩
  have hsub : cyc.support.toFinset ∩ deg3Set H ⊆ {a, b} := by
    intro w hw
    rw [Finset.mem_inter, List.mem_toFinset] at hw
    simp only [cyc, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hw.1 with hw1 | hw2
    · exact hp₁.2.2.2.2 w hw1 hw.2
    · exact hp₂.2.2.2.2 w hw2 hw.2
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

lemma exists_thread_or_loop {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    {u x : V} (hu : u ∈ deg3Set H) (hux : H.Adj u x) :
    (∃ c : H.Walk u u, c.IsCycle ∧ (c.support.toFinset ∩ deg3Set H).card ≤ 1) ∨
      ∃ (v : V) (p : H.Walk u v), IsThread H (deg3Set H : Set V) p ∧ p.snd = x := by
  have hrec : ∀ (fuel : ℕ) (y : V) (p : H.Walk u y),
      p.IsPath → 1 ≤ p.length → p.snd = x →
      (∀ w ∈ p.support.tail, w ∉ deg3Set H) →
      Fintype.card V - p.length ≤ fuel →
      (∃ c : H.Walk u u, c.IsCycle ∧ (c.support.toFinset ∩ deg3Set H).card ≤ 1) ∨
        ∃ (v : V) (q : H.Walk u v), IsThread H (deg3Set H : Set V) q ∧ q.snd = x := by
    intro fuel
    induction fuel with
    | zero =>
      intro y p hp hpl _ _ hfuel
      have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support] at hcard
      omega
    | succ f ih =>
      intro y p hp hpl hpsnd hp_no hfuel
      have hp_nn : ¬ p.Nil := walk_not_nil_of_one_le_length hpl
      have hy_not_U : y ∉ deg3Set H := hp_no y (walk_end_mem_tail p hp_nn)
      have hpen_adj : H.Adj p.penultimate y := p.adj_penultimate hp_nn
      have hdegy : deg H y = 2 := deg_eq_two_of_adj_not_deg3 H hH hpen_adj.symm hy_not_U
      have hpen_mem : p.penultimate ∈ nbrs H y := mem_nbrs.mpr hpen_adj.symm
      have herase : 0 < ((nbrs H y).erase p.penultimate).card := by
        rw [Finset.card_erase_of_mem hpen_mem]
        change 0 < deg H y - 1
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp herase
      rw [Finset.mem_erase, mem_nbrs] at hz
      obtain ⟨hz_ne_pen, hyz⟩ := hz
      by_cases hzu : z = u
      · left
        subst z
        have hpl2 : 1 < p.length := by
          by_contra hle
          have hlen1 : p.length = 1 := by omega
          have hpen_u : p.penultimate = u := by
            simp [SimpleGraph.Walk.penultimate, hlen1]
          exact hz_ne_pen hpen_u.symm
        let c : H.Walk u u := p.append hyz.toWalk
        have hc : c.IsCycle := by
          refine hp.isCycle_append (SimpleGraph.Walk.IsPath.of_adj hyz) ?_ (Or.inl hpl2)
          intro w hw1 hw2
          simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at hw2
          subst hw2
          have hnd := hp.support_nodup
          rw [← SimpleGraph.Walk.cons_tail_support p, List.nodup_cons] at hnd
          exact hnd.1 hw1
        refine ⟨c, hc, ?_⟩
        have hsub : c.support.toFinset ∩ deg3Set H ⊆ {u} := by
          intro w hw
          rw [Finset.mem_inter, List.mem_toFinset] at hw
          rw [Finset.mem_singleton]
          simp only [c, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Adj.toWalk,
            SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw.1 with hwp | rfl | rfl
          · rw [← SimpleGraph.Walk.cons_tail_support p, List.mem_cons] at hwp
            rcases hwp with rfl | hwt
            · rfl
            · exact absurd hw.2 (hp_no w hwt)
          · exact absurd hw.2 hy_not_U
          · rfl
        exact (Finset.card_le_card hsub).trans (by simp)
      · by_cases hz_mem : z ∈ p.support
        · exfalso
          have hz_tail : z ∈ p.support.tail := by
            rw [← SimpleGraph.Walk.cons_tail_support p, List.mem_cons] at hz_mem
            exact hz_mem.resolve_left hzu
          have hz_not_U : z ∉ deg3Set H := hp_no z hz_tail
          have hdegz : deg H z = 2 := deg_eq_two_of_adj_not_deg3 H hH hyz.symm hz_not_U
          let q₁ : H.Walk u z := p.takeUntil z hz_mem
          let q₂ : H.Walk z y := p.dropUntil z hz_mem
          have hq₁_nn : ¬ q₁.Nil := fun h => hzu (SimpleGraph.Walk.Nil.eq h).symm
          have hq₂_nn : ¬ q₂.Nil := fun h => hyz.ne (SimpleGraph.Walk.Nil.eq h).symm
          have ha_adj : H.Adj z q₁.reverse.snd := q₁.reverse.adj_snd (by
            intro h; exact hq₁_nn (by simpa using h))
          have hb_adj : H.Adj z q₂.snd := q₂.adj_snd hq₂_nn
          have hspec : q₁.append q₂ = p := SimpleGraph.Walk.take_spec p hz_mem
          have hnd := hp.support_nodup
          rw [← hspec, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          have hab : q₁.reverse.snd ≠ q₂.snd := fun heq =>
            hnd.2.2 _ (walk_reverse_snd_mem_support q₁) _ (walk_snd_mem_tail q₂ hq₂_nn) heq
          have hay : q₁.reverse.snd ≠ y := fun heq =>
            hnd.2.2 _ (walk_reverse_snd_mem_support q₁) _ (walk_end_mem_tail q₂ hq₂_nn) heq
          have hby : q₂.snd = y := eq_of_deg_two H hdegz ha_adj hb_adj hyz.symm hab hay
          have hq₂_len1 : q₂.length = 1 := by
            have hq₂_path : q₂.IsPath := hp.dropUntil hz_mem
            cases hq₂_eq : q₂ with
            | nil => exact absurd (hq₂_eq ▸ SimpleGraph.Walk.Nil.nil) hq₂_nn
            | @cons _ w₂ _ hzw₂ q₂' =>
              have hw₂y : w₂ = y := by
                have := congrArg SimpleGraph.Walk.snd hq₂_eq
                simpa [hby] using this.symm
              subst hw₂y
              cases q₂' with
              | nil => rfl
              | cons _ q₂'' =>
                have hnd₂ := hq₂_path.support_nodup
                rw [hq₂_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
                  List.nodup_cons, List.nodup_cons] at hnd₂
                exact absurd q₂''.end_mem_support hnd₂.2.1
          have hz_eq_pen : z = p.penultimate := by
            have hlen : p.length = q₁.length + 1 := by
              rw [← hspec, SimpleGraph.Walk.length_append, hq₂_len1]
            simp only [SimpleGraph.Walk.penultimate, hlen, Nat.add_sub_cancel]
            rw [← hspec, SimpleGraph.Walk.getVert_append]
            simp
          exact hz_ne_pen hz_eq_pen
        · let p' : H.Walk u z := p.concat hyz
          have hp'_path : p'.IsPath := hp.concat hz_mem hyz
          have hp'_snd : p'.snd = x := by
            cases p with
            | nil => simp at hpl
            | cons _ _ => simpa [p'] using hpsnd
          have hp'_len : 1 ≤ p'.length := by simp [p']
          by_cases hzU : z ∈ deg3Set H
          · right
            refine ⟨z, p', ⟨hp'_path, hp'_len, hu, hzU, ?_⟩, hp'_snd⟩
            intro w hw hwU
            rw [show p'.support = p.support ++ [z] by simp [p', SimpleGraph.Walk.support_concat]] at hw
            rw [List.mem_append, List.mem_singleton] at hw
            rcases hw with hwp | rfl
            · rw [← SimpleGraph.Walk.cons_tail_support p, List.mem_cons] at hwp
              rcases hwp with rfl | hwt
              · exact Or.inl rfl
              · exact absurd hwU (hp_no w hwt)
            · exact Or.inr rfl
          · apply ih z p' hp'_path hp'_len hp'_snd
            · intro w hw
              have htail : p'.support.tail = p.support.tail ++ [z] := by
                cases p with
                | nil => simp at hpl
                | cons _ _ => simp [p', SimpleGraph.Walk.support_concat]
              rw [htail, List.mem_append, List.mem_singleton] at hw
              rcases hw with hwt | rfl
              · exact hp_no w hwt
              · exact hzU
            · simp only [p', SimpleGraph.Walk.length_concat]
              omega
  by_cases hxU : x ∈ deg3Set H
  · right
    refine ⟨x, hux.toWalk, ⟨SimpleGraph.Walk.IsPath.of_adj hux, by simp, hu, hxU, ?_⟩, by simp⟩
    intro w hw _
    simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    exact hw
  · refine hrec (Fintype.card V) x hux.toWalk (SimpleGraph.Walk.IsPath.of_adj hux)
      (by simp) (by simp) ?_ (Nat.sub_le _ _)
    intro w hw
    simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.mem_singleton] at hw
    exact hw ▸ hxU

lemma lift_thread_path {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    (M : SimpleGraph {v : V // v ∈ deg3Set H})
    (pickThread : ∀ {a b : {v : V // v ∈ deg3Set H}}, M.Adj a b → H.Walk a.1 b.1)
    (hpickThread : ∀ {a b : {v : V // v ∈ deg3Set H}} (hadj : M.Adj a b),
      IsThread H (deg3Set H : Set V) (pickThread hadj))
    {a b : {v : V // v ∈ deg3Set H}} (Q : M.Walk a b) (hQ : Q.IsPath) :
    ∃ P : H.Walk a.1 b.1, P.IsPath ∧ Q.length ≤ P.length ∧
      (∀ w ∈ P.support, w ∈ deg3Set H → ∃ x : {v : V // v ∈ deg3Set H}, x ∈ Q.support ∧ x.1 = w) ∧
      (∀ w ∈ P.support, w ∉ deg3Set H →
        ∃ (x y : {v : V // v ∈ deg3Set H}) (hxy : M.Adj x y),
          s(x, y) ∈ Q.edges ∧ w ∈ (pickThread hxy).support) := by
  induction Q with
  | @nil u =>
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, le_rfl, ?_, ?_⟩
    · intro w hw _
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      exact ⟨u, by simp, hw.symm⟩
    · intro w hw hwU
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      exact absurd (hw ▸ u.2) hwU
  | @cons a b c hab Q' ih =>
    have ha_not_Q' : a ∉ Q'.support := by
      have hnd := hQ.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    obtain ⟨P', hP'_path, hP'_len, hP'_U, hP'_int⟩ := ih hQ.of_cons
    let T : H.Walk a.1 b.1 := pickThread hab
    have hT : IsThread H (deg3Set H : Set V) T := hpickThread hab
    have hdisj : T.support.Disjoint P'.support.tail := by
      intro w hwT hwP't
      have hwP' : w ∈ P'.support := List.mem_of_mem_tail hwP't
      by_cases hwU : w ∈ deg3Set H
      · rcases hT.2.2.2.2 w hwT hwU with rfl | rfl
        · obtain ⟨x, hxQ', hxw⟩ := hP'_U a.1 hwP' hwU
          exact ha_not_Q' ((Subtype.ext hxw : x = a) ▸ hxQ')
        · have hnd := hP'_path.support_nodup
          rw [← SimpleGraph.Walk.cons_tail_support P', List.nodup_cons] at hnd
          exact hnd.1 hwP't
      · obtain ⟨x, y, hxy, hxy_edges, hw_xy⟩ := hP'_int w hwP' hwU
        have heq := isThread_inter_internal H hH hT (hpickThread hxy) hwT hw_xy hwU
        rcases heq with ⟨hax, _⟩ | ⟨hay, _⟩
        · exact ha_not_Q' ((Subtype.ext hax.symm : x = a) ▸ Q'.fst_mem_support_of_mem_edges hxy_edges)
        · exact ha_not_Q' ((Subtype.ext hay.symm : y = a) ▸ Q'.snd_mem_support_of_mem_edges hxy_edges)
    let P : H.Walk a.1 c.1 := T.append P'
    have hP_path : P.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      exact ⟨hT.1.support_nodup, hP'_path.support_nodup.tail,
        fun x hx y hy hxy => hdisj (hxy ▸ hx) hy⟩
    refine ⟨P, hP_path, ?_, ?_, ?_⟩
    · simp only [P, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      have := hT.2.1
      omega
    · intro w hw hwU
      simp only [P, SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hwT | hwP'
      · rcases hT.2.2.2.2 w hwT hwU with rfl | rfl
        · exact ⟨a, by simp, rfl⟩
        · exact ⟨b, by simp, rfl⟩
      · obtain ⟨x, hxQ', hxw⟩ := hP'_U w hwP' hwU
        exact ⟨x, List.mem_cons_of_mem _ hxQ', hxw⟩
    · intro w hw hwU
      simp only [P, SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hwT | hwP'
      · exact ⟨a, b, hab, by simp, hwT⟩
      · obtain ⟨x, y, hxy, hxy_edges, hw_xy⟩ := hP'_int w hwP' hwU
        exact ⟨x, y, hxy, List.mem_cons_of_mem _ hxy_edges, hw_xy⟩

/-- The contracted simple graph on `deg3Set H` whose edges are `U`-threads. -/
def threadGraph {V : Type} [Fintype V] (H : SimpleGraph V) :
    SimpleGraph {v : V // v ∈ deg3Set H} where
  Adj a b := a ≠ b ∧ ∃ p : H.Walk a.1 b.1, IsThread H (deg3Set H : Set V) p
  symm := ⟨fun a b ⟨hne, p, hp⟩ => by
    refine ⟨hne.symm, p.reverse, hp.1.reverse, by simpa using hp.2.1, hp.2.2.2.1, hp.2.2.1, ?_⟩
    intro w hw hwU
    have hwp : w ∈ p.support := by simpa [SimpleGraph.Walk.support_reverse] using hw
    exact (hp.2.2.2.2 w hwp hwU).symm⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma threadGraph_min_deg_three {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    (hloop : ¬ ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ (c.support.toFinset ∩ deg3Set H).card ≤ 2)
    (a : {v : V // v ∈ deg3Set H}) : 3 ≤ deg (threadGraph H) a := by
  have hthread : ∀ x ∈ nbrs H a.1,
      ∃ (v : V) (p : H.Walk a.1 v), IsThread H (deg3Set H : Set V) p ∧ p.snd = x := by
    intro x hx
    rw [mem_nbrs] at hx
    rcases exists_thread_or_loop H hH a.2 hx with ⟨c, hc, hcard⟩ | hres
    · exact absurd ⟨a.1, c, hc, le_trans hcard (by norm_num)⟩ hloop
    · exact hres
  have ha3 : (nbrs H a.1).card = 3 := (Finset.mem_filter.mp a.2).2
  choose target thread hthread_ok hthread_snd using fun (x : nbrs H a.1) => hthread x.1 x.2
  let f : nbrs H a.1 → {v : V // v ∈ deg3Set H} := fun x => ⟨target x, (hthread_ok x).2.2.2.1⟩
  have hf_adj : ∀ x : nbrs H a.1, (threadGraph H).Adj a (f x) := fun x =>
    ⟨fun heq => ne_of_isPath_length_pos (hthread_ok x).1 (hthread_ok x).2.1 (congrArg Subtype.val heq),
      thread x, hthread_ok x⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hfeq
    by_contra hne_x
    have ht_eq : target x₁ = target x₂ := congrArg Subtype.val hfeq
    let p₁ : H.Walk a.1 (target x₁) := thread x₁
    let p₂ : H.Walk a.1 (target x₁) := (thread x₂).copy rfl ht_eq.symm
    have hp₁ : IsThread H (deg3Set H : Set V) p₁ := hthread_ok x₁
    have hp₂ : IsThread H (deg3Set H : Set V) p₂ := by
      obtain ⟨hp2, hl2, hu2, hv2, hint2⟩ := hthread_ok x₂
      refine ⟨?_, by simpa [p₂] using hl2, hu2, ht_eq ▸ hv2, fun w hw hwU => ?_⟩
      · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
        exact hp2.support_nodup
      · have hw' : w ∈ (thread x₂).support := by
          simpa [p₂, SimpleGraph.Walk.support_copy] using hw
        rcases hint2 w hw' hwU with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ht_eq.symm
    have hsnd_ne : p₁.snd ≠ p₂.snd := by
      rw [hthread_snd x₁, walk_snd_copy, hthread_snd x₂]
      exact fun h => hne_x (Subtype.ext h)
    obtain ⟨cyc, hcyc, hcard2⟩ := parallel_threads_cycle H hH p₁ p₂ hp₁ hp₂ hsnd_ne
    exact hloop ⟨a.1, cyc, hcyc, hcard2⟩
  have hsub : Finset.univ.image f ⊆ nbrs (threadGraph H) a := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨x, _, rfl⟩ := hb
    exact mem_nbrs.mpr (hf_adj x)
  have hcard_img : (Finset.univ.image f).card = 3 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, ha3]
  exact hcard_img ▸ Finset.card_le_card hsub

/-- Short-`U`-cycle lemma: every `{0, 2, 3}`-graph with nonempty degree-3 set `U` contains a
cycle meeting `U` in at most `2 * Nat.log 2 U.card + 2` vertices. -/
lemma short_U_cycle {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    (hU : (deg3Set H).Nonempty) :
    ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧
      (c.support.toFinset ∩ deg3Set H).card ≤ 2 * Nat.log 2 (deg3Set H).card + 2 := by
  by_cases hloop : ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ (c.support.toFinset ∩ deg3Set H).card ≤ 2
  · obtain ⟨u, c, hc, hcard⟩ := hloop
    exact ⟨u, c, hc, le_trans hcard (by omega)⟩
  let U := {v : V // v ∈ deg3Set H}
  have : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  let M : SimpleGraph U := threadGraph H
  have hMdeg : ∀ a : U, 3 ≤ deg M a := threadGraph_min_deg_three H hH hloop
  obtain ⟨u₀, D, hD_cyc, hD_len⟩ := moore_girth_bound M hMdeg
  have hcard_U : Fintype.card U = (deg3Set H).card := Fintype.card_coe (deg3Set H)
  rw [hcard_U] at hD_len
  let pickThread : ∀ {a b : U}, M.Adj a b → H.Walk a.1 b.1 := fun {_ _} hadj => hadj.2.choose
  have hpickThread : ∀ {a b : U} (hadj : M.Adj a b),
      IsThread H (deg3Set H : Set V) (pickThread hadj) := fun {_ _} hadj => hadj.2.choose_spec
  cases D with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hD_cyc.not_nil
  | @cons _ u₁ _ h01 D_tail =>
    have hD_tail_path : D_tail.IsPath := SimpleGraph.Walk.IsPath.mk' hD_cyc.support_nodup
    have hD_tail_len : 2 ≤ D_tail.length := by
      have h3 := hD_cyc.three_le_length
      rw [SimpleGraph.Walk.length_cons] at h3
      omega
    let P₁ : H.Walk u₀.1 u₁.1 := pickThread h01
    have hP₁ : IsThread H (deg3Set H : Set V) P₁ := hpickThread h01
    obtain ⟨P₂, hP₂_path, hP₂_len, hP₂_U, hP₂_int⟩ :=
      lift_thread_path H hH M pickThread hpickThread D_tail hD_tail_path
    have hdisj_tail : P₁.support.tail.Disjoint P₂.support.tail := by
      intro w hw1 hw2
      have hwP₁ : w ∈ P₁.support := List.mem_of_mem_tail hw1
      have hwP₂ : w ∈ P₂.support := List.mem_of_mem_tail hw2
      by_cases hwU : w ∈ deg3Set H
      · rcases hP₁.2.2.2.2 w hwP₁ hwU with rfl | rfl
        · have hnd := hP₁.1.support_nodup
          rw [← SimpleGraph.Walk.cons_tail_support P₁, List.nodup_cons] at hnd
          exact hnd.1 hw1
        · have hnd := hP₂_path.support_nodup
          rw [← SimpleGraph.Walk.cons_tail_support P₂, List.nodup_cons] at hnd
          exact hnd.1 hw2
      · obtain ⟨x, y, hxy, hxy_edges, hw_xy⟩ := hP₂_int w hwP₂ hwU
        have heq := isThread_inter_internal H hH hP₁ (hpickThread hxy) hwP₁ hw_xy hwU
        have hsym : s(u₀, u₁) = s(x, y) := by
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
        have hnd_e := hD_cyc.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd_e
        exact hnd_e.1 (hsym ▸ hxy_edges)
    let C : H.Walk u₀.1 u₀.1 := P₁.append P₂
    have hC_cyc : C.IsCycle :=
      hP₁.1.isCycle_append hP₂_path hdisj_tail (Or.inr (by omega))
    refine ⟨u₀.1, C, hC_cyc, ?_⟩
    have hsub : C.support.toFinset ∩ deg3Set H ⊆
        (SimpleGraph.Walk.cons h01 D_tail).support.tail.toFinset.image Subtype.val := by
      intro w hw
      rw [Finset.mem_inter, List.mem_toFinset] at hw
      rw [Finset.mem_image]
      simp only [C, SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw.1 with hw1 | hw2
      · rcases hP₁.2.2.2.2 w hw1 hw.2 with rfl | rfl
        · refine ⟨u₀, ?_, rfl⟩
          rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.tail_cons]
          exact D_tail.end_mem_support
        · refine ⟨u₁, ?_, rfl⟩
          rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.tail_cons]
          exact D_tail.start_mem_support
      · obtain ⟨x, hxD, hxw⟩ := hP₂_U w hw2 hw.2
        refine ⟨x, ?_, hxw⟩
        rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.tail_cons]
        exact hxD
    have hcard1 : (C.support.toFinset ∩ deg3Set H).card ≤
        (SimpleGraph.Walk.cons h01 D_tail).support.tail.toFinset.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcard2 : (SimpleGraph.Walk.cons h01 D_tail).support.tail.toFinset.card ≤
        (SimpleGraph.Walk.cons h01 D_tail).length := by
      have h1 := List.toFinset_card_le (SimpleGraph.Walk.cons h01 D_tail).support.tail
      rw [List.length_tail, SimpleGraph.Walk.length_support] at h1
      omega
    exact le_trans (le_trans hcard1 hcard2) hD_len

/-! ### Section 5: 2-core potential and disjoint cycles in `{0, 2, 3}`-graphs -/

/-- Per-vertex potential contribution `deg(v) - 2` for non-isolated vertices (`0` if isolated). -/
def degContrib (d : ℕ) : ℤ := if d = 0 then 0 else (d : ℤ) - 2

/-- Integer potential `∑_{deg(v) ≠ 0} (deg(v) - 2)`. -/
def potential {V : Type} [Fintype V] (F : SimpleGraph V) : ℤ :=
  ∑ v : V, degContrib (deg F v)

lemma potential_eq_deg3Set {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H) :
    potential H = ((deg3Set H).card : ℤ) := by
  unfold potential deg3Set
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rcases hH v with h0 | h2 | h3
  · simp [degContrib, h0]
  · simp [degContrib, h2]
  · simp [degContrib, h3]

lemma degContrib_prune_step {dw : ℕ} (hdw : 1 ≤ dw) :
    (0 : ℤ) ≤ (degContrib 0 - degContrib 1) + (degContrib (dw - 1) - degContrib dw) := by
  unfold degContrib
  rcases eq_or_ne dw 1 with rfl | hne
  · norm_num
  · have h1 : dw - 1 ≠ 0 := by omega
    have h2 : dw ≠ 0 := by omega
    simp only [ite_true, ite_false, h1, h2]
    omega

lemma degContrib_drop_le {d k : ℕ} (hd : d = 0 ∨ d = 2 ∨ d = 3) (hk : k ≤ d) :
    degContrib d - degContrib (d - k) ≤ (k : ℤ) := by
  unfold degContrib
  rcases hd with rfl | rfl | rfl <;> split_ifs <;> omega

lemma prune_deg_one {V : Type} [Fintype V] (F : SimpleGraph V)
    (hmax : ∀ v : V, deg F v ≤ 3) :
    ∃ F' : SimpleGraph V, F' ≤ F ∧ IsSubcubic23 F' ∧ potential F ≤ potential F' := by
  suffices h : ∀ (k : ℕ) (G : SimpleGraph V),
      cardEdges G ≤ k → (∀ v : V, deg G v ≤ 3) →
      ∃ F' : SimpleGraph V, F' ≤ G ∧ IsSubcubic23 F' ∧ potential G ≤ potential F' by
    exact h (cardEdges F) F le_rfl hmax
  intro k
  induction k with
  | zero =>
    intro G hcard hGmax
    have hdeg0 : ∀ v : V, deg G v = 0 := by
      intro v
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      rw [mem_nbrs] at hw
      have he : s(v, w) ∈ edgesFin G := mem_edgesFin.mpr hw
      have hpos : 0 < cardEdges G := Finset.card_pos.mpr ⟨_, he⟩
      omega
    exact ⟨G, le_rfl, fun v => Or.inl (hdeg0 v), le_rfl⟩
  | succ k ih =>
    intro G hcard hGmax
    by_cases h1 : ∃ v : V, deg G v = 1
    · obtain ⟨v, hv1⟩ := h1
      have hcardv : (nbrs G v).card = 1 := hv1
      obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs G v).card)
      have hvw : G.Adj v w := mem_nbrs.mp hw_mem
      let G₁ : SimpleGraph V :=
        { Adj := fun a b => G.Adj a b ∧ s(a, b) ≠ s(v, w)
          symm := ⟨fun _ _ ⟨hab, hne⟩ => ⟨hab.symm, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun a ⟨haa, _⟩ => G.loopless.irrefl a haa⟩ }
      have hG₁_le : G₁ ≤ G := fun _ _ h => h.1
      have hG₁_max : ∀ x : V, deg G₁ x ≤ 3 := fun x => le_trans (deg_mono hG₁_le x) (hGmax x)
      have hG₁_edges : cardEdges G₁ ≤ k := by
        have hsub : edgesFin G₁ = (edgesFin G).erase s(v, w) := by
          ext e
          rcases e with ⟨a, b⟩
          simp only [mem_edgesFin, Finset.mem_erase, SimpleGraph.mem_edgeSet, G₁]
          tauto
        have he_mem : s(v, w) ∈ edgesFin G := mem_edgesFin.mpr hvw
        have hce : cardEdges G₁ = cardEdges G - 1 := by
          unfold cardEdges
          rw [hsub, Finset.card_erase_of_mem he_mem]
        have hpos : 1 ≤ cardEdges G := Finset.card_pos.mpr ⟨_, he_mem⟩
        omega
      have hdeg_v : deg G₁ v = 0 := by
        have hsub : nbrs G₁ v = (nbrs G v).erase w := by
          ext x
          simp only [mem_nbrs, Finset.mem_erase, G₁]
          constructor
          · rintro ⟨hvx, hne⟩
            refine ⟨fun hxw => hne (by subst hxw; rfl), hvx⟩
          · rintro ⟨hxw, hvx⟩
            refine ⟨hvx, fun heq => ?_⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact hxw h
            · exact hvw.ne h
        unfold deg
        rw [hsub, Finset.card_erase_of_mem hw_mem, hcardv]
      have hdeg_w : deg G₁ w = deg G w - 1 := by
        have hv_mem_w : v ∈ nbrs G w := mem_nbrs.mpr hvw.symm
        have hsub : nbrs G₁ w = (nbrs G w).erase v := by
          ext x
          simp only [mem_nbrs, Finset.mem_erase, G₁]
          constructor
          · rintro ⟨hwx, hne⟩
            refine ⟨fun hxv => hne (by subst hxv; exact Sym2.eq_swap), hwx⟩
          · rintro ⟨hxv, hwx⟩
            refine ⟨hwx, fun heq => ?_⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact hvw.ne h.symm
            · exact hxv h
        unfold deg
        rw [hsub, Finset.card_erase_of_mem hv_mem_w]
      have hdeg_w_pos : 1 ≤ deg G w := Finset.card_pos.mpr ⟨v, mem_nbrs.mpr hvw.symm⟩
      have hdeg_other : ∀ x : V, x ≠ v → x ≠ w → deg G₁ x = deg G x := by
        intro x hxv hxw
        unfold deg
        congr 1
        ext y
        simp only [mem_nbrs, G₁]
        constructor
        · exact And.left
        · intro hxy
          refine ⟨hxy, fun heq => ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hxv h
          · exact hxw h
      have hpot : potential G ≤ potential G₁ := by
        have hdiff : potential G₁ - potential G =
            ∑ x : V, (degContrib (deg G₁ x) - degContrib (deg G x)) := by
          unfold potential
          rw [Finset.sum_sub_distrib]
        have hsum_vw :
            ∑ x : V, (degContrib (deg G₁ x) - degContrib (deg G x)) =
              (degContrib (deg G₁ v) - degContrib (deg G v)) +
              (degContrib (deg G₁ w) - degContrib (deg G w)) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({v, w} : Finset V))]
          · rw [Finset.sum_pair hvw.ne]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            rw [hdeg_other x hx.1 hx.2, sub_self]
        rw [hdeg_v, hv1, hdeg_w] at hsum_vw
        have hge0 := degContrib_prune_step hdeg_w_pos
        linarith
      obtain ⟨F', hF'le, hF'sub, hF'pot⟩ := ih G₁ hG₁_edges hG₁_max
      exact ⟨F', le_trans hF'le hG₁_le, hF'sub, le_trans hpot hF'pot⟩
    · push Not at h1
      refine ⟨G, le_rfl, fun v => ?_, le_rfl⟩
      have hm := hGmax v
      have hne1 := h1 v
      omega

lemma cycle_deg_in_ge_two {V : Type} [Fintype V] (H : SimpleGraph V)
    {u₀ : V} (c : H.Walk u₀ u₀) (hc : c.IsCycle) {v : V} (hv : v ∈ c.support.toFinset) :
    2 ≤ (nbrs H v ∩ c.support.toFinset).card := by
  have hv_supp : v ∈ c.support := List.mem_toFinset.mp hv
  let c' : H.Walk v v := c.rotate v hv_supp
  have hc' : c'.IsCycle := hc.rotate hv_supp
  have hnn : ¬ c'.Nil := hc'.not_nil
  have h1 : c'.snd ∈ nbrs H v ∩ c.support.toFinset := by
    rw [Finset.mem_inter, mem_nbrs]
    refine ⟨c'.adj_snd hnn, List.mem_toFinset.mpr ?_⟩
    exact (SimpleGraph.Walk.mem_support_rotate_iff c v hv_supp).mp (walk_snd_mem_support c')
  have h2 : c'.penultimate ∈ nbrs H v ∩ c.support.toFinset := by
    rw [Finset.mem_inter, mem_nbrs]
    refine ⟨(c'.adj_penultimate hnn).symm, List.mem_toFinset.mpr ?_⟩
    exact (SimpleGraph.Walk.mem_support_rotate_iff c v hv_supp).mp
      (SimpleGraph.Walk.getVert_mem_support c' _)
  have hsub : ({c'.snd, c'.penultimate} : Finset V) ⊆ nbrs H v ∩ c.support.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hcard : ({c'.snd, c'.penultimate} : Finset V).card = 2 :=
    Finset.card_pair hc'.snd_ne_penultimate
  exact hcard ▸ Finset.card_le_card hsub

lemma delete_cycle_2core {V : Type} [Fintype V] (H : SimpleGraph V) (hH : IsSubcubic23 H)
    {u₀ : V} (c : H.Walk u₀ u₀) (hc : c.IsCycle) :
    ∃ H' : SimpleGraph V, H' ≤ H ∧ IsSubcubic23 H' ∧
      (∀ v ∈ c.support, deg H' v = 0) ∧
      (deg3Set H).card ≤ (deg3Set H').card + 2 * (c.support.toFinset ∩ deg3Set H).card := by
  let Cset : Finset V := c.support.toFinset
  let H₁ : SimpleGraph V :=
    { Adj := fun a b => H.Adj a b ∧ a ∉ Cset ∧ b ∉ Cset
      symm := ⟨fun _ _ ⟨hab, ha, hb⟩ => ⟨hab.symm, hb, ha⟩⟩
      loopless := ⟨fun a ⟨haa, _⟩ => H.loopless.irrefl a haa⟩ }
  have hH₁_le : H₁ ≤ H := fun _ _ h => h.1
  have hH₁_max : ∀ v : V, deg H₁ v ≤ 3 := fun v => by
    have h1 := deg_mono hH₁_le v
    rcases hH v with h0 | h2 | h3 <;> omega
  have hH₁_zero : ∀ v ∈ Cset, deg H₁ v = 0 := by
    intro v hv
    unfold deg
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_nbrs] at hw
    exact hw.2.1 hv
  have hboundary : ∑ v ∈ Csetᶜ, (nbrs H v ∩ Cset).card ≤ (Cset ∩ deg3Set H).card := by
    have hdouble :
        ∑ v ∈ Csetᶜ, (nbrs H v ∩ Cset).card =
          ∑ u ∈ Cset, (nbrs H u ∩ Csetᶜ).card := by
      have hL : ∀ v ∈ Csetᶜ, (nbrs H v ∩ Cset).card =
          ∑ u ∈ Cset, if H.Adj v u then 1 else 0 := by
        intro v _
        rw [← Finset.card_filter]
        congr 1; ext u
        simp [Finset.mem_inter, mem_nbrs, and_comm]
      have hR : ∀ u ∈ Cset, (nbrs H u ∩ Csetᶜ).card =
          ∑ v ∈ Csetᶜ, if H.Adj v u then 1 else 0 := by
        intro u _
        rw [← Finset.card_filter]
        congr 1; ext v
        simp [Finset.mem_inter, mem_nbrs, SimpleGraph.adj_comm, and_comm]
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    rw [hdouble]
    have hpt : ∀ u ∈ Cset, (nbrs H u ∩ Csetᶜ).card ≤ if u ∈ deg3Set H then 1 else 0 := by
      intro u hu
      have hpart : (nbrs H u ∩ Cset).card + (nbrs H u ∩ Csetᶜ).card = deg H u := by
        have hdisj : Disjoint (nbrs H u ∩ Cset) (nbrs H u ∩ Csetᶜ) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_inter] at hx1 hx2
          rw [Finset.mem_compl] at hx2
          exact hx2.2 hx1.2
        rw [← Finset.card_union_of_disjoint hdisj]
        unfold deg
        congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      have hge2 : 2 ≤ (nbrs H u ∩ Cset).card := cycle_deg_in_ge_two H c hc hu
      rcases hH u with h0 | h2 | h3
      · omega
      · have hnot : u ∉ deg3Set H := fun h => by have := (Finset.mem_filter.mp h).2; omega
        rw [if_neg hnot]
        omega
      · have hmem : u ∈ deg3Set H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
        rw [if_pos hmem]
        omega
    calc ∑ u ∈ Cset, (nbrs H u ∩ Csetᶜ).card
        ≤ ∑ u ∈ Cset, (if u ∈ deg3Set H then 1 else 0) := Finset.sum_le_sum hpt
      _ = (Cset ∩ deg3Set H).card := by
        rw [← Finset.card_filter]
        rfl
  have hpot_drop : potential H - potential H₁ ≤ 2 * ((Cset ∩ deg3Set H).card : ℤ) := by
    let f : V → ℤ := fun v => degContrib (deg H v) - degContrib (deg H₁ v)
    have hsplit : potential H - potential H₁ = (∑ v ∈ Cset, f v) + (∑ v ∈ Csetᶜ, f v) := by
      have hsub : potential H - potential H₁ = ∑ v : V, f v := by
        unfold potential
        rw [Finset.sum_sub_distrib]
      rw [hsub]
      exact (Finset.sum_add_sum_compl Cset f).symm
    rw [hsplit]
    have hpart1 : ∑ v ∈ Cset, f v = ((Cset ∩ deg3Set H).card : ℤ) := by
      have hcard : ((Cset ∩ deg3Set H).card : ℤ) =
          ∑ v ∈ Cset, (if v ∈ deg3Set H then (1 : ℤ) else 0) := by
        have h1 : (Cset ∩ deg3Set H).card = ∑ v ∈ Cset, (if v ∈ deg3Set H then 1 else 0) := by
          rw [← Finset.card_filter]
          rfl
        rw [h1, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
      rw [hcard]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      dsimp only [f]
      rw [hH₁_zero v hv]
      rcases hH v with h0 | h2 | h3
      · have hnot : v ∉ deg3Set H := fun h => by have := (Finset.mem_filter.mp h).2; omega
        simp [degContrib, h0, hnot]
      · have hnot : v ∉ deg3Set H := fun h => by have := (Finset.mem_filter.mp h).2; omega
        simp [degContrib, h2, hnot]
      · have hmem : v ∈ deg3Set H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
        simp [degContrib, h3, hmem]
    have hpart2 : ∑ v ∈ Csetᶜ, f v ≤ ((Cset ∩ deg3Set H).card : ℤ) := by
      have hpt : ∀ v ∈ Csetᶜ, f v ≤ ((nbrs H v ∩ Cset).card : ℤ) := by
        intro v hv
        rw [Finset.mem_compl] at hv
        have hdeg_split : deg H₁ v + (nbrs H v ∩ Cset).card = deg H v := by
          have h1 : nbrs H₁ v = nbrs H v ∩ Csetᶜ := by
            ext w
            simp [H₁, mem_nbrs, Finset.mem_inter, Finset.mem_compl, hv]
          have hdisj : Disjoint (nbrs H v ∩ Csetᶜ) (nbrs H v ∩ Cset) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [Finset.mem_inter, Finset.mem_compl] at hx1
            rw [Finset.mem_inter] at hx2
            exact hx1.2 hx2.2
          unfold deg
          rw [h1, ← Finset.card_union_of_disjoint hdisj]
          congr 1; ext w
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          tauto
        have hH₁_eq : deg H₁ v = deg H v - (nbrs H v ∩ Cset).card := by omega
        dsimp only [f]
        rw [hH₁_eq]
        exact degContrib_drop_le (hH v) (by omega)
      calc ∑ v ∈ Csetᶜ, f v
          ≤ ∑ v ∈ Csetᶜ, ((nbrs H v ∩ Cset).card : ℤ) := Finset.sum_le_sum hpt
        _ = ((∑ v ∈ Csetᶜ, (nbrs H v ∩ Cset).card : ℕ) : ℤ) := by push_cast; rfl
        _ ≤ ((Cset ∩ deg3Set H).card : ℤ) := by exact_mod_cast hboundary
    linarith
  obtain ⟨H', hH'le, hH'sub, hH'pot⟩ := prune_deg_one H₁ hH₁_max
  refine ⟨H', le_trans hH'le hH₁_le, hH'sub, ?_, ?_⟩
  · intro v hv
    have h0 : deg H₁ v = 0 := hH₁_zero v (List.mem_toFinset.mpr hv)
    have hle := deg_mono hH'le v
    omega
  · change (deg3Set H).card ≤ (deg3Set H').card + 2 * (Cset ∩ deg3Set H).card
    have hpH := potential_eq_deg3Set H hH
    have hpH' := potential_eq_deg3Set H' hH'sub
    omega

/-- Any `{0, 2, 3}`-graph with at least `epBound r` degree-3 vertices contains `r` pairwise
vertex-disjoint cycles. -/
lemma disjoint_cycles_of_subcubic23 {V : Type} [Fintype V] :
    ∀ (r : ℕ) (H : SimpleGraph V), IsSubcubic23 H → epBound r ≤ (deg3Set H).card →
      ∃ (v : Fin r → V) (c : ∀ i, H.Walk (v i) (v i)),
        (∀ i, (c i).IsCycle) ∧
        (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) := by
  intro r
  induction r with
  | zero =>
    intro H _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro H hH hcard
    by_cases hr0 : r = 0
    · subst hr0
      have hU : (deg3Set H).Nonempty := Finset.card_pos.mp (by dsimp [epBound] at hcard; omega)
      obtain ⟨u, c, hc, _⟩ := short_U_cycle H hH hU
      refine ⟨fun _ => u, fun _ => c, fun _ => hc, fun i j hij => ?_⟩
      exact absurd (Fin.ext (by omega)) hij
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hU : (deg3Set H).Nonempty := Finset.card_pos.mp (by
        have : 1 ≤ epBound (r + 1) := by
          dsimp [epBound]
          have : 1 ≤ Nat.log 2 (r + 1 + 1) + 1 := Nat.succ_pos _
          nlinarith
        omega)
      obtain ⟨u, c, hc, hc_card⟩ := short_U_cycle H hH hU
      obtain ⟨H', hH'le, hH'sub, hH'zero, hH'card⟩ := delete_cycle_2core H hH c hc
      have hstep := epBound_step hr1 hcard
      have hcard' : epBound r ≤ (deg3Set H').card := by omega
      obtain ⟨v', c', hc', hdisj'⟩ := ih H' hH'sub hcard'
      let liftC : ∀ i : Fin r, H.Walk (v' i) (v' i) := fun i => (c' i).mapLe hH'le
      have hlift_cyc : ∀ i : Fin r, (liftC i).IsCycle := fun i => (hc' i).mapLe hH'le
      have hlift_supp : ∀ i : Fin r, (liftC i).support = (c' i).support := fun i =>
        support_mapLe_eq hH'le (c' i)
      have hdisj_c : ∀ (i : Fin r) (x : V), x ∈ (c' i).support → x ∉ c.support := by
        intro i x hxi hxc
        have h0 := hH'zero x hxc
        let ci' := (c' i).rotate x hxi
        have hci' : ci'.IsCycle := (hc' i).rotate hxi
        have hadj : H'.Adj x ci'.snd := ci'.adj_snd hci'.not_nil
        have hpos : 0 < deg H' x := Finset.card_pos.mpr ⟨ci'.snd, mem_nbrs.mpr hadj⟩
        omega
      let allV : Fin (r + 1) → V := Fin.cons u v'
      let allC : ∀ i : Fin (r + 1), H.Walk (allV i) (allV i) := Fin.cases c liftC
      have hallC0 : (allC 0).support = c.support := rfl
      have hallCs : ∀ k : Fin r, (allC k.succ).support = (c' k).support := fun k => hlift_supp k
      refine ⟨allV, allC, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hc
        · exact hlift_cyc
      · intro i j
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · intro hij
            exact absurd rfl hij
          · intro j' _ x hxi hxj
            rw [hallC0] at hxi
            rw [hallCs j'] at hxj
            exact hdisj_c j' x hxj hxi
        · intro i'
          refine Fin.cases ?_ ?_ j
          · intro _ x hxi hxj
            rw [hallCs i'] at hxi
            rw [hallC0] at hxj
            exact hdisj_c i' x hxi hxj
          · intro j' hij x hxi hxj
            rw [hallCs i'] at hxi
            rw [hallCs j'] at hxj
            have hij' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
            exact hdisj' i' j' hij' x hxi hxj

/-! ### Section 6: Maximal `{0, 2, 3}`-subgraph and the Erdős–Pósa FVS theorem -/

/-- Simple graph formed by the edges of a walk `p`. -/
def walkGraph {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ p.edges}

lemma walkGraph_le {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkGraph p ≤ G := by
  intro a b hab
  rw [walkGraph, SimpleGraph.fromEdgeSet_adj] at hab
  exact p.adj_of_mem_edges hab.1

lemma walkGraph_deg_of_isPath {V : Type} [Fintype V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hpl : 1 ≤ p.length) (x : V) :
    deg (walkGraph p) x =
      if x = u ∨ x = v then 1 else if x ∈ p.support then 2 else 0 := by
  induction p generalizing x with
  | nil => simp at hpl
  | @cons a b c hab q ih =>
    have ha_not_q : a ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq_path : q.IsPath := hp.of_cons
    cases q with
    | nil =>
      have hnbr : ∀ y : V, nbrs (walkGraph (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)) y =
          if y = a then {b} else if y = b then {a} else ∅ := by
        intro y
        ext z
        simp only [mem_nbrs, walkGraph, SimpleGraph.fromEdgeSet_adj,
          SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton,
          Set.mem_ofPred_eq]
        split_ifs with hya hyb
        · subst y
          simp only [Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨(⟨_, rfl⟩ | ⟨hba, _⟩), _⟩
            · rfl
            · exact absurd hba hab.ne
          · rintro rfl
            exact ⟨Or.inl ⟨trivial, rfl⟩, hab.ne⟩
        · subst y
          simp only [Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨(⟨hba, _⟩ | ⟨_, rfl⟩), _⟩
            · exact absurd hba hab.ne.symm
            · rfl
          · rintro rfl
            exact ⟨Or.inr ⟨trivial, rfl⟩, hab.ne.symm⟩
        · simp only [Finset.notMem_empty, iff_false, Sym2.eq_iff]
          rintro ⟨(⟨hy1, _⟩ | ⟨hy2, _⟩), _⟩
          · exact hya hy1
          · exact hyb hy2
      unfold deg
      rw [hnbr x]
      by_cases hxa : x = a
      · subst x; simp [hab.ne]
      · by_cases hxb : x = b
        · subst x; simp [hab.ne.symm]
        · simp [hxa, hxb]
    | @cons _ d _ hbd q' =>
      set q₁ := SimpleGraph.Walk.cons hbd q'
      have hq₁_len : 1 ≤ q₁.length := by simp [q₁]
      have ha_ne_c : a ≠ c := fun h => ha_not_q (h ▸ q₁.end_mem_support)
      have hb_ne_c : b ≠ c := by
        intro hbc
        have hnd := hq_path.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hbc ▸ q'.end_mem_support)
      have hdeg_step : ∀ y : V,
          nbrs (walkGraph (SimpleGraph.Walk.cons hab q₁)) y =
            if y = a then {b}
            else if y = b then insert a (nbrs (walkGraph q₁) b)
            else nbrs (walkGraph q₁) y := by
        intro y
        ext z
        simp only [mem_nbrs, walkGraph, SimpleGraph.fromEdgeSet_adj,
          SimpleGraph.Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq]
        split_ifs with hya hyb
        · subst y
          simp only [Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨((⟨_, rfl⟩ | ⟨hba, _⟩) | heq), _⟩
            · rfl
            · exact absurd hba hab.ne
            · exact absurd (q₁.fst_mem_support_of_mem_edges heq) ha_not_q
          · rintro rfl
            exact ⟨Or.inl (Or.inl ⟨trivial, rfl⟩), hab.ne⟩
        · subst y
          simp only [Finset.mem_insert, mem_nbrs, SimpleGraph.fromEdgeSet_adj,
            Set.mem_ofPred_eq, Sym2.eq_iff]
          constructor
          · rintro ⟨((⟨hba, _⟩ | ⟨_, rfl⟩) | heq), hne⟩
            · exact absurd hba hab.ne.symm
            · exact Or.inl rfl
            · exact Or.inr ⟨heq, hne⟩
          · rintro (rfl | ⟨heq, hne⟩)
            · exact ⟨Or.inl (Or.inr ⟨trivial, rfl⟩), hab.ne.symm⟩
            · exact ⟨Or.inr heq, hne⟩
        · simp only [mem_nbrs, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.eq_iff]
          constructor
          · rintro ⟨((⟨hy1, _⟩ | ⟨hy2, _⟩) | heq), hne⟩
            · exact absurd hy1 hya
            · exact absurd hy2 hyb
            · exact ⟨heq, hne⟩
          · rintro ⟨heq, hne⟩
            exact ⟨Or.inr heq, hne⟩
      have ha_not_nbr_b : a ∉ nbrs (walkGraph q₁) b := by
        rw [mem_nbrs, walkGraph, SimpleGraph.fromEdgeSet_adj]
        rintro ⟨heq, _⟩
        exact ha_not_q (q₁.snd_mem_support_of_mem_edges heq)
      have hih := ih hq_path hq₁_len x
      unfold deg
      rw [hdeg_step x]
      by_cases hxa : x = a
      · subst x; simp [ha_ne_c]
      · by_cases hxb : x = b
        · subst x
          rw [if_neg hxa, if_pos rfl, Finset.card_insert_of_notMem ha_not_nbr_b]
          have hih_b := ih hq_path hq₁_len b
          change deg (walkGraph q₁) b + 1 = _
          rw [hih_b]
          simp [hxa, hb_ne_c]
        · rw [if_neg hxa, if_neg hxb]
          change deg (walkGraph q₁) x = _
          rw [hih]
          by_cases hxc : x = c
          · subst x; simp [ha_ne_c.symm, hb_ne_c.symm]
          · simp [hxa, hxb, hxc, SimpleGraph.Walk.support_cons]

lemma walkGraph_deg_of_isCycle {V : Type} [Fintype V] {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) (x : V) :
    deg (walkGraph c) x = if x ∈ c.support then 2 else 0 := by
  cases c with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hc.not_nil
  | @cons _ b _ hab q =>
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' hc.support_nodup
    have hq_len : 1 ≤ q.length := by
      have h3 := hc.three_le_length
      rw [SimpleGraph.Walk.length_cons] at h3
      omega
    have hab_not_q : s(u, b) ∉ q.edges := by
      have hnd := hc.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hu_in_q : u ∈ q.support := q.end_mem_support
    have hb_in_q : b ∈ q.support := q.start_mem_support
    have hnbr_step : ∀ y : V,
        nbrs (walkGraph (SimpleGraph.Walk.cons hab q)) y =
          if y = u then insert b (nbrs (walkGraph q) u)
          else if y = b then insert u (nbrs (walkGraph q) b)
          else nbrs (walkGraph q) y := by
      intro y
      ext z
      simp only [mem_nbrs, walkGraph, SimpleGraph.fromEdgeSet_adj,
        SimpleGraph.Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq]
      split_ifs with hyu hyb
      · subst y
        simp only [Finset.mem_insert, mem_nbrs, SimpleGraph.fromEdgeSet_adj,
          Set.mem_ofPred_eq, Sym2.eq_iff]
        constructor
        · rintro ⟨((⟨_, rfl⟩ | ⟨hba, _⟩) | heq), hne⟩
          · exact Or.inl rfl
          · exact absurd hba hab.ne
          · exact Or.inr ⟨heq, hne⟩
        · rintro (rfl | ⟨heq, hne⟩)
          · exact ⟨Or.inl (Or.inl ⟨trivial, rfl⟩), hab.ne⟩
          · exact ⟨Or.inr heq, hne⟩
      · subst y
        simp only [Finset.mem_insert, mem_nbrs, SimpleGraph.fromEdgeSet_adj,
          Set.mem_ofPred_eq, Sym2.eq_iff]
        constructor
        · rintro ⟨((⟨hba, _⟩ | ⟨_, rfl⟩) | heq), hne⟩
          · exact absurd hba hab.ne.symm
          · exact Or.inl rfl
          · exact Or.inr ⟨heq, hne⟩
        · rintro (rfl | ⟨heq, hne⟩)
          · exact ⟨Or.inl (Or.inr ⟨trivial, rfl⟩), hab.ne.symm⟩
          · exact ⟨Or.inr heq, hne⟩
      · simp only [mem_nbrs, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.eq_iff]
        constructor
        · rintro ⟨((⟨hy1, _⟩ | ⟨hy2, _⟩) | heq), hne⟩
          · exact absurd hy1 hyu
          · exact absurd hy2 hyb
          · exact ⟨heq, hne⟩
        · rintro ⟨heq, hne⟩
          exact ⟨Or.inr heq, hne⟩
    have hb_not_u : b ∉ nbrs (walkGraph q) u := by
      rw [mem_nbrs, walkGraph, SimpleGraph.fromEdgeSet_adj]
      rintro ⟨heq, _⟩
      exact hab_not_q heq
    have hu_not_b : u ∉ nbrs (walkGraph q) b := by
      rw [mem_nbrs, walkGraph, SimpleGraph.fromEdgeSet_adj]
      rintro ⟨heq, _⟩
      rw [Sym2.eq_swap] at heq
      exact hab_not_q heq
    have hq_deg := walkGraph_deg_of_isPath q hq_path hq_len x
    unfold deg
    rw [hnbr_step x]
    by_cases hxu : x = u
    · subst x
      rw [if_pos rfl, Finset.card_insert_of_notMem hb_not_u]
      change deg (walkGraph q) u + 1 = _
      rw [hq_deg]
      simp [hu_in_q]
    · by_cases hxb : x = b
      · subst x
        rw [if_neg hxu, if_pos rfl, Finset.card_insert_of_notMem hu_not_b]
        change deg (walkGraph q) b + 1 = _
        rw [hq_deg]
        simp [hb_in_q]
      · rw [if_neg hxu, if_neg hxb]
        change deg (walkGraph q) x = _
        rw [hq_deg]
        simp [hxu, hxb]

lemma deg_sup_of_disjoint {V : Type} [Fintype V] (H K : SimpleGraph V)
    (hdisj : ∀ a b : V, H.Adj a b → ¬ K.Adj a b) (v : V) :
    deg (H ⊔ K) v = deg H v + deg K v := by
  have h1 : nbrs (H ⊔ K) v = nbrs H v ∪ nbrs K v := by
    ext w
    simp [mem_nbrs]
  have h2 : Disjoint (nbrs H v) (nbrs K v) := by
    rw [Finset.disjoint_left]
    intro w hwH hwK
    exact hdisj v w (mem_nbrs.mp hwH) (mem_nbrs.mp hwK)
  unfold deg
  rw [h1, Finset.card_union_of_disjoint h2]

lemma cardEdges_lt_sup {V : Type} [Fintype V] (H K : SimpleGraph V)
    (hdisj : ∀ a b : V, H.Adj a b → ¬ K.Adj a b) {a b : V} (hab : K.Adj a b) :
    cardEdges H < cardEdges (H ⊔ K) := by
  unfold cardEdges
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s(a, b), mem_edgesFin.mpr (Or.inr hab), ?_⟩
    rw [mem_edgesFin]
    intro hH
    exact hdisj a b hH hab
  · intro e he
    exact mem_edgesFin.mpr (SimpleGraph.edgeSet_mono le_sup_left (mem_edgesFin.mp he))

lemma exists_max_subcubic23 {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsSubcubic23 H ∧
      ∀ H' : SimpleGraph V, H' ≤ G → IsSubcubic23 H' → cardEdges H' ≤ cardEdges H := by
  let S : Finset ℕ :=
    (Finset.range (cardEdges G + 1)).filter
      (fun k => ∃ H : SimpleGraph V, H ≤ G ∧ IsSubcubic23 H ∧ cardEdges H = k)
  have h0 : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, ⊥, bot_le, fun v => Or.inl (deg_bot v), cardEdges_bot⟩
  let kmax := S.max' ⟨0, h0⟩
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S ⟨0, h0⟩
  rw [Finset.mem_filter] at hkmax_mem
  obtain ⟨_, H, hHG, hHsub, hHcard⟩ := hkmax_mem
  refine ⟨H, hHG, hHsub, fun H' hH'G hH'sub => ?_⟩
  rw [hHcard]
  apply Finset.le_max'
  rw [Finset.mem_filter, Finset.mem_range]
  have hle := cardEdges_mono hH'G
  exact ⟨by omega, H', hH'G, hH'sub, rfl⟩

lemma exists_boundary_edge_of_walk {V : Type} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (A : Set V) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a b : V, a ∈ A ∧ b ∉ A ∧ G.Adj a b ∧ a ∈ w.support ∧ b ∈ w.support := by
  induction w with
  | nil => exact absurd hu hv
  | @cons a b c hab w' ih =>
    by_cases hb : b ∈ A
    · obtain ⟨x, y, hx, hy, hxy, hxs, hys⟩ := ih hb hv
      exact ⟨x, y, hx, hy, hxy, List.mem_cons_of_mem _ hxs, List.mem_cons_of_mem _ hys⟩
    · exact ⟨a, b, hu, hb, hab, by simp, by simp⟩

/-- **Erdős–Pósa Feedback Vertex Set Theorem**: every finite graph `G` with no `r` pairwise
vertex-disjoint cycles has a feedback vertex set `S` with `S.card ≤ epBound r + 2 * r`. -/
lemma erdos_posa_fvs {V : Type} [Fintype V] (r : ℕ) (G : SimpleGraph V)
    (hno : ¬ ∃ (v : Fin r → V) (c : ∀ i, G.Walk (v i) (v i)),
      (∀ i, (c i).IsCycle) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support)) :
    ∃ S : Finset V, (G.induce ((S : Set V)ᶜ)).IsAcyclic ∧ S.card ≤ epBound r + 2 * r := by
  obtain ⟨H, hHG, hHsub, hHmax⟩ := exists_max_subcubic23 G
  let U : Finset V := deg3Set H
  let W : Finset V := Finset.univ.filter (fun v => deg H v = 2)
  let X : Finset V := Finset.univ.filter (fun v => deg H v = 0)
  have hpart : ∀ v : V, v ∈ U ∨ v ∈ W ∨ v ∈ X := by
    intro v
    rcases hHsub v with h0 | h2 | h3
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
  have hX_no_H : ∀ v ∈ X, ∀ w : V, ¬ H.Adj v w := by
    intro v hv w hvw
    have h0 : deg H v = 0 := (Finset.mem_filter.mp hv).2
    have hpos : 0 < deg H v := Finset.card_pos.mpr ⟨w, mem_nbrs.mpr hvw⟩
    omega
  have hU_lt : U.card < epBound r := by
    by_contra hge
    push Not at hge
    obtain ⟨v, c, hc, hdisj⟩ := disjoint_cycles_of_subcubic23 r H hHsub hge
    refine hno ⟨v, fun i => (c i).mapLe hHG, fun i => (hc i).mapLe hHG, fun i j hij x hxi hxj => ?_⟩
    rw [support_mapLe_eq] at hxi hxj
    exact hdisj i j hij x hxi hxj
  have hX_acyc : (G.induce (X : Set V)).IsAcyclic := by
    intro a c hc
    let cG : G.Walk a.1 a.1 := c.map (SimpleGraph.Embedding.induce (X : Set V)).toHom
    have hcG : cG.IsCycle := hc.map Subtype.val_injective
    have hcG_supp : cG.support = c.support.map Subtype.val :=
      SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (X : Set V)).toHom c
    have hcG_sub : ∀ x ∈ cG.support, x ∈ X := by
      intro x hx
      rw [hcG_supp, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    have hdisj : ∀ u v : V, H.Adj u v → ¬ (walkGraph cG).Adj u v := by
      intro u v hHuv hKuv
      rw [walkGraph, SimpleGraph.fromEdgeSet_adj] at hKuv
      exact hX_no_H u (hcG_sub u (cG.fst_mem_support_of_mem_edges hKuv.1)) v hHuv
    have hH'_le : H ⊔ walkGraph cG ≤ G := sup_le hHG (walkGraph_le cG)
    have hH'_sub : IsSubcubic23 (H ⊔ walkGraph cG) := by
      intro v
      rw [deg_sup_of_disjoint H (walkGraph cG) hdisj v, walkGraph_deg_of_isCycle cG hcG v]
      by_cases hv : v ∈ cG.support
      · have hvX : v ∈ X := hcG_sub v hv
        have h0 : deg H v = 0 := (Finset.mem_filter.mp hvX).2
        simp [hv, h0]
      · simp only [hv, if_false, add_zero]
        exact hHsub v
    have hK_edge : (walkGraph cG).Adj a.1 cG.snd := by
      rw [walkGraph, SimpleGraph.fromEdgeSet_adj]
      have h1 := cG.adj_snd hcG.not_nil
      refine ⟨?_, h1.ne⟩
      cases h : cG with
      | nil => exact absurd (h ▸ SimpleGraph.Walk.Nil.nil) hcG.not_nil
      | cons _ _ => simp
    have hlt := cardEdges_lt_sup H (walkGraph cG) hdisj hK_edge
    have hle := hHmax (H ⊔ walkGraph cG) hH'_le hH'_sub
    omega
  have hno_ear : ∀ {x y : V} (p : G.Walk x y),
      p.IsPath → 1 ≤ p.length → x ∈ W → y ∈ W →
      (∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ X) →
      (∀ a b : V, H.Adj a b → ¬ (walkGraph p).Adj a b) → False := by
    intro x y p hp hpl hxW hyW hint hdisj
    have hH'_le : H ⊔ walkGraph p ≤ G := sup_le hHG (walkGraph_le p)
    have hH'_sub : IsSubcubic23 (H ⊔ walkGraph p) := by
      intro v
      rw [deg_sup_of_disjoint H (walkGraph p) hdisj v, walkGraph_deg_of_isPath p hp hpl v]
      by_cases hxy : v = x ∨ v = y
      · rw [if_pos hxy]
        have h2 : deg H v = 2 := by
          rcases hxy with rfl | rfl
          · exact (Finset.mem_filter.mp hxW).2
          · exact (Finset.mem_filter.mp hyW).2
        rw [h2]
        exact Or.inr (Or.inr rfl)
      · rw [if_neg hxy]
        by_cases hvp : v ∈ p.support
        · rw [if_pos hvp]
          push Not at hxy
          have hvX : v ∈ X := hint v hvp hxy.1 hxy.2
          have h0 : deg H v = 0 := (Finset.mem_filter.mp hvX).2
          rw [h0]
          exact Or.inr (Or.inl rfl)
        · rw [if_neg hvp, add_zero]
          exact hHsub v
    have hK_edge : (walkGraph p).Adj x p.snd := by
      rw [walkGraph, SimpleGraph.fromEdgeSet_adj]
      have hnn := walk_not_nil_of_one_le_length hpl
      refine ⟨?_, (p.adj_snd hnn).ne⟩
      cases p with
      | nil => simp at hpl
      | cons _ _ => simp
    have hlt := cardEdges_lt_sup H (walkGraph p) hdisj hK_edge
    have hle := hHmax (H ⊔ walkGraph p) hH'_le hH'_sub
    omega
  have hcomp_one_W : ∀ (x y : V), x ∈ W → y ∈ W →
      ∀ (a b : (X : Set V)), (G.induce (X : Set V)).Reachable a b →
        G.Adj x a.1 → G.Adj y b.1 → x = y := by
    intro x y hxW hyW a b hreach hxa hyb
    by_contra hxy
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    let qG : G.Walk a.1 b.1 := q.map (SimpleGraph.Embedding.induce (X : Set V)).toHom
    have hqG_path : qG.IsPath := hq.map Subtype.val_injective
    have hqG_supp : qG.support = q.support.map Subtype.val :=
      SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (X : Set V)).toHom q
    have hqG_sub : ∀ z ∈ qG.support, z ∈ X := by
      intro z hz
      rw [hqG_supp, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact w.2
    have hx_not_X : x ∉ X := fun hxX => by
      have h2 := (Finset.mem_filter.mp hxW).2
      have h0 := (Finset.mem_filter.mp hxX).2
      omega
    have hy_not_X : y ∉ X := fun hyX => by
      have h2 := (Finset.mem_filter.mp hyW).2
      have h0 := (Finset.mem_filter.mp hyX).2
      omega
    have hy_not_qG : y ∉ qG.support := fun h => hy_not_X (hqG_sub y h)
    let p₁ : G.Walk a.1 y := qG.concat hyb.symm
    have hp₁_path : p₁.IsPath := hqG_path.concat hy_not_qG hyb.symm
    have hp₁_supp : p₁.support = qG.support ++ [y] := by
      simp [p₁, SimpleGraph.Walk.support_concat]
    have hx_not_p₁ : x ∉ p₁.support := by
      rw [hp₁_supp, List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => hx_not_X (hqG_sub x h), hxy⟩
    let p : G.Walk x y := SimpleGraph.Walk.cons hxa p₁
    have hp_path : p.IsPath := hp₁_path.cons hx_not_p₁
    refine hno_ear p hp_path (by simp [p]) hxW hyW ?_ ?_
    · intro z hz hzx hzy
      rw [show p.support = x :: (qG.support ++ [y]) by rw [← hp₁_supp]; rfl] at hz
      rw [List.mem_cons, List.mem_append, List.mem_singleton] at hz
      rcases hz with rfl | hzq | rfl
      · exact absurd rfl hzx
      · exact hqG_sub z hzq
      · exact absurd rfl hzy
    · intro u v hHuv hKuv
      rw [walkGraph, SimpleGraph.fromEdgeSet_adj] at hKuv
      have he_mem : s(u, v) ∈ p.edges := hKuv.1
      have hp_edges : p.edges = s(x, a.1) :: (qG.edges ++ [s(b.1, y)]) := by
        simp [p, p₁, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat]
      rw [hp_edges, List.mem_cons, List.mem_append, List.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at he_mem
      have hX_ep : u ∈ X ∨ v ∈ X := by
        rcases he_mem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hq_e | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr a.2
        · exact Or.inl a.2
        · exact Or.inl (hqG_sub u (qG.fst_mem_support_of_mem_edges hq_e))
        · exact Or.inl b.2
        · exact Or.inr b.2
      rcases hX_ep with huX | hvX
      · exact hX_no_H u huX v hHuv
      · exact hX_no_H v hvX u hHuv.symm
  have hW_edges_H : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → H.Adj x y := by
    intro x hxW y hyW hGxy
    by_contra hnotH
    refine hno_ear hGxy.toWalk (SimpleGraph.Walk.IsPath.of_adj hGxy) (by simp) hxW hyW ?_ ?_
    · intro z hz hzx hzy
      simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact absurd rfl hzx
      · exact absurd rfl hzy
    · intro a b hHab hKab
      rw [walkGraph, SimpleGraph.fromEdgeSet_adj] at hKab
      simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_singleton, Set.mem_ofPred_eq, Sym2.eq_iff] at hKab
      rcases hKab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnotH hHab
      · exact hnotH hHab.symm
  let B : V → Set V := fun x =>
    {x} ∪ {w : V | ∃ (hw : w ∈ X) (w' : (X : Set V)),
      (G.induce (X : Set V)).Reachable ⟨w, hw⟩ w' ∧ G.Adj x w'.1}
  have hB_disj : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Disjoint (B x) (B y) := by
    intro x hxW y hyW hxy
    rw [Set.disjoint_left]
    intro v hvx hvy
    have hx_not_X : x ∉ X := fun h => by
      have h2 := (Finset.mem_filter.mp hxW).2; have h0 := (Finset.mem_filter.mp h).2; omega
    have hy_not_X : y ∉ X := fun h => by
      have h2 := (Finset.mem_filter.mp hyW).2; have h0 := (Finset.mem_filter.mp h).2; omega
    rcases hvx with rfl | ⟨hvX, a, hra, hxa⟩
    · rcases hvy with rfl | ⟨hxX, _⟩
      · exact hxy rfl
      · exact hx_not_X hxX
    · rcases hvy with rfl | ⟨_, b, hrb, hyb⟩
      · exact hy_not_X hvX
      · exact hxy (hcomp_one_W x y hxW hyW a b (hra.symm.trans hrb) hxa hyb)
  have hB_cut : ∀ x ∈ W, ∀ w ∈ B x, w ≠ x → ∀ z : V, z ∉ U → G.Adj w z → z ∈ B x := by
    intro x hxW w hwB hwx z hzU hwz
    rcases hwB with rfl | ⟨hwX, a, hra, hxa⟩
    · exact absurd rfl hwx
    · rcases hpart z with hzU' | hzW | hzX
      · exact absurd hzU' hzU
      · have hzx : z = x := hcomp_one_W z x hzW hxW ⟨w, hwX⟩ a hra hwz.symm hxa
        exact Or.inl hzx
      · have hadjX : (G.induce (X : Set V)).Adj ⟨w, hwX⟩ ⟨z, hzX⟩ := hwz
        exact Or.inr ⟨hzX, a, hadjX.reachable.symm.trans hra, hxa⟩
  let Z : Finset V := W.filter (fun x => ¬ (G.induce (B x)).IsAcyclic)
  have hZ_lt : Z.card < r := by
    by_contra hge
    push Not at hge
    let eqZ : Z ≃ Fin Z.card := Z.equivFin
    let pickZ : Fin r → V := fun i => (eqZ.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1
    have hpickZ_mem : ∀ i : Fin r, pickZ i ∈ Z := fun i =>
      (eqZ.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).2
    have hpickZ_inj : Function.Injective pickZ := fun i j hij => by
      have h1 : eqZ.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩ = eqZ.symm ⟨j.1, lt_of_lt_of_le j.2 hge⟩ :=
        Subtype.ext hij
      have h2 : (⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Fin Z.card) = ⟨j.1, lt_of_lt_of_le j.2 hge⟩ :=
        eqZ.symm.injective h1
      have h3 : i.1 = j.1 := congrArg (fun x : Fin Z.card => x.1) h2
      exact Fin.ext h3
    have hex_cyc : ∀ i : Fin r, ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∀ y ∈ c.support, y ∈ B (pickZ i) := by
      intro i
      have hnot : ¬ (G.induce (B (pickZ i))).IsAcyclic := (Finset.mem_filter.mp (hpickZ_mem i)).2
      unfold SimpleGraph.IsAcyclic at hnot
      push Not at hnot
      obtain ⟨v, c, hc⟩ := hnot
      let cG : G.Walk v.1 v.1 := c.map (SimpleGraph.Embedding.induce (B (pickZ i))).toHom
      have hcG_supp : cG.support = c.support.map Subtype.val :=
        SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (B (pickZ i))).toHom c
      refine ⟨v.1, cG, hc.map Subtype.val_injective, fun y hy => ?_⟩
      rw [hcG_supp, List.mem_map] at hy
      obtain ⟨z, _, rfl⟩ := hy
      exact z.2
    choose v c hc hsub using hex_cyc
    refine hno ⟨v, c, hc, fun i j hij y hyi hyj => ?_⟩
    have hiW : pickZ i ∈ W := (Finset.mem_filter.mp (hpickZ_mem i)).1
    have hjW : pickZ j ∈ W := (Finset.mem_filter.mp (hpickZ_mem j)).1
    exact Set.disjoint_left.mp (hB_disj _ hiW _ hjW (fun h => hij (hpickZ_inj h)))
      (hsub i y hyi) (hsub j y hyj)
  let Wcomps : Finset H.ConnectedComponent :=
    Finset.univ.filter (fun C => ∀ v : V, H.connectedComponentMk v = C → v ∈ W)
  let I : Finset V := Wcomps.image (fun C => Quot.out C)
  have hI_lt : I.card < r := by
    have hWcomps_lt : Wcomps.card < r := by
      by_contra hge
      push Not at hge
      let eqC : Wcomps ≃ Fin Wcomps.card := Wcomps.equivFin
      let pickC : Fin r → H.ConnectedComponent := fun i =>
        (eqC.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1
      have hpickC_mem : ∀ i : Fin r, pickC i ∈ Wcomps := fun i =>
        (eqC.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).2
      have hpickC_inj : Function.Injective pickC := fun i j hij => by
        have h1 : eqC.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩ = eqC.symm ⟨j.1, lt_of_lt_of_le j.2 hge⟩ :=
          Subtype.ext hij
        have h2 : (⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Fin Wcomps.card) = ⟨j.1, lt_of_lt_of_le j.2 hge⟩ :=
          eqC.symm.injective h1
        have h3 : i.1 = j.1 := congrArg (fun x : Fin Wcomps.card => x.1) h2
        exact Fin.ext h3
      have hex_cyc : ∀ i : Fin r, ∃ (v : V) (c : G.Walk v v),
          c.IsCycle ∧ ∀ y ∈ c.support, H.connectedComponentMk y = pickC i := by
        intro i
        let Ci := pickC i
        let S_i : Set V := {v : V | H.connectedComponentMk v = Ci}
        have : Nonempty S_i := ⟨⟨Quot.out Ci, Quot.out_eq Ci⟩⟩
        have hdeg2 : ∀ v : S_i, 2 ≤ deg (H.induce S_i) v := by
          intro ⟨v, hv⟩
          have hvW : v ∈ W := (Finset.mem_filter.mp (hpickC_mem i)).2 v hv
          have hv2 : deg H v = 2 := (Finset.mem_filter.mp hvW).2
          have hcard_eq : (nbrs (H.induce S_i) ⟨v, hv⟩).card = (nbrs H v).card := by
            have hbij : (nbrs (H.induce S_i) ⟨v, hv⟩).image Subtype.val = nbrs H v := by
              ext w
              simp only [Finset.mem_image, mem_nbrs, SimpleGraph.induce_adj]
              constructor
              · rintro ⟨⟨w', _⟩, hadj, rfl⟩
                exact hadj
              · intro hadj
                have hwS : w ∈ S_i := by
                  show H.connectedComponentMk w = Ci
                  rw [← hv]
                  exact SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable
                exact ⟨⟨w, hwS⟩, hadj, rfl⟩
            rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
          unfold deg
          rw [hcard_eq]
          exact hv2.ge
        have hnotacyc := exists_cycle_of_min_deg_two (H.induce S_i) hdeg2
        unfold SimpleGraph.IsAcyclic at hnotacyc
        push Not at hnotacyc
        obtain ⟨v, c, hc⟩ := hnotacyc
        let cH : H.Walk v.1 v.1 := c.map (SimpleGraph.Embedding.induce S_i).toHom
        have hcH_supp : cH.support = c.support.map Subtype.val :=
          SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce S_i).toHom c
        refine ⟨v.1, cH.mapLe hHG, (hc.map Subtype.val_injective).mapLe hHG, fun y hy => ?_⟩
        rw [support_mapLe_eq, hcH_supp, List.mem_map] at hy
        obtain ⟨z, _, rfl⟩ := hy
        exact z.2
      choose v c hc hcomp using hex_cyc
      refine hno ⟨v, c, hc, fun i j hij y hyi hyj => ?_⟩
      exact hij (hpickC_inj ((hcomp i y hyi).symm.trans (hcomp j y hyj)))
    exact lt_of_le_of_lt Finset.card_image_le hWcomps_lt
  let S : Finset V := U ∪ Z ∪ I
  refine ⟨S, ?_, ?_⟩
  · intro v₀ c hc
    let D : G.Walk v₀.1 v₀.1 := c.map (SimpleGraph.Embedding.induce ((S : Set V)ᶜ)).toHom
    have hD_cyc : D.IsCycle := hc.map Subtype.val_injective
    have hD_supp : D.support = c.support.map Subtype.val :=
      SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce ((S : Set V)ᶜ)).toHom c
    have hD_noS : ∀ y ∈ D.support, y ∉ S := by
      intro y hy
      rw [hD_supp, List.mem_map] at hy
      obtain ⟨z, _, rfl⟩ := hy
      exact z.2
    have hD_noU : ∀ y ∈ D.support, y ∉ U := fun y hy hU =>
      hD_noS y hy (Finset.mem_union_left _ (Finset.mem_union_left _ hU))
    have hD_noZ : ∀ y ∈ D.support, y ∉ Z := fun y hy hZ =>
      hD_noS y hy (Finset.mem_union_left _ (Finset.mem_union_right _ hZ))
    have hD_noI : ∀ y ∈ D.support, y ∉ I := fun y hy hI =>
      hD_noS y hy (Finset.mem_union_right _ hI)
    by_cases hexX : ∃ w ∈ D.support, w ∈ X
    · obtain ⟨w, hwD, hwX⟩ := hexX
      by_cases hexW : ∃ x ∈ W, w ∈ B x
      · obtain ⟨x, hxW, hwxB⟩ := hexW
        have hwx_ne : w ≠ x := fun h => by
          have h2 := (Finset.mem_filter.mp hxW).2
          have h0 := (Finset.mem_filter.mp (h ▸ hwX)).2
          omega
        have hD_in_Bx : ∀ y ∈ D.support, y ∈ B x := by
          intro y hyD
          by_contra hy_not
          let D' : G.Walk w w := D.rotate w hwD
          have hD'_cyc : D'.IsCycle := hD_cyc.rotate hwD
          have hyD' : y ∈ D'.support := (SimpleGraph.Walk.mem_support_rotate_iff D w hwD).mpr hyD
          have hD'_noU : ∀ z ∈ D'.support, z ∉ U := fun z hz =>
            hD_noU z ((SimpleGraph.Walk.mem_support_rotate_iff D w hwD).mp hz)
          let P₁ : G.Walk w y := D'.takeUntil y hyD'
          let P₂ : G.Walk y w := D'.dropUntil y hyD'
          have hx_in_P₁ : x ∈ P₁.support := by
            obtain ⟨a, b, ha, hb, hab, _, hbs⟩ :=
              exists_boundary_edge_of_walk P₁ (B x \ {x}) ⟨hwxB, hwx_ne⟩ (fun h => hy_not h.1)
            have hb_notU : b ∉ U := hD'_noU b (SimpleGraph.Walk.support_takeUntil_subset_support D' hyD' hbs)
            have hbB : b ∈ B x := hB_cut x hxW a ha.1 ha.2 b hb_notU hab
            have hbx : b = x := by
              by_contra hne
              exact hb ⟨hbB, hne⟩
            exact hbx ▸ hbs
          have hx_in_P₂ : x ∈ P₂.support := by
            obtain ⟨a, b, ha, hb, hab, _, hbs⟩ :=
              exists_boundary_edge_of_walk P₂.reverse (B x \ {x}) ⟨hwxB, hwx_ne⟩ (fun h => hy_not h.1)
            have hbs' : b ∈ P₂.support := by simpa [SimpleGraph.Walk.support_reverse] using hbs
            have hb_notU : b ∉ U := hD'_noU b (SimpleGraph.Walk.support_dropUntil_subset_support D' hyD' hbs')
            have hbB : b ∈ B x := hB_cut x hxW a ha.1 ha.2 b hb_notU hab
            have hbx : b = x := by
              by_contra hne
              exact hb ⟨hbB, hne⟩
            exact hbx ▸ hbs'
          have hxy : x ≠ y := fun h => hy_not (h ▸ Or.inl rfl)
          have hspec : P₁.append P₂ = D' := SimpleGraph.Walk.take_spec D' hyD'
          have hnd := hD'_cyc.support_nodup
          rw [← hspec, SimpleGraph.Walk.tail_support_append, List.nodup_append] at hnd
          have hx_P₁_tail : x ∈ P₁.support.tail := by
            rw [← SimpleGraph.Walk.cons_tail_support P₁, List.mem_cons] at hx_in_P₁
            exact hx_in_P₁.resolve_left hwx_ne.symm
          have hx_P₂_tail : x ∈ P₂.support.tail := by
            rw [← SimpleGraph.Walk.cons_tail_support P₂, List.mem_cons] at hx_in_P₂
            exact hx_in_P₂.resolve_left hxy
          exact hnd.2.2 x hx_P₁_tail x hx_P₂_tail rfl
        have hxZ : x ∈ Z := by
          rw [Finset.mem_filter]
          refine ⟨hxW, fun hacyc => ?_⟩
          let D_ind : (G.induce (B x)).Walk ⟨v₀.1, hD_in_Bx v₀.1 D.start_mem_support⟩
              ⟨v₀.1, hD_in_Bx v₀.1 D.start_mem_support⟩ :=
            D.induce (B x) hD_in_Bx
          have hcyc_ind : D_ind.IsCycle := by
            have hmap : D_ind.map (SimpleGraph.Embedding.induce (B x)).toHom = D :=
              SimpleGraph.Walk.map_induce D hD_in_Bx
            exact (hmap ▸ hD_cyc).of_map
          exact hacyc D_ind hcyc_ind
        have hD_in_X : ∀ y ∈ D.support, y ∈ X := by
          intro y hyD
          have hyB := hD_in_Bx y hyD
          have hy_ne_x : y ≠ x := fun h => hD_noZ y hyD (h ▸ hxZ)
          rcases hyB with rfl | ⟨hyX, _⟩
          · exact absurd rfl hy_ne_x
          · exact hyX
        let D_X : (G.induce (X : Set V)).Walk ⟨v₀.1, hD_in_X v₀.1 D.start_mem_support⟩
            ⟨v₀.1, hD_in_X v₀.1 D.start_mem_support⟩ :=
          D.induce (X : Set V) hD_in_X
        have hcyc_X : D_X.IsCycle := by
          have hmap : D_X.map (SimpleGraph.Embedding.induce (X : Set V)).toHom = D :=
            SimpleGraph.Walk.map_induce D hD_in_X
          exact (hmap ▸ hD_cyc).of_map
        exact hX_acyc D_X hcyc_X
      · push Not at hexW
        let K_w : Set V := {y : V | ∃ (hyX : y ∈ X), (G.induce (X : Set V)).Reachable ⟨w, hwX⟩ ⟨y, hyX⟩}
        have hD_in_K : ∀ y ∈ D.support, y ∈ K_w := by
          intro y hyD
          by_contra hy_not
          let D' : G.Walk w w := D.rotate w hwD
          have hyD' : y ∈ D'.support := (SimpleGraph.Walk.mem_support_rotate_iff D w hwD).mpr hyD
          let P₁ : G.Walk w y := D'.takeUntil y hyD'
          obtain ⟨a, b, ha, hb, hab, _, hbs⟩ :=
            exists_boundary_edge_of_walk P₁ K_w ⟨hwX, SimpleGraph.Reachable.refl _⟩ hy_not
          obtain ⟨haX, hra⟩ := ha
          have hb_notU : b ∉ U :=
            hD_noU b ((SimpleGraph.Walk.mem_support_rotate_iff D w hwD).mp
              (SimpleGraph.Walk.support_takeUntil_subset_support D' hyD' hbs))
          rcases hpart b with hbU | hbW | hbX
          · exact hb_notU hbU
          · exact hexW b hbW (Or.inr ⟨hwX, ⟨a, haX⟩, hra, hab.symm⟩)
          · have hadjX : (G.induce (X : Set V)).Adj ⟨a, haX⟩ ⟨b, hbX⟩ := hab
            exact hb ⟨hbX, hra.trans hadjX.reachable⟩
        have hD_in_X : ∀ y ∈ D.support, y ∈ X := fun y hy => (hD_in_K y hy).1
        let D_X : (G.induce (X : Set V)).Walk ⟨v₀.1, hD_in_X v₀.1 D.start_mem_support⟩
            ⟨v₀.1, hD_in_X v₀.1 D.start_mem_support⟩ :=
          D.induce (X : Set V) hD_in_X
        have hcyc_X : D_X.IsCycle := by
          have hmap : D_X.map (SimpleGraph.Embedding.induce (X : Set V)).toHom = D :=
            SimpleGraph.Walk.map_induce D hD_in_X
          exact (hmap ▸ hD_cyc).of_map
        exact hX_acyc D_X hcyc_X
    · push Not at hexX
      have hD_in_W : ∀ y ∈ D.support, y ∈ W := by
        intro y hy
        rcases hpart y with hyU | hyW | hyX
        · exact absurd hyU (hD_noU y hy)
        · exact hyW
        · exact absurd hyX (hexX y hy)
      have hD_edges_H : ∀ e ∈ D.edges, e ∈ H.edgeSet := by
        intro e he
        rcases e with ⟨a, b⟩
        have hadjG : G.Adj a b := D.adj_of_mem_edges he
        have haW : a ∈ W := hD_in_W a (D.fst_mem_support_of_mem_edges he)
        have hbW : b ∈ W := hD_in_W b (D.snd_mem_support_of_mem_edges he)
        exact hW_edges_H a haW b hbW hadjG
      let D_H : H.Walk v₀.1 v₀.1 := D.transfer H hD_edges_H
      have hDH_cyc : D_H.IsCycle := hD_cyc.transfer hD_edges_H
      have hDH_supp : D_H.support = D.support := SimpleGraph.Walk.support_transfer D hD_edges_H
      have hDH_closed : ∀ y ∈ D_H.support, ∀ z : V, H.Adj y z → z ∈ D_H.support := by
        intro y hy z hyz
        have hyW : y ∈ W := hD_in_W y (hDH_supp ▸ hy)
        have hdegy : deg H y = 2 := (Finset.mem_filter.mp hyW).2
        let Dy := D_H.rotate y hy
        have hDy : Dy.IsCycle := hDH_cyc.rotate hy
        have h1 : H.Adj y Dy.snd := Dy.adj_snd hDy.not_nil
        have h2 : H.Adj y Dy.penultimate := (Dy.adj_penultimate hDy.not_nil).symm
        have hne : Dy.snd ≠ Dy.penultimate := hDy.snd_ne_penultimate
        by_cases hz1 : z = Dy.snd
        · rw [hz1]
          exact (SimpleGraph.Walk.mem_support_rotate_iff D_H y hy).mp (walk_snd_mem_support Dy)
        · have hz2 : z = Dy.penultimate :=
            (eq_of_deg_two H hdegy h1 h2 hyz hne (Ne.symm hz1)).symm
          rw [hz2]
          exact (SimpleGraph.Walk.mem_support_rotate_iff D_H y hy).mp (SimpleGraph.Walk.getVert_mem_support Dy _)
      let C₀ : H.ConnectedComponent := H.connectedComponentMk v₀.1
      have hC₀_in_D : ∀ z : V, H.connectedComponentMk z = C₀ → z ∈ D.support := by
        intro z hz
        have hreach : H.Reachable v₀.1 z := SimpleGraph.ConnectedComponent.eq.mp hz.symm
        obtain ⟨q⟩ := hreach
        have hstay : ∀ {a b : V} (w : H.Walk a b), a ∈ D_H.support → b ∈ D_H.support := by
          intro a b w
          induction w with
          | nil => exact id
          | cons hab _ ih => intro ha; exact ih (hDH_closed _ ha _ hab)
        rw [← hDH_supp]
        exact hstay q D_H.start_mem_support
      have hC₀_mem : C₀ ∈ Wcomps := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun z hz => hD_in_W z (hC₀_in_D z hz)⟩
      have hout_in_D : Quot.out C₀ ∈ D.support := hC₀_in_D (Quot.out C₀) (Quot.out_eq C₀)
      have hout_in_I : Quot.out C₀ ∈ I := Finset.mem_image.mpr ⟨C₀, hC₀_mem, rfl⟩
      exact hD_noI (Quot.out C₀) hout_in_D hout_in_I
  · change (U ∪ Z ∪ I).card ≤ epBound r + 2 * r
    have h1 := Finset.card_union_le (U ∪ Z) I
    have h2 := Finset.card_union_le U Z
    omega

end

end OMA.H1_arxiv_2406_16647_Aux

/-! ### Main Theorem (`OMA.R_arxiv_2406_16647_R1.H1`) -/

theorem OMA.solution : OMA.R_arxiv_2406_16647_R1.H1 := by
  refine ⟨fun k => OMA.H1_arxiv_2406_16647_Aux.epBound k + 2 * k, fun G _ k => ?_⟩
  by_cases hpack : OMA.S_arxiv_2406_16647.Packs ⟨3, ⊤⟩ G k
  · exact Or.inl hpack
  · right
    have hno : ¬ ∃ (v : Fin k → Fin G.1) (c : ∀ i, G.2.Walk (v i) (v i)),
        (∀ i, (c i).IsCycle) ∧
        (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) :=
      fun hcyc => hpack (OMA.H1_arxiv_2406_16647_Aux.packs_K3_of_disjoint_cycles G k hcyc)
    obtain ⟨S, hS_acyc, hS_card⟩ :=
      OMA.H1_arxiv_2406_16647_Aux.erdos_posa_fvs k G.2 hno
    exact ⟨S, hS_card, OMA.H1_arxiv_2406_16647_Aux.covers_K3_of_fvs G S hS_acyc⟩
