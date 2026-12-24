import OMAStatements.S_arxiv_2402_17255

/-!
# Reduction of arxiv-2402.17255 (Linear bounds on treewidth in terms of excluded planar minors)

-- Credit: @dynamicwebpaige

Builds reusable treewidth and excluded-minor foundations:
* `HasTreewidthLE_mono`: monotonicity in the treewidth bound.
* `HasTreewidthLE_card_sub_one` / `HasTreewidthLE_fin`: trivial single-bag bound `m - 1`.
* `HasTreewidthLE_of_isAcyclic`: every forest has treewidth at most `1`.
* `HasTreewidthLE_of_induce_compl` / `HasTreewidthLE_of_fvs`: adding a feedback vertex set `S`
  yields treewidth at most `S.card + 1`.
* `isMinor_cycUnion_three_iff`: `cycUnion r (fun _ => 3)` is a minor of `G` iff `G` contains `r`
  pairwise vertex-disjoint cycles.

Splits `OMA.S_arxiv_2402_17255.main` into two hypotheses (combined with `C = max C₁ C₂`):
* `H1`: the all-triangles case (`∀ i, ℓ i = 3`, Erdős–Pósa regime) for all `r ≥ 2`.
* `H2`: the remaining case where at least one cycle has length `≥ 4`.
-/

namespace OMA.R_arxiv_2402_17255_R1

open OMA.S_arxiv_2402_17255

/-- Monotonicity of `HasTreewidthLE` in the width bound. -/
lemma HasTreewidthLE_mono {W : Type} {G : SimpleGraph W} {k k' : ℕ}
    (hkk' : k ≤ k') (h : HasTreewidthLE G k) : HasTreewidthLE G k' := by
  obtain ⟨ι, T, bag, hT, hcov, hedge, hconn, hcard⟩ := h
  exact ⟨ι, T, bag, hT, hcov, hedge, hconn, fun t => le_trans (hcard t) (Nat.add_le_add_right hkk' 1)⟩

/-- Trivial single-bag tree decomposition of width `Fintype.card W - 1`. -/
lemma HasTreewidthLE_card_sub_one {W : Type} [Fintype W] (G : SimpleGraph W) :
    HasTreewidthLE G (Fintype.card W - 1) := by
  refine ⟨Unit, ⊥, fun _ => Finset.univ, SimpleGraph.IsTree.of_subsingleton,
    fun v => ⟨(), Finset.mem_univ v⟩,
    fun u v _ => ⟨(), Finset.mem_univ u, Finset.mem_univ v⟩,
    fun v => ?_, fun _ => ?_⟩
  · have hne : Nonempty {t : Unit | v ∈ (Finset.univ : Finset W)} := ⟨⟨(), Finset.mem_univ v⟩⟩
    exact SimpleGraph.Connected.of_subsingleton
  · rw [Finset.card_univ]
    omega

/-- Trivial single-bag tree decomposition for a graph on `Fin m`. -/
lemma HasTreewidthLE_fin (m : ℕ) (G : SimpleGraph (Fin m)) :
    HasTreewidthLE G (m - 1) := by
  simpa [Fintype.card_fin] using HasTreewidthLE_card_sub_one G

/-- Every acyclic graph (forest) has treewidth at most `1`. -/
lemma HasTreewidthLE_of_isAcyclic {W : Type} {G : SimpleGraph W} (hG : G.IsAcyclic) :
    HasTreewidthLE G 1 := by
  classical
  let rep : G.ConnectedComponent → W := fun c => Quot.out c
  have hrep_mk : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c => Quot.out_eq c
  let r : W → W := fun v => rep (G.connectedComponentMk v)
  have hr_mk : ∀ v : W, G.connectedComponentMk (r v) = G.connectedComponentMk v :=
    fun v => hrep_mk (G.connectedComponentMk v)
  have hr_idem : ∀ v : W, r (r v) = r v := fun v => by
    show rep (G.connectedComponentMk (r v)) = r v
    rw [hr_mk]
  have hr_reach : ∀ v : W, G.Reachable v (r v) := fun v =>
    SimpleGraph.ConnectedComponent.eq.mp (hr_mk v).symm
  have hpath_ex : ∀ v : W, Nonempty (G.Path v (r v)) := fun v => by
    obtain ⟨p, hp⟩ := (hr_reach v).exists_isPath
    exact ⟨⟨p, hp⟩⟩
  let pathToRoot : ∀ v : W, G.Path v (r v) := fun v => Classical.choice (hpath_ex v)
  let T : SimpleGraph (Option W) :=
    { Adj := fun a b =>
        match a, b with
        | some u, some v => G.Adj u v
        | none, some v => v = r v
        | some u, none => u = r u
        | none, none => False
      symm := ⟨fun a b h => by
        cases a <;> cases b
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun a => by
        cases a
        · exact id
        · exact G.loopless.irrefl _⟩ }
  let liftWalk : ∀ {u v : W}, G.Walk u v → T.Walk (some u) (some v) := fun {u v} w =>
    w.map ⟨some, fun hadj => hadj⟩
  have hT_conn : T.Connected := by
    have htoNone : ∀ a : Option W, T.Reachable a none := by
      intro a
      cases a with
      | none => exact SimpleGraph.Reachable.refl none
      | some u =>
        have h1 : T.Reachable (some u) (some (r u)) := ⟨liftWalk (pathToRoot u).1⟩
        have h2 : T.Adj (some (r u)) none := (hr_idem u).symm
        exact h1.trans h2.reachable
    exact ⟨fun a b => (htoNone a).trans (htoNone b).symm⟩
  have hT_acyc : T.IsAcyclic := by
    intro a c hc
    by_cases hnone : none ∈ c.support
    · let c' : T.Walk none none := c.rotate none hnone
      have hc' : c'.IsCycle := hc.rotate hnone
      have hne_nil : ¬ c'.Nil := hc'.not_nil
      have hsnd_adj : T.Adj none c'.snd := c'.adj_snd hne_nil
      have hpen_adj : T.Adj c'.penultimate none := c'.adj_penultimate hne_nil
      have hne_sp : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
      cases hsnd_eq : c'.snd with
      | none =>
        rw [hsnd_eq] at hsnd_adj
        exact hsnd_adj
      | some u₁ =>
        cases hpen_eq : c'.penultimate with
        | none =>
          rw [hpen_eq] at hpen_adj
          exact hpen_adj
        | some u₂ =>
          rw [hsnd_eq] at hsnd_adj
          rw [hpen_eq] at hpen_adj
          have hu₁ : u₁ = r u₁ := hsnd_adj
          have hu₂ : u₂ = r u₂ := hpen_adj
          have hu_ne : u₁ ≠ u₂ := fun h => hne_sp (by rw [hsnd_eq, hpen_eq, h])
          -- Walk inside `T` from `some u₁` to `some u₂` avoiding `none`
          let q : T.Walk c'.snd none := c'.tail
          have hq_path : q.IsPath := hc'.isPath_tail
          have hq_len : c'.tail.length + 1 = c'.length := c'.length_tail_add_one hne_nil
          have hq_not_nil : ¬ q.Nil := by
            intro hnil
            have h2 : c'.tail.length = 0 := SimpleGraph.Walk.Nil.length_eq_zero hnil
            have h3 := hc'.three_le_length
            omega
          let p : T.Walk c'.snd q.penultimate := q.dropLast
          have hp_pen : q.penultimate = c'.penultimate := by
            have hlen3 : 3 ≤ c'.length := hc'.three_le_length
            simp only [SimpleGraph.Walk.penultimate, q]
            rw [SimpleGraph.Walk.getVert_tail]
            congr 1
            omega
          have hp_no_none : none ∉ p.support := by
            intro hmem
            have hmem_drop : none ∈ q.support.dropLast := by
              rwa [SimpleGraph.Walk.support_dropLast hq_not_nil] at hmem
            have hnodup : q.support.Nodup := hq_path.support_nodup
            have hne_list : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
            have hlast : q.support.getLast hne_list = none := SimpleGraph.Walk.getLast_support q
            have hsplit := List.dropLast_append_getLast hne_list
            rw [hlast] at hsplit
            rw [← hsplit, List.nodup_append] at hnodup
            exact hnodup.2.2 none hmem_drop none (List.mem_singleton_self none) rfl
          have hreach_G : ∀ {x y : Option W} (w : T.Walk x y),
              none ∉ w.support →
              ∀ (ux uy : W), x = some ux → y = some uy → G.Reachable ux uy := by
            intro x y w
            induction w with
            | nil =>
              intro _ ux uy hx hy
              have hxy : ux = uy := Option.some.inj (hx.symm.trans hy)
              subst hxy
              exact SimpleGraph.Reachable.refl ux
            | @cons x y z hadj w ih =>
              intro hno ux uz hx hz
              cases y with
              | none =>
                exfalso
                apply hno
                simp
              | some uy =>
                subst hx
                have hadjG : G.Adj ux uy := hadj
                have hno' : none ∉ w.support := fun h => hno (List.mem_cons_of_mem _ h)
                exact hadjG.reachable.trans (ih hno' uy uz rfl hz)
          have hreach12 : G.Reachable u₁ u₂ :=
            hreach_G p hp_no_none u₁ u₂ hsnd_eq (hp_pen.trans hpen_eq)
          have hmk12 : G.connectedComponentMk u₁ = G.connectedComponentMk u₂ :=
            SimpleGraph.ConnectedComponent.eq.mpr hreach12
          have hr12 : r u₁ = r u₂ := by
            show rep (G.connectedComponentMk u₁) = rep (G.connectedComponentMk u₂)
            rw [hmk12]
          exact hu_ne (hu₁.trans (hr12.trans hu₂.symm))
    · cases a with
      | none => exact hnone c.start_mem_support
      | some v₀ =>
        let emb : G →g T := ⟨some, fun hadj => hadj⟩
        have hlift_back : ∀ {x y : Option W} (w : T.Walk x y),
            none ∉ w.support →
            ∀ (ux uy : W) (hx : x = some ux) (hy : y = some uy),
              ∃ wG : G.Walk ux uy, wG.map emb = w.copy hx hy := by
          intro x y w
          induction w with
          | nil =>
            intro _ ux uy hx hy
            have hxy : ux = uy := Option.some.inj (hx.symm.trans hy)
            subst hxy
            exact ⟨SimpleGraph.Walk.nil, by subst hx; rfl⟩
          | @cons x y z hadj w ih =>
            intro hno ux uz hx hz
            cases y with
            | none =>
              exfalso
              apply hno
              simp
            | some uy =>
              subst hx
              have hadjG : G.Adj ux uy := hadj
              have hno' : none ∉ w.support := fun h => hno (List.mem_cons_of_mem _ h)
              obtain ⟨wG, hwG⟩ := ih hno' uy uz rfl hz
              refine ⟨SimpleGraph.Walk.cons hadjG wG, ?_⟩
              subst hz
              simpa [SimpleGraph.Walk.map_cons, emb] using hwG
        obtain ⟨cG, hcG⟩ := hlift_back c hnone v₀ v₀ rfl rfl
        have hcG_cyc : cG.IsCycle := by
          have : (cG.map emb).IsCycle := by simpa [hcG] using hc
          exact this.of_map
        exact hG cG hcG_cyc
  let bag : Option W → Finset W := fun t =>
    match t with
    | none => ∅
    | some v => if v = r v then {v} else {v, (pathToRoot v).1.snd}
  have hv_mem_bag : ∀ v : W, v ∈ bag (some v) := fun v => by
    dsimp [bag]
    split_ifs <;> simp
  have hbag_adj : ∀ u v : W, v ∈ bag (some u) → u ≠ v → G.Adj u v := by
    intro u v hv huv
    dsimp [bag] at hv
    split_ifs at hv with hur
    · simp only [Finset.mem_singleton] at hv
      exact absurd hv.symm huv
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact absurd rfl huv
      · have hnotnil : ¬ (pathToRoot u).1.Nil := fun hnil =>
          hur (SimpleGraph.Walk.Nil.eq hnil)
        exact (pathToRoot u).1.adj_snd hnotnil
  refine ⟨Option W, T, bag, ⟨hT_conn, hT_acyc⟩,
    fun v => ⟨some v, hv_mem_bag v⟩, ?_, ?_, ?_⟩
  · -- Every edge `G.Adj u v` is contained in `bag (some u)` or `bag (some v)`
    intro u v hadj
    have hru_eq_rv : r u = r v := by
      show rep (G.connectedComponentMk u) = rep (G.connectedComponentMk v)
      rw [SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable]
    by_cases hu_mem : u ∈ (pathToRoot v).1.support
    · refine ⟨some v, ?_, hv_mem_bag v⟩
      have hv_ne_r : v ≠ r v := by
        intro hvr
        have hnil_path : (SimpleGraph.Walk.nil.copy rfl hvr : G.Walk v (r v)).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
          simp
        have hnil : (pathToRoot v).1 = SimpleGraph.Walk.nil.copy rfl hvr :=
          congrArg Subtype.val ((hG.subsingleton_path v (r v)).elim (pathToRoot v) ⟨_, hnil_path⟩)
        rw [hnil, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hu_mem
        exact hadj.ne hu_mem
      have husnd : u = (pathToRoot v).1.snd :=
        hG.eq_snd_of_adj_start (pathToRoot v).2 hadj.symm hu_mem
      dsimp [bag]
      rw [if_neg hv_ne_r]
      simp [husnd]
    · refine ⟨some u, hv_mem_bag u, ?_⟩
      let q : G.Walk u (r u) :=
        SimpleGraph.Walk.cons hadj ((pathToRoot v).1.copy rfl hru_eq_rv.symm)
      have hq_path : q.IsPath := by
        refine SimpleGraph.Walk.IsPath.cons ?_ ?_
        · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
          exact (pathToRoot v).2.support_nodup
        · simpa [SimpleGraph.Walk.support_copy] using hu_mem
      have hpu_eq : (pathToRoot u).1 = q :=
        congrArg Subtype.val ((hG.subsingleton_path u (r u)).elim (pathToRoot u) ⟨q, hq_path⟩)
      have hu_ne_r : u ≠ r u := by
        intro hur
        have hnil_path : (SimpleGraph.Walk.nil.copy rfl hur : G.Walk u (r u)).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
          simp
        have hnil_eq : (pathToRoot u).1 = SimpleGraph.Walk.nil.copy rfl hur :=
          congrArg Subtype.val ((hG.subsingleton_path u (r u)).elim (pathToRoot u) ⟨_, hnil_path⟩)
        have hlen := congrArg SimpleGraph.Walk.length (hpu_eq.symm.trans hnil_eq)
        simp [q] at hlen
      have hvsnd : (pathToRoot u).1.snd = v := by
        rw [hpu_eq]
        simp [q]
      dsimp [bag]
      rw [if_neg hu_ne_r]
      simp [hvsnd]
  · -- For every `v`, `{t | v ∈ bag t}` induces a star centered at `some v`, hence connected
    intro v
    have hcenter : some v ∈ {t : Option W | v ∈ bag t} := hv_mem_bag v
    have : Nonempty {t : Option W | v ∈ bag t} := ⟨⟨some v, hcenter⟩⟩
    have htoCenter : ∀ a : {t : Option W | v ∈ bag t},
        (T.induce {t : Option W | v ∈ bag t}).Reachable a ⟨some v, hcenter⟩ := by
      rintro ⟨t, ht⟩
      cases t with
      | none =>
        simp [bag] at ht
      | some u =>
        by_cases huv : u = v
        · subst huv
          exact SimpleGraph.Reachable.refl _
        · have hadjG : G.Adj u v := hbag_adj u v ht huv
          have hadjInd : (T.induce {t : Option W | v ∈ bag t}).Adj ⟨some u, ht⟩ ⟨some v, hcenter⟩ :=
            hadjG
          exact hadjInd.reachable
    exact ⟨fun a b => (htoCenter a).trans (htoCenter b).symm⟩
  · -- Every bag has size ≤ 2 = 1 + 1
    intro t
    cases t with
    | none => simp [bag]
    | some v =>
      dsimp [bag]
      split_ifs
      · simp
      · exact (Finset.card_insert_le _ _).trans (by simp)

/-- Adding an apex vertex set `S` increases treewidth by at most `S.card`. -/
lemma HasTreewidthLE_of_induce_compl {W : Type} {G : SimpleGraph W} (S : Finset W) {k : ℕ}
    (h : HasTreewidthLE (G.induce ((S : Set W)ᶜ)) k) :
    HasTreewidthLE G (S.card + k) := by
  classical
  obtain ⟨ι, T, bag', hT, hcov', hedge', hconn', hcard'⟩ := h
  have hι : Nonempty ι := hT.connected.nonempty
  let t₀ : ι := Classical.choice hι
  let bag : ι → Finset W := fun t => S ∪ (bag' t).map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨ι, T, bag, hT, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · exact ⟨t₀, Finset.mem_union_left _ hv⟩
    · have hv' : v ∈ (S : Set W)ᶜ := hv
      obtain ⟨t, ht⟩ := hcov' ⟨v, hv'⟩
      exact ⟨t, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v, hv'⟩, ht, rfl⟩)⟩
  · intro u v hadj
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · exact ⟨t₀, Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
      · have hv' : v ∈ (S : Set W)ᶜ := hv
        obtain ⟨t, ht⟩ := hcov' ⟨v, hv'⟩
        exact ⟨t, Finset.mem_union_left _ hu,
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v, hv'⟩, ht, rfl⟩)⟩
    · by_cases hv : v ∈ S
      · have hu' : u ∈ (S : Set W)ᶜ := hu
        obtain ⟨t, ht⟩ := hcov' ⟨u, hu'⟩
        exact ⟨t, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨u, hu'⟩, ht, rfl⟩),
          Finset.mem_union_left _ hv⟩
      · have hu' : u ∈ (S : Set W)ᶜ := hu
        have hv' : v ∈ (S : Set W)ᶜ := hv
        obtain ⟨t, htu, htv⟩ := hedge' ⟨u, hu'⟩ ⟨v, hv'⟩ hadj
        exact ⟨t,
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨u, hu'⟩, htu, rfl⟩),
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v, hv'⟩, htv, rfl⟩)⟩
  · intro v
    by_cases hv : v ∈ S
    · have hset : {t : ι | v ∈ bag t} = Set.univ := by
        ext t
        simp [bag, hv]
      rw [hset]
      exact (SimpleGraph.induceUnivIso T).symm.connected_iff.mp hT.connected
    · have hv' : v ∈ (S : Set W)ᶜ := hv
      have hset : {t : ι | v ∈ bag t} = {t : ι | (⟨v, hv'⟩ : ↥((S : Set W)ᶜ)) ∈ bag' t} := by
        ext t
        simp only [Set.mem_ofPred_eq, bag, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, hv, false_or]
        constructor
        · rintro ⟨⟨x, hx⟩, hxt, rfl⟩
          exact hxt
        · intro ht
          exact ⟨⟨v, hv'⟩, ht, rfl⟩
      rw [hset]
      exact hconn' ⟨v, hv'⟩
  · intro t
    have h1 : (bag t).card ≤ S.card + ((bag' t).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
      Finset.card_union_le _ _
    rw [Finset.card_map] at h1
    have h2 := hcard' t
    omega

/-- A feedback vertex set `S` yields treewidth at most `S.card + 1`. -/
lemma HasTreewidthLE_of_fvs {W : Type} {G : SimpleGraph W} (S : Finset W)
    (hS : (G.induce ((S : Set W)ᶜ)).IsAcyclic) :
    HasTreewidthLE G (S.card + 1) :=
  HasTreewidthLE_of_induce_compl S (HasTreewidthLE_of_isAcyclic hS)

/-- Helper: adjacency in `cycUnion r (fun _ => 3)` holds iff the indices match and the
cycle positions differ. -/
lemma cycUnion_three_adj (r : ℕ) (x y : Σ _ : Fin r, Fin 3) :
    (cycUnion r (fun _ => 3)).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  simp only [cycUnion, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · refine ⟨h1, fun h2 => hne (Sigma.ext h1 (heq_of_eq h2))⟩
    · refine ⟨h1.symm, fun h2 => hne (Sigma.ext h1.symm (heq_of_eq h2))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h2 (by cases h; rfl), ?_⟩
    rcases x with ⟨ix, ax⟩
    rcases y with ⟨iy, ay⟩
    dsimp only at h1 h2
    subst h1
    fin_cases ax <;> fin_cases ay <;> simp_all

/-- Cycle-minor characterization: `cycUnion r (fun _ => 3)` is a minor of `G` if and only if
`G` contains `r` pairwise vertex-disjoint cycles. -/
lemma isMinor_cycUnion_three_iff {W : Type} (r : ℕ) (G : SimpleGraph W) :
    IsMinor (cycUnion r (fun _ => 3)) G ↔
      ∃ (v : Fin r → W) (c : ∀ i, G.Walk (v i) (v i)),
        (∀ i, (c i).IsCycle) ∧
        (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) := by
  constructor
  · rintro ⟨φ, hne, hconn, hdisj, hadj⟩
    have hex_cyc : ∀ i : Fin r,
        ∃ (v : W) (c : G.Walk v v),
          c.IsCycle ∧ ∀ x ∈ c.support, x ∈ φ ⟨i, 0⟩ ∪ φ ⟨i, 1⟩ ∪ φ ⟨i, 2⟩ := by
      intro i
      have h01 : (cycUnion r (fun _ => 3)).Adj ⟨i, 0⟩ ⟨i, 1⟩ :=
        (cycUnion_three_adj r _ _).mpr ⟨rfl, (by decide : (0 : Fin 3) ≠ 1)⟩
      have h12 : (cycUnion r (fun _ => 3)).Adj ⟨i, 1⟩ ⟨i, 2⟩ :=
        (cycUnion_three_adj r _ _).mpr ⟨rfl, (by decide : (1 : Fin 3) ≠ 2)⟩
      have h20 : (cycUnion r (fun _ => 3)).Adj ⟨i, 2⟩ ⟨i, 0⟩ :=
        (cycUnion_three_adj r _ _).mpr ⟨rfl, (by decide : (2 : Fin 3) ≠ 0)⟩
      obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := hadj ⟨i, 0⟩ ⟨i, 1⟩ h01
      obtain ⟨b₂, hb₂, c₁, hc₁, hbc⟩ := hadj ⟨i, 1⟩ ⟨i, 2⟩ h12
      obtain ⟨c₂, hc₂, a₂, ha₂, hca⟩ := hadj ⟨i, 2⟩ ⟨i, 0⟩ h20
      obtain ⟨pA, hpA⟩ := (hconn ⟨i, 0⟩ ⟨a₂, ha₂⟩ ⟨a₁, ha₁⟩).exists_isPath
      obtain ⟨pB, hpB⟩ := (hconn ⟨i, 1⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩).exists_isPath
      obtain ⟨pC, hpC⟩ := (hconn ⟨i, 2⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩).exists_isPath
      let qA : G.Walk a₂ a₁ := pA.map (SimpleGraph.Embedding.induce (φ ⟨i, 0⟩)).toHom
      let qB : G.Walk b₁ b₂ := pB.map (SimpleGraph.Embedding.induce (φ ⟨i, 1⟩)).toHom
      let qC : G.Walk c₁ c₂ := pC.map (SimpleGraph.Embedding.induce (φ ⟨i, 2⟩)).toHom
      have hqA_path : qA.IsPath := hpA.map Subtype.val_injective
      have hqB_path : qB.IsPath := hpB.map Subtype.val_injective
      have hqC_path : qC.IsPath := hpC.map Subtype.val_injective
      have hqA_supp : qA.support = pA.support.map Subtype.val :=
        SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (φ ⟨i, 0⟩)).toHom pA
      have hqB_supp : qB.support = pB.support.map Subtype.val :=
        SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (φ ⟨i, 1⟩)).toHom pB
      have hqC_supp : qC.support = pC.support.map Subtype.val :=
        SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (φ ⟨i, 2⟩)).toHom pC
      have hqA_sub : ∀ x ∈ qA.support, x ∈ φ ⟨i, 0⟩ := by
        intro x hx
        rw [hqA_supp, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2
      have hqB_sub : ∀ x ∈ qB.support, x ∈ φ ⟨i, 1⟩ := by
        intro x hx
        rw [hqB_supp, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2
      have hqC_sub : ∀ x ∈ qC.support, x ∈ φ ⟨i, 2⟩ := by
        intro x hx
        rw [hqC_supp, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2
      have hd01 : Disjoint (φ ⟨i, 0⟩) (φ ⟨i, 1⟩) :=
        hdisj _ _ (fun h => absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide))
      have hd12 : Disjoint (φ ⟨i, 1⟩) (φ ⟨i, 2⟩) :=
        hdisj _ _ (fun h => absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide))
      have hd20 : Disjoint (φ ⟨i, 2⟩) (φ ⟨i, 0⟩) :=
        hdisj _ _ (fun h => absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide))
      let leg1 : G.Walk a₂ c₁ :=
        qA.append (SimpleGraph.Walk.cons hab (qB.append (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil)))
      let leg2 : G.Walk c₁ a₂ :=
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
        · have hxC : x ∈ φ ⟨i, 2⟩ := hqC_sub x (List.mem_of_mem_tail h2C)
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
      let cyc : G.Walk a₂ a₂ := leg1.append leg2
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
    choose v c hcyc hsub using hex_cyc
    refine ⟨v, c, hcyc, fun i j hij x hxi hxj => ?_⟩
    have hi := hsub i x hxi
    have hj := hsub j x hxj
    rcases hi with (h0 | h1) | h2 <;> rcases hj with (h0' | h1') | h2'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 0⟩ ⟨j, 0⟩ (fun h => hij (congrArg Sigma.fst h))) h0 h0'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 0⟩ ⟨j, 1⟩ (fun h => hij (congrArg Sigma.fst h))) h0 h1'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 0⟩ ⟨j, 2⟩ (fun h => hij (congrArg Sigma.fst h))) h0 h2'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 1⟩ ⟨j, 0⟩ (fun h => hij (congrArg Sigma.fst h))) h1 h0'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 1⟩ ⟨j, 1⟩ (fun h => hij (congrArg Sigma.fst h))) h1 h1'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 1⟩ ⟨j, 2⟩ (fun h => hij (congrArg Sigma.fst h))) h1 h2'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 2⟩ ⟨j, 0⟩ (fun h => hij (congrArg Sigma.fst h))) h2 h0'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 2⟩ ⟨j, 1⟩ (fun h => hij (congrArg Sigma.fst h))) h2 h1'
    · exact Set.disjoint_left.mp (hdisj ⟨i, 2⟩ ⟨j, 2⟩ (fun h => hij (congrArg Sigma.fst h))) h2 h2'
  · rintro ⟨v, c, hcyc, hdisj⟩
    -- Decompose each cycle `c i` into `{v i}`, `{u₁ i}`, and the remaining path `q' i`
    have hdecomp : ∀ i : Fin r,
        ∃ (A B C : Set W),
          A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
          (G.induce A).Connected ∧ (G.induce B).Connected ∧ (G.induce C).Connected ∧
          Disjoint A B ∧ Disjoint B C ∧ Disjoint C A ∧
          (A ∪ B ∪ C ⊆ {x | x ∈ (c i).support}) ∧
          (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧
          (∃ b ∈ B, ∃ d ∈ C, G.Adj b d) ∧
          (∃ d ∈ C, ∃ a ∈ A, G.Adj d a) := by
      intro i
      have hlen3 : 3 ≤ (c i).length := (hcyc i).three_le_length
      have hnd : (c i).support.tail.Nodup := (hcyc i).support_nodup
      cases hc_eq : c i with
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
            -- `c i` is `v i -[h₁]- u₁ -[h₂]- u₂ -[w₃.reverse]- u₃ -[h₃.symm]- v i`
            have hrev_eq : w₂ = w₃.reverse.append (SimpleGraph.Walk.cons h₃.symm SimpleGraph.Walk.nil) := by
              have h := congrArg SimpleGraph.Walk.reverse hw₂_eq
              simpa [SimpleGraph.Walk.reverse_cons] using h
            have hsupp_tail : (c i).support.tail = u₁ :: (w₃.reverse.support ++ [v i]) := by
              rw [hc_eq, hw₁_eq, hrev_eq]
              simp [SimpleGraph.Walk.support_append]
            rw [hsupp_tail, List.nodup_cons, List.nodup_append] at hnd
            rcases hnd with ⟨hu₁_not_mem, ⟨_, _, hw₃_disj_v⟩⟩
            have hu₁_ne_v : u₁ ≠ v i := fun h => hu₁_not_mem (by simp [h])
            have hu₁_not_w₃ : ∀ x ∈ w₃.support, x ≠ u₁ := by
              intro x hx hxu₁
              subst hxu₁
              apply hu₁_not_mem
              exact List.mem_append_left _ (by simpa [SimpleGraph.Walk.support_reverse] using hx)
            have hv_not_w₃ : ∀ x ∈ w₃.support, x ≠ v i := by
              intro x hx hxv
              subst hxv
              exact hw₃_disj_v (v i) (by simpa [SimpleGraph.Walk.support_reverse] using hx)
                (v i) (List.mem_singleton_self _) rfl
            let A : Set W := {v i}
            let B : Set W := {u₁}
            let C : Set W := {x | x ∈ w₃.support}
            have hA_conn : (G.induce A).Connected := by
              have : Nonempty A := ⟨⟨v i, Set.mem_singleton _⟩⟩
              have : Subsingleton A := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
                rw [Set.mem_singleton_iff] at ha hb; exact ha.trans hb.symm)⟩
              exact SimpleGraph.Connected.of_subsingleton
            have hB_conn : (G.induce B).Connected := by
              have : Nonempty B := ⟨⟨u₁, Set.mem_singleton _⟩⟩
              have : Subsingleton B := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
                rw [Set.mem_singleton_iff] at ha hb; exact ha.trans hb.symm)⟩
              exact SimpleGraph.Connected.of_subsingleton
            have hC_conn : (G.induce C).Connected := by
              have hto_u₃ : ∀ {a b : W} (w : G.Walk a b) (hsub : ∀ z ∈ w.support, z ∈ C),
                  ∀ (x : C), x.1 ∈ w.support →
                    (G.induce C).Reachable ⟨a, hsub a w.start_mem_support⟩ x := by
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
                    have hadjC : (G.induce C).Adj
                        ⟨a, hsub a (List.mem_cons_self ..)⟩
                        ⟨b, hsub' b w.start_mem_support⟩ := hadj
                    exact hadjC.reachable.trans (ih hsub' ⟨x, hxC⟩ hx')
              have hu₃_mem : u₃ ∈ C := w₃.start_mem_support
              have : Nonempty C := ⟨⟨u₃, hu₃_mem⟩⟩
              refine ⟨fun x y => ?_⟩
              have hx := hto_u₃ w₃ (fun _ hz => hz) x x.2
              have hy := hto_u₃ w₃ (fun _ hz => hz) y y.2
              exact hx.symm.trans hy
            refine ⟨A, B, C, ⟨v i, rfl⟩, ⟨u₁, rfl⟩, ⟨u₃, w₃.start_mem_support⟩,
              hA_conn, hB_conn, hC_conn, ?_, ?_, ?_, ?_,
              ⟨v i, rfl, u₁, rfl, h₁⟩,
              ⟨u₁, rfl, u₂, w₃.end_mem_support, h₂⟩,
              ⟨u₃, w₃.start_mem_support, v i, rfl, h₃.symm⟩⟩
            · rw [Set.disjoint_left]
              intro x hxA hxB
              rw [Set.mem_singleton_iff] at hxA hxB
              exact hu₁_ne_v (hxB.symm.trans hxA)
            · rw [Set.disjoint_left]
              intro x hxB hxC
              rw [Set.mem_singleton_iff] at hxB
              exact hu₁_not_w₃ x hxC hxB
            · rw [Set.disjoint_left]
              intro x hxC hxA
              rw [Set.mem_singleton_iff] at hxA
              exact hv_not_w₃ x hxC hxA
            · intro x hx
              rw [hrev_eq]
              simp only [A, B, C, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
                SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append,
                SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_append] at hx ⊢
              rcases hx with (rfl | rfl) | hxC
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl (by simpa [SimpleGraph.Walk.support_reverse] using hxC)))
    choose A B C hAne hBne hCne hAc hBc hCc hdAB hdBC hdCA hsub hAB hBC hCA using hdecomp
    let φ : (Σ _ : Fin r, Fin 3) → Set W := fun ⟨i, a⟩ =>
      match a with
      | ⟨0, _⟩ => A i
      | ⟨1, _⟩ => B i
      | ⟨2, _⟩ => C i
    have hφ_sub : ∀ (i : Fin r) (a : Fin 3), φ ⟨i, a⟩ ⊆ {x | x ∈ (c i).support} := by
      intro i a x hx
      apply hsub i
      fin_cases a
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · rintro ⟨i, a⟩
      fin_cases a
      · exact hAne i
      · exact hBne i
      · exact hCne i
    · rintro ⟨i, a⟩
      fin_cases a
      · exact hAc i
      · exact hBc i
      · exact hCc i
    · rintro ⟨i, a⟩ ⟨j, b⟩ hne
      by_cases hij : i = j
      · subst hij
        have hab : a ≠ b := fun h => hne (by subst h; rfl)
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · exact hdAB i
        · exact (hdCA i).symm
        · exact (hdAB i).symm
        · exact absurd rfl hab
        · exact hdBC i
        · exact hdCA i
        · exact (hdBC i).symm
        · exact absurd rfl hab
      · rw [Set.disjoint_left]
        intro x hxi hxj
        exact hdisj i j hij x (hφ_sub i a hxi) (hφ_sub j b hxj)
    · rintro ⟨i, a⟩ ⟨j, b⟩ hadj
      obtain ⟨hij, hab⟩ := (cycUnion_three_adj r _ _).mp hadj
      dsimp only at hij hab
      subst hij
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hAB i
      · obtain ⟨d, hd, e, he, hde⟩ := hCA i
        exact ⟨e, he, d, hd, hde.symm⟩
      · obtain ⟨e, he, d, hd, hed⟩ := hAB i
        exact ⟨d, hd, e, he, hed.symm⟩
      · exact absurd rfl hab
      · exact hBC i
      · exact hCA i
      · obtain ⟨e, he, d, hd, hed⟩ := hBC i
        exact ⟨d, hd, e, he, hed.symm⟩
      · exact absurd rfl hab

/-- All-triangles regime (`∀ i, ℓ i = 3`, Erdős–Pósa theorem) for all `r ≥ 2`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, ∀ r : ℕ, 2 ≤ r →
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)), ¬ IsMinor (cycUnion r (fun _ => 3)) G →
      ∃ k : ℕ, HasTreewidthLE G k ∧
        (k : ℝ) ≤ 9 * (r : ℝ) / 2 + C₁ * (r : ℝ) ^ 2 * Real.log r

/-- Remaining regime where at least one cycle in the excluded minor has length at least `4`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, ∀ r : ℕ, 2 ≤ r → ∀ ℓ : Fin r → ℕ, (∀ i, 3 ≤ ℓ i) → (∃ i, 4 ≤ ℓ i) →
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)), ¬ IsMinor (cycUnion r ℓ) G →
      ∃ k : ℕ, HasTreewidthLE G k ∧
        (k : ℝ) ≤ 3 * ((∑ i, ℓ i : ℕ) : ℝ) / 2 + C₂ * (r : ℝ) ^ 2 * Real.log r

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2402_17255.main := by
  rintro ⟨C₁, h1⟩ ⟨C₂, h2⟩
  refine ⟨max C₁ C₂, fun r hr ℓ hℓ m G hminor => ?_⟩
  have hlog_nonneg : 0 ≤ Real.log (r : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ r)
  have hfac_nonneg : 0 ≤ (r : ℝ) ^ 2 * Real.log (r : ℝ) :=
    mul_nonneg (sq_nonneg _) hlog_nonneg
  by_cases h4 : ∃ i : Fin r, 4 ≤ ℓ i
  · obtain ⟨k, htw, hk⟩ := h2 r hr ℓ hℓ h4 m G hminor
    refine ⟨k, htw, hk.trans ?_⟩
    have hC : C₂ * ((r : ℝ) ^ 2 * Real.log r) ≤ max C₁ C₂ * ((r : ℝ) ^ 2 * Real.log r) :=
      mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hfac_nonneg
    linarith
  · push Not at h4
    have hℓ3 : ℓ = fun _ => 3 := by
      funext i
      have hge := hℓ i
      have hlt := h4 i
      omega
    rw [hℓ3] at hminor ⊢
    obtain ⟨k, htw, hk⟩ := h1 r hr m G hminor
    refine ⟨k, htw, ?_⟩
    have hsum : (∑ _ : Fin r, (3 : ℕ)) = 3 * r := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [hsum]
    push_cast
    have hC : C₁ * ((r : ℝ) ^ 2 * Real.log r) ≤ max C₁ C₂ * ((r : ℝ) ^ 2 * Real.log r) :=
      mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hfac_nonneg
    linarith

end OMA.R_arxiv_2402_17255_R1
