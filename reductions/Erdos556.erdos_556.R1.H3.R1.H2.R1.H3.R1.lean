import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1`

Block-cut tree decomposition for the densest colour class `G = c i0` of a `C_n`-free
3-edge-colouring of `K_{4n-3}` (`n >= 11` odd) with universal independence floor
`alpha(c i) <= (3n - 1) / 2`:
* `H1`: Small non-bipartite 2-connected block density bound
  (`n <= m <= 2n - 3 => e <= k(m - 1)`, `2n - 2 <= m <= 2n => 4e <= m^2`).
* `H2`: Dominant 2-connected bipartite block with block-cut attachment map (Missing Theorem 2).
* `H3`: Dominant 2-connected non-bipartite block of order `>= 2n + 1` (Odd-First H-BRE).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1

open SimpleGraph Finset

private def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

/-- `G` induces a 2-connected graph on `S : Finset V`. -/
private def IsTwoConnectedOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTwoConnected (G.induce (S : Set V))

/-- A block of `G`: either a single edge `K_2` or a 2-connected induced subgraph. -/
private def IsBlock {V : Type*} (G : SimpleGraph V) (B : Finset V) : Prop :=
  (B.card = 2 ∧ ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ G.Adj u v) ∨ IsTwoConnectedOn G B

private theorem card_ge_two_of_isBlock {V : Type*} {G : SimpleGraph V} {B : Finset V}
    (hB : IsBlock G B) : 2 ≤ B.card := by
  rcases hB with ⟨h2, _⟩ | ⟨h3, _⟩
  · omega
  · simp [Fintype.card_coe] at h3; omega

private theorem isBlock_map_val {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {B : Finset {v : V // v ∈ (S : Set V)}}
    (hB : IsBlock (G.induce (S : Set V)) B) :
    IsBlock G (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rcases hB with ⟨h2, u, hu, v, hv, hne, hadj⟩ | ⟨h3, hconn⟩
  · left
    refine ⟨by simpa using h2, u.val, Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      v.val, Finset.mem_map.mpr ⟨v, hv, rfl⟩, fun h => hne (Subtype.ext h), hadj⟩
  · right
    set B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : 3 ≤ Fintype.card ↑(B' : Set V) := by
      have h1 : Fintype.card ↑(B' : Set V) = B.card := by simp [B', Fintype.card_coe]
      have h2 : Fintype.card ↑(B : Set {v : V // v ∈ (S : Set V)}) = B.card := by simp [Fintype.card_coe]
      omega
    refine ⟨hcard, ?_⟩
    intro v
    obtain ⟨v0, hv0B, hv0eq⟩ := Finset.mem_map.mp v.2
    have hcv0 := hconn ⟨v0, hv0B⟩
    have : Nonempty ↑{u : ↑(B' : Set V) | u ≠ v} := by
      obtain ⟨⟨z0, hz0⟩⟩ := hcv0.nonempty
      refine ⟨⟨⟨z0.val.val, Finset.mem_map.mpr ⟨z0.val, z0.2, rfl⟩⟩, ?_⟩⟩
      intro h; apply hz0; apply Subtype.ext; apply Subtype.ext
      have := congrArg Subtype.val h; dsimp at this; rw [← hv0eq] at this; exact this
    refine SimpleGraph.Connected.mk ?_
    intro x y
    obtain ⟨x0, hx0B, hx0eq⟩ := Finset.mem_map.mp x.val.2
    obtain ⟨y0, hy0B, hy0eq⟩ := Finset.mem_map.mp y.val.2
    have hxne : (⟨x0, hx0B⟩ : {w // w ∈ (B : Set _)}) ≠ ⟨v0, hv0B⟩ := by
      intro h; apply x.2; apply Subtype.ext
      have : x0 = v0 := congrArg Subtype.val h
      rw [← hx0eq, ← hv0eq, this]
    have hyne : (⟨y0, hy0B⟩ : {w // w ∈ (B : Set _)}) ≠ ⟨v0, hv0B⟩ := by
      intro h; apply y.2; apply Subtype.ext
      have : y0 = v0 := congrArg Subtype.val h
      rw [← hy0eq, ← hv0eq, this]
    obtain ⟨p⟩ := hcv0.preconnected ⟨⟨x0, hx0B⟩, hxne⟩ ⟨⟨y0, hy0B⟩, hyne⟩
    let φ : ((G.induce (S : Set V)).induce (B : Set _)).induce {u | u ≠ ⟨v0, hv0B⟩} →g
        (G.induce (B' : Set V)).induce {u | u ≠ v} :=
      ⟨fun z => ⟨⟨z.val.val.val, Finset.mem_map.mpr ⟨z.val.val, z.val.2, rfl⟩⟩, by
        intro h; apply z.2; apply Subtype.ext; apply Subtype.ext
        have := congrArg Subtype.val h; dsimp at this; rw [← hv0eq] at this; exact this⟩,
       fun hab => hab⟩
    have hpx : φ ⟨⟨x0, hx0B⟩, hxne⟩ = x := by
      apply Subtype.ext; apply Subtype.ext; exact hx0eq
    have hpy : φ ⟨⟨y0, hy0B⟩, hyne⟩ = y := by
      apply Subtype.ext; apply Subtype.ext; exact hy0eq
    rw [← hpx, ← hpy]
    exact (p.map φ).reachable

/-- Edge count of an induced subgraph is preserved under `B.map Subtype.val`. -/
private theorem card_edgeFinset_induce_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj]
    (B : Finset {v : V // v ∈ (S : Set V)})
    [DecidableRel ((G.induce (S : Set V)).induce (B : Set _)).Adj]
    [DecidableRel (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Adj] :
    ((G.induce (S : Set V)).induce (B : Set _)).edgeFinset.card =
      (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).edgeFinset.card := by
  set B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
  apply Finset.card_bij (fun e _ => e.map (fun z =>
    (⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩ : {v : V // v ∈ (B' : Set V)})))
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢
      exact he
  · intro e₁ _ e₂ _ heq
    apply Sym2.map.injective _ heq
    intro x y hxy
    have hval : x.val.val = y.val.val := congrArg (Subtype.val : {v : V // v ∈ (B' : Set V)} → V) hxy
    exact Subtype.ext (Subtype.ext hval)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨x0, hx0, hx0eq⟩ := Finset.mem_map.mp x.2
      obtain ⟨y0, hy0, hy0eq⟩ := Finset.mem_map.mp y.2
      refine ⟨s(⟨x0, hx0⟩, ⟨y0, hy0⟩), ?_, ?_⟩
      · simp only [mem_edgeFinset, mem_edgeSet] at he ⊢
        change G.Adj x0.val y0.val
        dsimp at hx0eq hy0eq
        rw [hx0eq, hy0eq]; exact he
      · simp only [Sym2.map_mk]
        congr 1 <;> exact Subtype.ext (by assumption)

/-- Edge partition across two subsets `A, B` covering `V` with `|A ∩ B| <= 1` and no edges
between `A \ B` and `B \ A`: `e(G) = e(G[A]) + e(G[B])`. -/
private theorem card_edgeFinset_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj]
    [DecidableRel (G.induce (B : Set V)).Adj]
    (hcover : A ∪ B = Finset.univ)
    (hinter : (A ∩ B).card ≤ 1)
    (hno_cross : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card := by
  let EA : Finset (Sym2 V) := (G.induce (A : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let EB : Finset (Sym2 V) := (G.induce (B : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hEA : EA.card = (G.induce (A : Set V)).edgeFinset.card := Finset.card_map _
  have hEB : EB.card = (G.induce (B : Set V)).edgeFinset.card := Finset.card_map _
  have hdisj : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_map.mp heA
    obtain ⟨e2, he2, heq⟩ := Finset.mem_map.mp heB
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        have hne : x1.val ≠ y1.val := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he1)
        have hx1B : x1.val ∈ B := by
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [← h1]; exact x2.2
          · rw [← h2]; exact y2.2
        have hy1B : y1.val ∈ B := by
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact y2.2
          · rw [← h1]; exact x2.2
        have hsub : ({x1.val, y1.val} : Finset V) ⊆ A ∩ B := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨x1.2, hx1B⟩
          · exact Finset.mem_inter.mpr ⟨y1.2, hy1B⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hc
        omega
  have hunion : G.edgeFinset = EA ∪ EB := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [EA, EB, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_edgeFinset, mem_edgeSet]
      constructor
      · intro hadj
        have hx : x ∈ A ∨ x ∈ B := Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)
        have hy : y ∈ A ∨ y ∈ B := Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ y)
        by_cases hxA : x ∈ A
        · by_cases hyA : y ∈ A
          · left; exact ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩), hadj, rfl⟩
          · have hyB : y ∈ B := hy.resolve_left hyA
            by_cases hxB : x ∈ B
            · right; exact ⟨s(⟨x, hxB⟩, ⟨y, hyB⟩), hadj, rfl⟩
            · exact absurd hadj (hno_cross x hxA y hyB hxB hyA)
        · have hxB : x ∈ B := hx.resolve_left hxA
          by_cases hyB : y ∈ B
          · right; exact ⟨s(⟨x, hxB⟩, ⟨y, hyB⟩), hadj, rfl⟩
          · have hyA : y ∈ A := hy.resolve_right hyB
            exact absurd hadj.symm (hno_cross y hyA x hxB hyB hxA)
      · rintro (⟨e1, he1, heq⟩ | ⟨e2, he2, heq⟩)
        · induction e1 using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he1
            · exact he1.symm
        · induction e2 using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he2
            · exact he2.symm
  rw [hunion, Finset.card_union_of_disjoint hdisj, hEA, hEB]

/-- Bipartite inheritance across a split with `|A ∩ B| <= 1` and no cross edges. -/
private theorem isBipartite_of_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V)
    (hcover : A ∪ B = Finset.univ)
    (hinter : (A ∩ B).card ≤ 1)
    (hno_cross : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y)
    (hA : (G.induce (A : Set V)).IsBipartite)
    (hB : (G.induce (B : Set V)).IsBipartite) :
    G.IsBipartite := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  -- Flip cB on Fin 2 if there is a shared vertex c ∈ A ∩ B where cA c ≠ cB c
  let flip : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have hflip_inj : Function.Injective flip := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [flip] at hab ⊢
  let needFlip : Prop := ∃ c : V, ∃ hcA : c ∈ A, ∃ hcB : c ∈ B, cA ⟨c, hcA⟩ ≠ cB ⟨c, hcB⟩
  classical
  let cB' : {v : V // v ∈ (B : Set V)} → Fin 2 :=
    fun x => if needFlip then flip (cB x) else cB x
  have hcB'_valid : ∀ x y : {v : V // v ∈ (B : Set V)}, G.Adj x.val y.val → cB' x ≠ cB' y := by
    intro x y hadj
    dsimp only [cB']
    split_ifs
    · exact fun h => cB.valid hadj (hflip_inj h)
    · exact cB.valid hadj
  have hagree : ∀ (c : V) (hcA : c ∈ A) (hcB : c ∈ B), cA ⟨c, hcA⟩ = cB' ⟨c, hcB⟩ := by
    intro c hcA hcB
    dsimp only [cB']
    split_ifs with hnf
    · obtain ⟨c0, hc0A, hc0B, hne⟩ := hnf
      have hcc0 : c = c0 := by
        by_contra hne_c
        have hsub : ({c, c0} : Finset V) ⊆ A ∩ B := by
          intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hcA, hcB⟩
          · exact Finset.mem_inter.mpr ⟨hc0A, hc0B⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne_c] at hc; omega
      subst hcc0
      generalize cA ⟨c, hcA⟩ = a at hne ⊢
      generalize cB ⟨c, hcB⟩ = b at hne ⊢
      fin_cases a <;> fin_cases b <;> simp [flip] at hne ⊢
    · by_contra hne
      exact hnf ⟨c, hcA, hcB, hne⟩
  let col : V → Fin 2 := fun x =>
    if hxA : x ∈ A then cA ⟨x, hxA⟩
    else cB' ⟨x, (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)).resolve_left hxA⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hadj
  dsimp only [col]
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · simp only [hxA, hyA, ↓reduceDIte]
    exact cA.valid hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    have hyB : y ∈ B := (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ y)).resolve_left hyA
    have hxB : x ∈ B := by
      by_contra hxnotB; exact hno_cross x hxA y hyB hxnotB hyA hadj
    rw [hagree x hxA hxB]
    exact hcB'_valid ⟨x, hxB⟩ ⟨y, hyB⟩ hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    have hxB : x ∈ B := (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)).resolve_left hxA
    have hyB : y ∈ B := by
      by_contra hynotB; exact hno_cross y hyA x hxB hynotB hxA hadj.symm
    rw [hagree y hyA hyB]
    exact hcB'_valid ⟨x, hxB⟩ ⟨y, hyB⟩ hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    exact hcB'_valid _ _ hadj

/- ### Section 2: Master Cut-or-TwoConnected Dichotomy -/

/-- Every finite simple graph `G` of order `n >= 2` is either:
(1) disconnected (`A ∪ B = univ`, `A ∩ B = ∅`, `1 <= |A|, |B| < n`, no cross edges),
(2) has a cut-vertex split (`A ∪ B = univ`, `A ∩ B = {c}`, `2 <= |A|, |B| < n`, no cross edges),
(3) a single edge `K_2` (`n = 2`), or
(4) 2-connected (`n >= 3` and `IsTwoConnected G`). -/
private theorem exists_split_or_twoConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    (∃ A B : Finset V, A ∪ B = Finset.univ ∧ A ∩ B = ∅ ∧
      1 ≤ A.card ∧ A.card < Fintype.card V ∧ 1 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∨
    (∃ (A B : Finset V) (c : V), A ∪ B = Finset.univ ∧ A ∩ B = {c} ∧
      2 ≤ A.card ∧ A.card < Fintype.card V ∧ 2 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, x ≠ c → y ≠ c → ¬ G.Adj x y) ∨
    (Fintype.card V = 2 ∧ ∀ u v : V, u ≠ v → G.Adj u v) ∨
    IsTwoConnected G := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hconn : G.Connected
  · by_cases hn2 : Fintype.card V = 2
    · right; right; left
      refine ⟨hn2, ?_⟩
      intro u v huv
      obtain ⟨p⟩ := hconn.preconnected u v
      -- A shortest path in a 2-vertex graph between u ≠ v has length 1!
      let q := p.toPath
      have hnd := q.2.support_nodup
      have hlen : q.1.support.length ≤ 2 := by
        have := List.Nodup.length_le_card hnd
        omega
      have hpos : 0 < q.1.length := by
        by_contra h0
        have : q.1.length = 0 := by omega
        exact huv (Walk.eq_of_length_eq_zero this)
      have hlen1 : q.1.length = 1 := by
        have := q.1.length_support; omega
      exact Walk.adj_of_length_eq_one hlen1
    · by_cases h2conn : ∀ v : V, (G.induce {u : V | u ≠ v}).Connected
      · right; right; right; exact ⟨by omega, h2conn⟩
      · push Not at h2conn
        obtain ⟨c, hc⟩ := h2conn
        -- G - c is nonempty (since |V| >= 3) and not connected, so not preconnected!
        have hne_c : Nonempty {u : V // u ≠ c} := by
          have : 1 < (Finset.univ : Finset V).card := by simp; omega
          obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
          by_cases hac : a = c
          · exact ⟨⟨b, fun h => hab (hac.trans h.symm)⟩⟩
          · exact ⟨⟨a, hac⟩⟩
        have : Nonempty ↑{u : V | u ≠ c} := hne_c
        have hnotpre : ¬ (G.induce {u : V | u ≠ c}).Preconnected := fun hp => hc (SimpleGraph.Connected.mk hp)
        unfold SimpleGraph.Preconnected at hnotpre
        push Not at hnotpre
        obtain ⟨x0, y0, hxy0⟩ := hnotpre
        let Gc := G.induce {u : V | u ≠ c}
        let C : Finset V := Finset.univ.filter (fun u => ∃ hu : u ≠ c, Gc.Reachable x0 ⟨u, hu⟩)
        let A : Finset V := insert c C
        let B : Finset V := Finset.univ \ C
        have hcnotC : c ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
        have hx0C : x0.val ∈ C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2, Reachable.refl x0⟩
        have hy0notC : y0.val ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨hy, hr⟩
          exact hxy0 hr
        have hAB_union : A ∪ B = Finset.univ := by
          ext u; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and]; tauto
        have hAB_inter : A ∩ B = {c} := by
          ext u; simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | huC, hunotC⟩
            · rfl
            · exact absurd huC hunotC
          · rintro rfl; exact ⟨Or.inl rfl, hcnotC⟩
        have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x0.val, hx0C⟩
        have hAcard : A.card = C.card + 1 := Finset.card_insert_of_notMem hcnotC
        have hBcard : B.card = Fintype.card V - C.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have hA_lt : A.card < Fintype.card V := by
          have : y0.val ∈ Finset.univ \ A := by
            rw [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨Finset.mem_univ _, fun h => h.elim y0.2 hy0notC⟩
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ A, fun h => by rw [h] at this; exact (Finset.mem_sdiff.mp this).2 (Finset.mem_univ _)⟩)
          simpa using hlt
        have hB_ge2 : 2 ≤ B.card := by
          have hsub : ({c, y0.val} : Finset V) ⊆ B := by
            intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotC⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy0notC⟩
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_pair y0.2.symm] at hc2
          exact hc2
        right; left
        refine ⟨A, B, c, hAB_union, hAB_inter, by omega, hA_lt, hB_ge2, by omega, ?_⟩
        intro x hxA y hyB hxc hyc hadj
        have hxC : x ∈ C := (Finset.mem_insert.mp hxA).resolve_left hxc
        have hynotC : y ∉ C := (Finset.mem_sdiff.mp hyB).2
        obtain ⟨hx', hrx⟩ := (Finset.mem_filter.mp hxC).2
        have hxy_reach : Gc.Reachable ⟨x, hx'⟩ ⟨y, hyc⟩ := Adj.reachable hadj
        exact hynotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, hrx.trans hxy_reach⟩)
  · -- Disconnected case!
    have : Nonempty V := hneV
    have hnotpre : ¬ G.Preconnected := fun hp => hconn (SimpleGraph.Connected.mk hp)
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    obtain ⟨x0, y0, hxy0⟩ := hnotpre
    let A : Finset V := Finset.univ.filter (fun u => G.Reachable x0 u)
    let B : Finset V := Finset.univ \ A
    have hx0A : x0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x0⟩
    have hy0B : y0 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hxy0 (Finset.mem_filter.mp h).2⟩
    left
    refine ⟨A, B, ?_, ?_, Finset.card_pos.mpr ⟨x0, hx0A⟩, ?_,
      Finset.card_pos.mpr ⟨y0, hy0B⟩, ?_, ?_⟩
    · ext u; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    · ext u; simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; tauto
    · have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y0, hy0B⟩
      have hsum : B.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x0, hx0A⟩
      have hsum : B.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · intro x hxA y hyB hadj
      have hrx := (Finset.mem_filter.mp hxA).2
      have hynotA := (Finset.mem_sdiff.mp hyB).2
      exact hynotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.trans hadj.reachable⟩)

/- ### Section 3: Full Block-Cut Decomposition and Generic DP Bound -/

/-- Full Block-Cut Decomposition Theorem: Every finite simple graph `G` on `V` (`|V| >= 1`)
decomposes into a list `Bs : List (Finset V)` of blocks (each `K_2` or 2-connected) with:
- exact edge sum `e(G) = ∑_{B ∈ Bs} e(G[B])`,
- vertex-excess bound `∑_{B ∈ Bs} (|B| - 1) <= |V| - 1`, and
- bipartite inheritance: if every block `G[B]` is bipartite, then `G` is bipartite. -/
/- ### Block-Cut Decomposition with Exterior Attachment Map -/

private theorem block_cut_decomp_attach :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 1 ≤ n →
      ∃ Bs : List (Finset V),
        (∀ B ∈ Bs, IsBlock G B) ∧
        (Bs.map (fun B => B.card - 1)).sum ≤ n - 1 ∧
        G.edgeFinset.card =
          (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum ∧
        (∀ B ∈ Bs, ∃ f : V → V,
          (∀ x ∈ B, f x = x) ∧
          (∀ u, u ∉ B → f u ∈ B) ∧
          (∀ u, u ∉ B → ∀ x ∈ B, G.Adj u x → f u = x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn
    by_cases hn1 : n = 1
    · refine ⟨[], by simp, by simp, ?_, by simp⟩
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hempty : G.edgeFinset = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, Finset.notMem_empty, iff_false]
          intro h
          exact G.ne_of_adj h (Subsingleton.elim x y)
      simp [hempty]
    have hn2 : 2 ≤ Fintype.card V := by omega
    classical
    rcases exists_split_or_twoConn G hn2 with
      ⟨A, B, hcov, hinter, hA1, hAlt, hB1, hBlt, hno⟩ |
      ⟨A, B, c, hcov, hinter, hA2, hAlt, hB2, hBlt, hno⟩ |
      ⟨h2, hadj_all⟩ | h2conn
    · -- Case 1: Disconnected split A, B
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B : Set V)} = B.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B.card = n := by
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hinter
        have := Finset.card_union_of_disjoint hdisj
        rw [hcov, Finset.card_univ, hcard] at this
        omega
      obtain ⟨BsA, hblkA, hvA, heA, hattA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA hA1
      obtain ⟨BsB, hblkB, hvB, heB, hattB⟩ := ih B.card (by omega) (G.induce (B : Set V)) hcardB hB1
      let liftA : Finset {v : V // v ∈ (A : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset {v : V // v ∈ (B : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · exact isBlock_map_val (hblkA S0 hS0)
        · exact isBlock_map_val (hblkB S0 hS0)
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun S => S.card - 1) ∘ liftA)).sum = (BsA.map (fun S => S.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftA]
        have h2 : (BsB.map ((fun S => S.card - 1) ∘ liftB)).sum = (BsB.map (fun S => S.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftB]
        rw [h1, h2]; omega
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftA)).sum =
            (BsA.map (fun (S : Finset _) => ((G.induce (A : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G B S).symm
        rw [h1, h2, ← heA, ← heB]
        exact card_edgeFinset_split G A B hcov (by rw [hinter]; simp) (fun x hx y hy _ _ => hno x hx y hy)
      · intro S hS
        rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · obtain ⟨fA, hfA_id, hfA_mem, hfA_adj⟩ := hattA S0 hS0
          have hne : (liftA S0).Nonempty := by
            have h2 := card_ge_two_of_isBlock (hblkA S0 hS0)
            have hpos : 0 < S0.card := by omega
            exact (Finset.card_pos.mp hpos).map
          obtain ⟨x0, hx0⟩ := hne
          refine ⟨fun u => if hu : u ∈ A then (fA ⟨u, hu⟩).val else x0, ?_, ?_, ?_⟩
          · intro x hx
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            simp only [Function.Embedding.coeFn_mk]; rw [dif_pos (Finset.mem_coe.mp z.2)]
            exact congrArg Subtype.val (hfA_id z hz)
          · intro u hu
            by_cases huA : u ∈ A
            · simp only [dif_pos huA]
              have huS0 : (⟨u, huA⟩ : {v : V // v ∈ (A : Set V)}) ∉ S0 := fun h =>
                hu (Finset.mem_map.mpr ⟨⟨u, huA⟩, h, rfl⟩)
              exact Finset.mem_map.mpr ⟨fA ⟨u, huA⟩, hfA_mem ⟨u, huA⟩ huS0, rfl⟩
            · simp only [dif_neg huA]
              exact hx0
          · intro u hu x hx hadj
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            by_cases huA : u ∈ A
            · simp only [dif_pos huA]
              have huS0 : (⟨u, huA⟩ : {v : V // v ∈ (A : Set V)}) ∉ S0 := fun h =>
                hu (Finset.mem_map.mpr ⟨⟨u, huA⟩, h, rfl⟩)
              exact congrArg Subtype.val (hfA_adj ⟨u, huA⟩ huS0 z hz hadj)
            · have huB : u ∈ B := by
                have hmem : u ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ u
                exact (Finset.mem_union.mp hmem).resolve_left huA
              exact absurd hadj.symm (hno z.val z.2 u huB)
        · obtain ⟨fB, hfB_id, hfB_mem, hfB_adj⟩ := hattB S0 hS0
          have hne : (liftB S0).Nonempty := by
            have h2 := card_ge_two_of_isBlock (hblkB S0 hS0)
            have hpos : 0 < S0.card := by omega
            exact (Finset.card_pos.mp hpos).map
          obtain ⟨x0, hx0⟩ := hne
          refine ⟨fun u => if hu : u ∈ B then (fB ⟨u, hu⟩).val else x0, ?_, ?_, ?_⟩
          · intro x hx
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            simp only [Function.Embedding.coeFn_mk]; rw [dif_pos (Finset.mem_coe.mp z.2)]
            exact congrArg Subtype.val (hfB_id z hz)
          · intro u hu
            by_cases huB : u ∈ B
            · simp only [dif_pos huB]
              have huS0 : (⟨u, huB⟩ : {v : V // v ∈ (B : Set V)}) ∉ S0 := fun h =>
                hu (Finset.mem_map.mpr ⟨⟨u, huB⟩, h, rfl⟩)
              exact Finset.mem_map.mpr ⟨fB ⟨u, huB⟩, hfB_mem ⟨u, huB⟩ huS0, rfl⟩
            · simp only [dif_neg huB]
              exact hx0
          · intro u hu x hx hadj
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            by_cases huB : u ∈ B
            · simp only [dif_pos huB]
              have huS0 : (⟨u, huB⟩ : {v : V // v ∈ (B : Set V)}) ∉ S0 := fun h =>
                hu (Finset.mem_map.mpr ⟨⟨u, huB⟩, h, rfl⟩)
              exact congrArg Subtype.val (hfB_adj ⟨u, huB⟩ huS0 z hz hadj)
            · have huA : u ∈ A := by
                have hmem : u ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ u
                exact (Finset.mem_union.mp hmem).resolve_right huB
              exact absurd hadj (hno u huA z.val z.2)
    · -- Case 2: Cut-vertex split A, B with A ∩ B = {c}
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B : Set V)} = B.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B.card = n + 1 := by
        have h := Finset.card_union_add_card_inter A B
        rw [hcov, hinter, Finset.card_univ, Finset.card_singleton, hcard] at h
        omega
      have hcA : c ∈ A := (Finset.mem_inter.mp (by rw [hinter]; exact Finset.mem_singleton_self c)).1
      have hcB : c ∈ B := (Finset.mem_inter.mp (by rw [hinter]; exact Finset.mem_singleton_self c)).2
      obtain ⟨BsA, hblkA, hvA, heA, hattA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA (by omega)
      obtain ⟨BsB, hblkB, hvB, heB, hattB⟩ := ih B.card (by omega) (G.induce (B : Set V)) hcardB (by omega)
      let liftA : Finset {v : V // v ∈ (A : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset {v : V // v ∈ (B : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      have hno' : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y := by
        intro x hx y hy hxnB hynA
        have hxc : x ≠ c := fun h => hxnB (h ▸ hcB)
        have hyc : y ≠ c := fun h => hynA (h ▸ hcA)
        exact hno x hx y hy hxc hyc
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · exact isBlock_map_val (hblkA S0 hS0)
        · exact isBlock_map_val (hblkB S0 hS0)
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun S => S.card - 1) ∘ liftA)).sum = (BsA.map (fun S => S.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftA]
        have h2 : (BsB.map ((fun S => S.card - 1) ∘ liftB)).sum = (BsB.map (fun S => S.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftB]
        rw [h1, h2]; omega
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftA)).sum =
            (BsA.map (fun (S : Finset _) => ((G.induce (A : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G B S).symm
        rw [h1, h2, ← heA, ← heB]
        exact card_edgeFinset_split G A B hcov (by rw [hinter]; simp) hno'
      · intro S hS
        rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · obtain ⟨fA, hfA_id, hfA_mem, hfA_adj⟩ := hattA S0 hS0
          have hyc_mem : (fA ⟨c, hcA⟩).val ∈ liftA S0 := by
            by_cases hcS0 : (⟨c, hcA⟩ : {v : V // v ∈ (A : Set V)}) ∈ S0
            · rw [hfA_id ⟨c, hcA⟩ hcS0]
              exact Finset.mem_map.mpr ⟨⟨c, hcA⟩, hcS0, rfl⟩
            · exact Finset.mem_map.mpr ⟨fA ⟨c, hcA⟩, hfA_mem ⟨c, hcA⟩ hcS0, rfl⟩
          refine ⟨fun u => if hu : u ∈ A then (fA ⟨u, hu⟩).val else (fA ⟨c, hcA⟩).val, ?_, ?_, ?_⟩
          · intro x hx
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            simp only [Function.Embedding.coeFn_mk]; rw [dif_pos (Finset.mem_coe.mp z.2)]
            exact congrArg Subtype.val (hfA_id z hz)
          · intro u hu
            by_cases huA : u ∈ A
            · simp only [dif_pos huA]
              have huS0 : (⟨u, huA⟩ : {v : V // v ∈ (A : Set V)}) ∉ S0 := fun h =>
                hu (Finset.mem_map.mpr ⟨⟨u, huA⟩, h, rfl⟩)
              exact Finset.mem_map.mpr ⟨fA ⟨u, huA⟩, hfA_mem ⟨u, huA⟩ huS0, rfl⟩
            · simp only [dif_neg huA]
              exact hyc_mem
          · intro u hu x hx hadj
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            by_cases huA : u ∈ A
            · simp only [dif_pos huA]
              have huS0 : (⟨u, huA⟩ : {v : V // v ∈ (A : Set V)}) ∉ S0 := fun h =>
                hu (Finset.mem_map.mpr ⟨⟨u, huA⟩, h, rfl⟩)
              exact congrArg Subtype.val (hfA_adj ⟨u, huA⟩ huS0 z hz hadj)
            · simp only [dif_neg huA]
              have huB : u ∈ B := by
                have hmem : u ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ u
                exact (Finset.mem_union.mp hmem).resolve_left huA
              have huc : u ≠ c := fun h => huA (h ▸ hcA)
              have hzc : z.val = c := by
                by_contra hne
                exact hno z.val z.2 u huB hne huc hadj.symm
              have hceq : (⟨c, hcA⟩ : {v : V // v ∈ (A : Set V)}) = z := Subtype.ext hzc.symm
              rw [hceq]
              exact congrArg Subtype.val (hfA_id z hz)
        · obtain ⟨fB, hfB_id, hfB_mem, hfB_adj⟩ := hattB S0 hS0
          have hyc_mem : (fB ⟨c, hcB⟩).val ∈ liftB S0 := by
            by_cases hcS0 : (⟨c, hcB⟩ : {v : V // v ∈ (B : Set V)}) ∈ S0
            · rw [hfB_id ⟨c, hcB⟩ hcS0]
              exact Finset.mem_map.mpr ⟨⟨c, hcB⟩, hcS0, rfl⟩
            · exact Finset.mem_map.mpr ⟨fB ⟨c, hcB⟩, hfB_mem ⟨c, hcB⟩ hcS0, rfl⟩
          refine ⟨fun u => if hu : u ∈ B then (fB ⟨u, hu⟩).val else (fB ⟨c, hcB⟩).val, ?_, ?_, ?_⟩
          · intro x hx
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            simp only [Function.Embedding.coeFn_mk]; rw [dif_pos (Finset.mem_coe.mp z.2)]
            exact congrArg Subtype.val (hfB_id z hz)
          · intro u hu
            by_cases huB : u ∈ B
            · simp only [dif_pos huB]
              have huS0 : (⟨u, huB⟩ : {v : V // v ∈ (B : Set V)}) ∉ S0 := fun h =>
                hu (Finset.mem_map.mpr ⟨⟨u, huB⟩, h, rfl⟩)
              exact Finset.mem_map.mpr ⟨fB ⟨u, huB⟩, hfB_mem ⟨u, huB⟩ huS0, rfl⟩
            · simp only [dif_neg huB]
              exact hyc_mem
          · intro u hu x hx hadj
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            by_cases huB : u ∈ B
            · simp only [dif_pos huB]
              have huS0 : (⟨u, huB⟩ : {v : V // v ∈ (B : Set V)}) ∉ S0 := fun h =>
                hu (Finset.mem_map.mpr ⟨⟨u, huB⟩, h, rfl⟩)
              exact congrArg Subtype.val (hfB_adj ⟨u, huB⟩ huS0 z hz hadj)
            · simp only [dif_neg huB]
              have huA : u ∈ A := by
                have hmem : u ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ u
                exact (Finset.mem_union.mp hmem).resolve_right huB
              have huc : u ≠ c := fun h => huB (h ▸ hcB)
              have hzc : z.val = c := by
                by_contra hne
                exact hno u huA z.val z.2 huc hne hadj
              have hceq : (⟨c, hcB⟩ : {v : V // v ∈ (B : Set V)}) = z := Subtype.ext hzc.symm
              rw [hceq]
              exact congrArg Subtype.val (hfB_id z hz)
    · -- Case 3: Single edge K_2
      refine ⟨[Finset.univ], ?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        left
        have h1 : 1 < (Finset.univ : Finset V).card := by simp [h2]
        obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp h1
        exact ⟨by simp [h2], u, Finset.mem_univ u, v, Finset.mem_univ v, huv, hadj_all u v huv⟩
      · simp [hcard]
      · simp only [List.map_singleton, List.sum_singleton]
        apply Finset.card_bij (fun e _ => e.map (fun v => (⟨v, Finset.mem_univ v⟩ : ↑((Finset.univ : Finset V) : Set V))))
        · intro e he
          induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
        · intro e₁ _ e₂ _ heq
          apply Sym2.map.injective (fun a b h => congrArg Subtype.val h) heq
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            refine ⟨s(x.val, y.val), ?_, by simp⟩
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        exact ⟨id, fun _ _ => rfl, fun u hu => absurd (Finset.mem_univ u) hu,
          fun u hu => absurd (Finset.mem_univ u) hu⟩
    · -- Case 4: G is 2-connected
      refine ⟨[Finset.univ], ?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        right
        refine ⟨by simp; exact h2conn.1, ?_⟩
        intro v
        have hc := h2conn.2 v.val
        have hne : Nonempty ↑{u : ↑((Finset.univ : Finset V) : Set V) | u ≠ v} := by
          obtain ⟨w⟩ := hc.nonempty
          exact ⟨⟨⟨w.val, Finset.mem_univ w.val⟩, fun h => w.2 (congrArg Subtype.val h)⟩⟩
        refine { preconnected := ?_, nonempty := hne }
        intro x y
        have hreach := hc.preconnected ⟨x.val.val, fun h => x.2 (Subtype.ext h)⟩
          ⟨y.val.val, fun h => y.2 (Subtype.ext h)⟩
        obtain ⟨w⟩ := hreach
        refine ⟨?_⟩
        let f : {u : V // u ≠ v.val} → {u : ↑((Finset.univ : Finset V) : Set V) // u ≠ v} :=
          fun z => ⟨⟨z.val, Finset.mem_univ z.val⟩, fun h => z.2 (congrArg Subtype.val h)⟩
        have hf : ∀ a b, (G.induce {u : V | u ≠ v.val}).Adj a b →
            ((G.induce ((Finset.univ : Finset V) : Set V)).induce {u | u ≠ v}).Adj (f a) (f b) :=
          fun _ _ h => h
        exact w.map ⟨f, fun {a b} h => hf a b h⟩
      · simp [hcard]
      · simp only [List.map_singleton, List.sum_singleton]
        apply Finset.card_bij (fun e _ => e.map (fun v => (⟨v, Finset.mem_univ v⟩ : ↑((Finset.univ : Finset V) : Set V))))
        · intro e he
          induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
        · intro e₁ _ e₂ _ heq
          apply Sym2.map.injective (fun a b h => congrArg Subtype.val h) heq
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            refine ⟨s(x.val, y.val), ?_, by simp⟩
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        exact ⟨id, fun _ _ => rfl, fun u hu => absurd (Finset.mem_univ u) hu,
          fun u hu => absurd (Finset.mem_univ u) hu⟩

/- ### Elementary Graph and Arithmetic Helpers -/

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma card_edgeFinset_bipartite_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V)
    (hcov : U ∪ W = Finset.univ)
    (hU : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v)
    (hW : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) :
    G.edgeFinset.card ≤ U.card * W.card := by
  have hsub : G.edgeFinset ⊆ (U ×ˢ W).image (fun p => s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      have hx : x ∈ U ∪ W := by rw [hcov]; exact Finset.mem_univ x
      have hy : y ∈ U ∪ W := by rw [hcov]; exact Finset.mem_univ y
      rcases Finset.mem_union.mp hx with hxU | hxW <;>
        rcases Finset.mem_union.mp hy with hyU | hyW
      · exact absurd he (hU x hxU y hyU)
      · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxU, hyW⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hyU, hxW⟩, Sym2.eq_swap⟩
      · exact absurd he (hW x hxW y hyW)
  calc G.edgeFinset.card
      ≤ ((U ×ˢ W).image (fun p => s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ W).card := Finset.card_image_le
    _ = U.card * W.card := Finset.card_product U W

private lemma four_mul_edges_le_sq_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    4 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
  obtain ⟨col⟩ := hbip
  let U : Finset V := Finset.univ.filter (fun v => col v = 0)
  let W : Finset V := Finset.univ.filter (fun v => col v = 1)
  have hcov : U ∪ W = Finset.univ := by
    ext v
    simp only [U, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases fin2_cases (col v) with h0 | h1
    · left; exact h0
    · right; exact h1
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro v hvU hvW
    simp only [U, W, Finset.mem_filter, Finset.mem_univ, true_and] at hvU hvW
    rw [hvU] at hvW
    exact absurd hvW (by decide)
  have hsum : U.card + W.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  have hU : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v := by
    intro u hu v hv hadj
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact col.valid hadj (hu.trans hv.symm)
  have hW : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := by
    intro u hu v hv hadj
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact col.valid hadj (hu.trans hv.symm)
  have he := card_edgeFinset_bipartite_le G U W hcov hU hW
  have hsq : 4 * (U.card * W.card) ≤ (U.card + W.card) * (U.card + W.card) := by
    zify
    nlinarith [sq_nonneg ((U.card : ℤ) - (W.card : ℤ))]
  rw [hsum] at hsq
  omega

private lemma twice_edges_top_eq {V : Type*} [Fintype V] [DecidableEq V] :
    2 * (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph V)
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    intro v
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_top, Finset.card_compl, Finset.card_singleton]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

private lemma twice_edges_le_complete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he ⊢
      exact G.ne_of_adj he
  have hle := Finset.card_le_card hsub
  have htop := twice_edges_top_eq (V := V)
  omega

private lemma sq_div_four_le_linear (k m : ℕ) (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hm : m ≤ 4 * k - 1) :
    m * m / 4 ≤ k * (m - 1) := by
  have hquad : m * m ≤ 4 * (k * (m - 1)) + 1 := by
    have hm1 : 1 ≤ m := by omega
    zify [hm1, hk]
    have h1 : (m : ℤ) ≥ 2 := by omega
    have h2 : (m : ℤ) ≤ 4 * (k : ℤ) - 1 := by omega
    nlinarith
  omega

private lemma list_sum_partition {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp [hpa, ih] <;> omega

private lemma list_sum_le_mul {α : Type*} (l : List α) (f g : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c * g x) :
    (l.map f).sum ≤ c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private lemma copy_induce_to_ambient {V : Type*} {G : SimpleGraph V} {B : Finset V} {n : ℕ}
    (h : cycleGraph n ⊑ G.induce (B : Set V)) : cycleGraph n ⊑ G := by
  obtain ⟨f⟩ := h
  refine ⟨⟨⟨fun x => (f x).val, fun hadj => f.toHom.map_rel' hadj⟩, ?_⟩⟩
  intro x y hxy
  exact f.injective (Subtype.ext hxy)

private lemma transfer_to_fin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    ∃ (GB : SimpleGraph (Fin B.card)) (_ : DecidableRel GB.Adj),
      GB.edgeFinset.card = (G.induce (B : Set V)).edgeFinset.card ∧
      (∀ n, cycleGraph n ⊑ GB → cycleGraph n ⊑ G) ∧
      (IsTwoConnectedOn G B → ∀ v : Fin B.card, (GB.induce {u : Fin B.card | u ≠ v}).Connected) ∧
      (¬ (G.induce (B : Set V)).IsBipartite → ¬ GB.IsBipartite) ∧
      (∀ M, (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ M) →
        ∀ S : Finset (Fin B.card), (∀ u ∈ S, ∀ v ∈ S, ¬ GB.Adj u v) → S.card ≤ M) := by
  classical
  let e : {v : V // v ∈ (B : Set V)} ≃ Fin B.card :=
    (Fintype.equivFin {v : V // v ∈ (B : Set V)}).trans (finCongr (by simp [Fintype.card_coe]))
  let GB : SimpleGraph (Fin B.card) := (G.induce (B : Set V)).comap e.symm
  refine ⟨GB, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.card_bij (fun x _ => x.map e.symm)
    · intro x hx
      induction x using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at hx ⊢
        exact hx
    · intro x₁ _ x₂ _ h
      exact Sym2.map.injective e.symm.injective h
    · intro y hy
      induction y using Sym2.ind with
      | _ a b =>
        refine ⟨s(e a, e b), ?_, by simp⟩
        simp only [mem_edgeFinset, mem_edgeSet, GB, SimpleGraph.comap_adj, Equiv.symm_apply_apply] at hy ⊢
        exact hy
  · intro n hcopy
    apply copy_induce_to_ambient (B := B)
    obtain ⟨f⟩ := hcopy
    refine ⟨⟨⟨fun x => e.symm (f x), fun hadj => f.toHom.map_rel' hadj⟩, ?_⟩⟩
    intro x y hxy
    exact f.injective (e.symm.injective hxy)
  · intro h2c v
    have hc := h2c.2 (e.symm v)
    have hne : Nonempty ↑{u : Fin B.card | u ≠ v} := by
      obtain ⟨w⟩ := hc.nonempty
      exact ⟨⟨e w.val, fun h => w.2 (e.eq_symm_apply.mpr h)⟩⟩
    refine { preconnected := ?_, nonempty := hne }
    intro x y
    have hreach := hc.preconnected ⟨e.symm x.val, fun h => x.2 (e.symm.injective h)⟩
      ⟨e.symm y.val, fun h => y.2 (e.symm.injective h)⟩
    obtain ⟨w⟩ := hreach
    let g : {u : {v : V // v ∈ (B : Set V)} // u ≠ e.symm v} → {u : Fin B.card // u ≠ v} :=
      fun z => ⟨e z.val, fun h => z.2 (e.eq_symm_apply.mpr h)⟩
    have hg : ∀ a b, ((G.induce (B : Set V)).induce {u | u ≠ e.symm v}).Adj a b →
        (GB.induce {u : Fin B.card | u ≠ v}).Adj (g a) (g b) := by
      intro a b hab
      change (G.induce (B : Set V)).Adj (e.symm (e a.val)) (e.symm (e b.val))
      simpa using hab
    have hw := w.map ⟨g, fun {a b} h => hg a b h⟩
    have hx : g ⟨e.symm x.val, fun h => x.2 (e.symm.injective h)⟩ = x := by
      apply Subtype.ext; simp [g]
    have hy : g ⟨e.symm y.val, fun h => y.2 (e.symm.injective h)⟩ = y := by
      apply Subtype.ext; simp [g]
    exact ⟨hw.copy hx hy⟩
  · intro hnb hbip
    obtain ⟨col⟩ := hbip
    apply hnb
    refine ⟨SimpleGraph.Coloring.mk (fun z => col (e z)) ?_⟩
    intro x y hadj
    apply col.valid
    change (G.induce (B : Set V)).Adj (e.symm (e x)) (e.symm (e y))
    simpa using hadj
  · intro M hInd S hS
    let fS : Fin B.card ↪ V := ⟨fun i => (e.symm i).val,
      fun i j h => e.symm.injective (Subtype.ext h)⟩
    have hcard : (S.map fS).card = S.card := Finset.card_map fS
    rw [← hcard]
    apply hInd (S.map fS)
    intro u hu v hv hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact hS i hi j hj hadj


private lemma extract_bipartite_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B0 : Finset V)
    (hbip0 : (G.induce (B0 : Set V)).IsBipartite) :
    ∃ U W : Finset V,
      Disjoint U W ∧ U ∪ W = B0 ∧
      (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) ∧
      (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) ∧
      U.card ≤ W.card ∧
      (G.induce (B0 : Set V)).edgeFinset.card ≤ U.card * W.card := by
  classical
  obtain ⟨col⟩ := hbip0
  let U0 : Finset V := B0.filter (fun v => ∃ hv : v ∈ B0, col ⟨v, hv⟩ = 0)
  let W0 : Finset V := B0.filter (fun v => ∃ hv : v ∈ B0, col ⟨v, hv⟩ = 1)
  have hUW0_disj : Disjoint U0 W0 := by
    rw [Finset.disjoint_left]
    intro v hvU hvW
    simp only [U0, W0, Finset.mem_filter] at hvU hvW
    obtain ⟨_, _, h0⟩ := hvU
    obtain ⟨_, _, h1⟩ := hvW
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hUW0_union : U0 ∪ W0 = B0 := by
    ext v
    simp only [U0, W0, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases fin2_cases (col ⟨v, hv⟩) with h0 | h1
      · left; exact ⟨hv, hv, h0⟩
      · right; exact ⟨hv, hv, h1⟩
  have hU0_ind : ∀ u ∈ U0, ∀ v ∈ U0, ¬ G.Adj u v := by
    intro u hu v hv hadj
    simp only [U0, Finset.mem_filter] at hu hv
    obtain ⟨_, huB, hu0⟩ := hu
    obtain ⟨_, hvB, hv0⟩ := hv
    exact col.valid (v := ⟨u, huB⟩) (w := ⟨v, hvB⟩) hadj (hu0.trans hv0.symm)
  have hW0_ind : ∀ u ∈ W0, ∀ v ∈ W0, ¬ G.Adj u v := by
    intro u hu v hv hadj
    simp only [W0, Finset.mem_filter] at hu hv
    obtain ⟨_, huB, hu1⟩ := hu
    obtain ⟨_, hvB, hv1⟩ := hv
    exact col.valid (v := ⟨u, huB⟩) (w := ⟨v, hvB⟩) hadj (hu1.trans hv1.symm)
  have heB0_le : (G.induce (B0 : Set V)).edgeFinset.card ≤ U0.card * W0.card := by
    let U0' : Finset {v : V // v ∈ (B0 : Set V)} := Finset.univ.filter (fun z => col z = 0)
    let W0' : Finset {v : V // v ∈ (B0 : Set V)} := Finset.univ.filter (fun z => col z = 1)
    have hcov' : U0' ∪ W0' = Finset.univ := by
      ext z
      simp only [U0', W0', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases fin2_cases (col z) with h0 | h1
      · left; exact h0
      · right; exact h1
    have hU' : ∀ u ∈ U0', ∀ v ∈ U0', ¬ (G.induce (B0 : Set V)).Adj u v := by
      intro u hu v hv hadj
      simp only [U0', Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact col.valid hadj (hu.trans hv.symm)
    have hW' : ∀ u ∈ W0', ∀ v ∈ W0', ¬ (G.induce (B0 : Set V)).Adj u v := by
      intro u hu v hv hadj
      simp only [W0', Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact col.valid hadj (hu.trans hv.symm)
    have hcU : U0'.card = U0.card := by
      apply Finset.card_bij (fun z _ => z.val)
      · intro z hz
        simp only [U0', Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_filter.mpr ⟨z.2, z.2, hz⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro v hv
        simp only [U0, Finset.mem_filter] at hv
        obtain ⟨hvB, _, h0⟩ := hv
        exact ⟨⟨v, hvB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, rfl⟩
    have hcW : W0'.card = W0.card := by
      apply Finset.card_bij (fun z _ => z.val)
      · intro z hz
        simp only [W0', Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_filter.mpr ⟨z.2, z.2, hz⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro v hv
        simp only [W0, Finset.mem_filter] at hv
        obtain ⟨hvB, _, h1⟩ := hv
        exact ⟨⟨v, hvB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    have hle := card_edgeFinset_bipartite_le (G.induce (B0 : Set V)) U0' W0' hcov' hU' hW'
    rw [hcU, hcW] at hle
    exact hle
  by_cases hle : U0.card ≤ W0.card
  · exact ⟨U0, W0, hUW0_disj, hUW0_union, hU0_ind, hW0_ind, hle, heB0_le⟩
  · refine ⟨W0, U0, hUW0_disj.symm, by rw [Finset.union_comm]; exact hUW0_union,
      hW0_ind, hU0_ind, by omega, ?_⟩
    rw [Nat.mul_comm]
    exact heB0_le

private lemma bip_density_forces_u_gt_n (k u w : ℕ) (hk : 5 ≤ k)
    (hsum_ge : 4 * k ≤ u + w) (hsum_le : u + w ≤ 8 * k + 1)
    (hw_le : w ≤ 3 * k + 1)
    (hdens : (8 * k + 1) * (8 * k) ≤ 6 * (u * w + k * (8 * k + 1 - (u + w)))) :
    2 * k + 1 < u := by
  by_contra hle
  have hstep : u * w + k * (8 * k + 1 - (u + w)) ≤ (2 * k + 1) * (3 * k + 1) + k * (3 * k - 1) := by
    have h3k : 1 ≤ 3 * k := by omega
    zify [hk, hsum_le, h3k]
    have hu : (u : ℤ) ≤ 2 * (k : ℤ) + 1 := by omega
    have hw : (w : ℤ) ≤ 3 * (k : ℤ) + 1 := by omega
    have hwk : (k : ℤ) ≤ (w : ℤ) := by omega
    nlinarith
  have hstrict : 6 * ((2 * k + 1) * (3 * k + 1) + k * (3 * k - 1)) < (8 * k + 1) * (8 * k) := by
    have h3k : 1 ≤ 3 * k := by omega
    zify [hk, h3k]; nlinarith
  omega


private lemma le_sq_of_four_mul_le (e m n : ℕ) (h4 : 4 * e ≤ m * m) (hm : m ≤ 2 * n) :
    e ≤ n * n := by
  have : m * m ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hm hm
  nlinarith

private lemma arith_zero_large (k n : ℕ) (hk : 5 ≤ k) (hnk : n = 2 * k + 1) :
    6 * (k * (4 * n - 4)) < (4 * n - 3) * (4 * n - 4) := by
  subst hnk
  have h1 : 4 * (2 * k + 1) - 4 = 8 * k := by omega
  have h2 : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
  rw [h1, h2]
  nlinarith

private lemma arith_mid_large (k n : ℕ) (hk : 5 ≤ k) (hnk : n = 2 * k + 1) :
    6 * (n * n + k * (2 * n - 1)) < (4 * n - 3) * (4 * n - 4) := by
  subst hnk
  have h1 : 4 * (2 * k + 1) - 4 = 8 * k := by omega
  have h2 : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
  have h3 : 2 * (2 * k + 1) - 1 = 4 * k + 1 := by omega
  rw [h1, h2, h3]
  nlinarith

private lemma arith_two_large (k n : ℕ) (hk : 5 ≤ k) (hnk : n = 2 * k + 1) :
    6 * (n * n + n * n + 2 * k) < (4 * n - 3) * (4 * n - 4) := by
  subst hnk
  have h1 : 4 * (2 * k + 1) - 4 = 8 * k := by omega
  have h2 : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
  rw [h1, h2]
  nlinarith

/- ### Hypotheses and Main Reduction -/

/-- Small non-bipartite 2-connected block density bound:
for odd `n >= 11` and any `C_n`-free 2-connected non-bipartite graph `G` on `Fin m`,
`e(G) <= ((n - 1) / 2) * (m - 1)` when `n <= m <= 2n - 3`, and
`4 * e(G) <= m * m` when `2n - 2 <= m <= 2n`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → Odd n →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      3 ≤ m →
      (∀ v : Fin m, (G.induce {u : Fin m | u ≠ v}).Connected) →
      ¬ G.IsBipartite →
      ¬ (cycleGraph n ⊑ G) →
      (n ≤ m → m ≤ 2 * n - 3 → G.edgeFinset.card ≤ ((n - 1) / 2) * (m - 1)) ∧
      (2 * n - 2 ≤ m → m ≤ 2 * n → 4 * G.edgeFinset.card ≤ m * m)

/-- Dominant 2-connected bipartite block with block-cut attachment map (Missing Theorem 2):
for odd `n >= 11`, any 3-edge-colouring of `K_{4n-3}` with independence floor `(3n - 1) / 2`
containing a colour `i0` with disjoint `i0`-independent sets `U, W` satisfying
`n < |U| <= |W| <= (3n - 1) / 2`, a single-vertex block-cut attachment map `f` from `(U ∪ W)ᶜ`
into `U ∪ W`, and `(4n - 3)(4n - 4) <= 6 * (|U||W| + ((n-1)/2) * (4n - 3 - |U| - |W|))`
must contain a monochromatic `C_n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → Odd n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c →
      (∀ i, ∀ S : Finset (Fin (4 * n - 3)),
        (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ∀ (i0 : Fin 3) (U W : Finset (Fin (4 * n - 3))),
        Disjoint U W →
        (∀ u ∈ U, ∀ v ∈ U, ¬ (c i0).Adj u v) →
        (∀ u ∈ W, ∀ v ∈ W, ¬ (c i0).Adj u v) →
        n < U.card →
        U.card ≤ W.card →
        W.card ≤ (3 * n - 1) / 2 →
        (∃ f : Fin (4 * n - 3) → Fin (4 * n - 3),
          (∀ x ∈ U ∪ W, f x = x) ∧
          (∀ u, u ∉ U ∪ W → f u ∈ U ∪ W) ∧
          (∀ u, u ∉ U ∪ W → ∀ x ∈ U ∪ W, (c i0).Adj u x → f u = x)) →
        (4 * n - 3) * (4 * n - 4) ≤
          6 * (U.card * W.card + ((n - 1) / 2) * (4 * n - 3 - (U.card + W.card))) →
        ∃ i, cycleGraph n ⊑ c i

/-- Dominant 2-connected non-bipartite block of order `>= 2n + 1` (Odd-First H-BRE):
for odd `n >= 11` and `2n + 1 <= m <= 4n - 3`, every 2-connected non-bipartite `C_n`-free
graph `G` on `Fin m` with `alpha(G) <= (3n - 1) / 2` satisfies
`6 * (e(G) + ((n - 1) / 2) * (4n - 3 - m)) < (4n - 3) * (4n - 4)`. -/
def H3 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → Odd n →
    2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u : Fin m | u ≠ v}).Connected) →
      ¬ G.IsBipartite →
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1.H3 := by
  intro hSmall hBipDom hNonBipDom n hn hodd c hc hInd
  classical
  by_contra hNo
  have hNo' : ∀ i : Fin 3, ¬ (cycleGraph n ⊑ c i) := fun i hi => hNo ⟨i, hi⟩
  rcases hodd with ⟨k, hnk⟩
  have hk : 5 ≤ k := by omega
  have hkd : (n - 1) / 2 = k := by omega
  -- Step 1: Pigeonhole to pick the densest colour class i0
  have htop_sub : (⊤ : SimpleGraph (Fin (4 * n - 3))).edgeFinset ⊆
      Finset.univ.biUnion (fun i : Fin 3 => (c i).edgeFinset) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      have htop : (⊤ : SimpleGraph (Fin (4 * n - 3))).Adj x y := he
      rw [hc.1, SimpleGraph.iSup_adj] at htop
      obtain ⟨i, hi⟩ := htop
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_edgeFinset.mpr hi⟩
  have hsum_edges : (⊤ : SimpleGraph (Fin (4 * n - 3))).edgeFinset.card ≤
      ∑ i : Fin 3, (c i).edgeFinset.card :=
    (Finset.card_le_card htop_sub).trans Finset.card_biUnion_le
  have htop_card : 2 * (⊤ : SimpleGraph (Fin (4 * n - 3))).edgeFinset.card =
      (4 * n - 3) * (4 * n - 4) := by
    have h := twice_edges_top_eq (V := Fin (4 * n - 3))
    simp only [Fintype.card_fin] at h
    have h4 : 4 * n - 3 - 1 = 4 * n - 4 := by omega
    rw [h4] at h
    exact h
  have hex_i0 : ∃ i0 : Fin 3, (4 * n - 3) * (4 * n - 4) ≤ 6 * (c i0).edgeFinset.card := by
    by_contra hall
    have hlt : ∀ i : Fin 3, 6 * (c i).edgeFinset.card < (4 * n - 3) * (4 * n - 4) := by
      intro i
      by_contra hge
      exact hall ⟨i, Nat.le_of_not_lt hge⟩
    rw [Fin.sum_univ_three] at hsum_edges
    have h0 := hlt 0
    have h1 := hlt 1
    have h2 := hlt 2
    omega
  obtain ⟨i0, hi0⟩ := hex_i0
  let G := c i0
  have hG_no : ¬ (cycleGraph n ⊑ G) := hNo' i0
  have hG_ind : ∀ S : Finset (Fin (4 * n - 3)),
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2 := hInd i0
  -- Step 2: Block-cut decomposition with exterior attachment map
  obtain ⟨Bs, hblk, hvsum, hesum, hatt⟩ :=
    block_cut_decomp_attach (4 * n - 3) G (by simp) (by omega)
  -- Step 3: Per-block density bounds
  have hsmall_bound : ∀ B ∈ Bs, B.card ≤ 2 * n - 3 →
      (G.induce (B : Set (Fin (4 * n - 3)))).edgeFinset.card ≤ k * (B.card - 1) := by
    intro B hB hB_le
    have hB2 : 2 ≤ B.card := card_ge_two_of_isBlock (hblk B hB)
    by_cases hbip : (G.induce (B : Set (Fin (4 * n - 3)))).IsBipartite
    · have h4 := four_mul_edges_le_sq_of_isBipartite (G.induce (B : Set (Fin (4 * n - 3)))) hbip
      have hcardB : Fintype.card ↑(B : Set (Fin (4 * n - 3))) = B.card := by simp [Fintype.card_coe]
      rw [hcardB] at h4
      have hdiv : (G.induce (B : Set (Fin (4 * n - 3)))).edgeFinset.card ≤ B.card * B.card / 4 := by omega
      exact hdiv.trans (sq_div_four_le_linear k B.card (by omega) hB2 (by omega))
    · by_cases hlt_n : B.card < n
      · have hcomp := twice_edges_le_complete (G.induce (B : Set (Fin (4 * n - 3))))
        have hcardB : Fintype.card ↑(B : Set (Fin (4 * n - 3))) = B.card := by simp [Fintype.card_coe]
        rw [hcardB] at hcomp
        have hle2k : B.card ≤ 2 * k := by omega
        have hmul : B.card * (B.card - 1) ≤ 2 * (k * (B.card - 1)) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hle2k
        omega
      · have hB3 : 3 ≤ B.card := by omega
        have h2c : IsTwoConnectedOn G B := by
          rcases hblk B hB with ⟨h2, _⟩ | h2c
          · omega
          · exact h2c
        obtain ⟨GB, hdec, hed, hcopy, hconn, hnb, _⟩ := transfer_to_fin G B
        have hGB_no : ¬ (cycleGraph n ⊑ GB) := fun hc => hG_no (hcopy n hc)
        have hbd := (hSmall n B.card hn ⟨k, hnk⟩ GB hB3 (hconn h2c) (hnb hbip) hGB_no).1 (by omega) hB_le
        rw [hkd] at hbd
        omega
  have hmid_bound : ∀ B ∈ Bs, 2 * n - 2 ≤ B.card → B.card ≤ 2 * n →
      4 * (G.induce (B : Set (Fin (4 * n - 3)))).edgeFinset.card ≤ B.card * B.card := by
    intro B hB hB_ge hB_le
    by_cases hbip : (G.induce (B : Set (Fin (4 * n - 3)))).IsBipartite
    · have h4 := four_mul_edges_le_sq_of_isBipartite (G.induce (B : Set (Fin (4 * n - 3)))) hbip
      have hcardB : Fintype.card ↑(B : Set (Fin (4 * n - 3))) = B.card := by simp [Fintype.card_coe]
      rw [hcardB] at h4; exact h4
    · have hB3 : 3 ≤ B.card := by omega
      have h2c : IsTwoConnectedOn G B := by
        rcases hblk B hB with ⟨h2, _⟩ | h2c
        · omega
        · exact h2c
      obtain ⟨GB, hdec, hed, hcopy, hconn, hnb, _⟩ := transfer_to_fin G B
      have hGB_no : ¬ (cycleGraph n ⊑ GB) := fun hc => hG_no (hcopy n hc)
      have hbd := (hSmall n B.card hn ⟨k, hnk⟩ GB hB3 (hconn h2c) (hnb hbip) hGB_no).2 hB_ge hB_le
      omega
  -- Step 4: Partition blocks into large (|B| >= 2n - 2) and small (|B| <= 2n - 3)
  let p : Finset (Fin (4 * n - 3)) → Bool := fun B => decide (2 * n - 2 ≤ B.card)
  let fv : Finset (Fin (4 * n - 3)) → ℕ := fun B => B.card - 1
  let fe : Finset (Fin (4 * n - 3)) → ℕ := fun B => (G.induce (B : Set (Fin (4 * n - 3)))).edgeFinset.card
  let large := Bs.filter p
  let small := Bs.filter (fun B => !p B)
  have hpart_v : (Bs.map fv).sum = (large.map fv).sum + (small.map fv).sum :=
    list_sum_partition Bs p fv
  have hpart_e : (Bs.map fe).sum = (large.map fe).sum + (small.map fe).sum :=
    list_sum_partition Bs p fe
  have hvsum' : (Bs.map fv).sum ≤ 4 * n - 4 := by
    have h1 : (Bs.map fv).sum = (Bs.map (fun B => B.card - 1)).sum := rfl
    omega
  have hesum' : (c i0).edgeFinset.card = (Bs.map fe).sum := hesum
  have hi0' : (4 * n - 3) * (4 * n - 4) ≤ 6 * (Bs.map fe).sum := by
    rw [← hesum']; exact hi0
  have hsmall_sum : (small.map fe).sum ≤ k * (small.map fv).sum := by
    apply list_sum_le_mul
    intro B hB
    rw [List.mem_filter] at hB
    have hnot : ¬ (2 * n - 2 ≤ B.card) := by simpa [p] using hB.2
    exact hsmall_bound B hB.1 (by omega)
  -- Case split on the number of large blocks
  cases hlarge : large with
  | nil =>
    have hv_small : (small.map fv).sum ≤ 4 * n - 4 := by
      rw [hlarge] at hpart_v
      simp only [List.map_nil, List.sum_nil, Nat.zero_add] at hpart_v
      omega
    have he_small : (Bs.map fe).sum ≤ k * (4 * n - 4) := by
      rw [hlarge] at hpart_e
      simp only [List.map_nil, List.sum_nil, Nat.zero_add] at hpart_e
      have hmul : k * (small.map fv).sum ≤ k * (4 * n - 4) :=
        Nat.mul_le_mul_left k hv_small
      omega
    have hcontra : 6 * (k * (4 * n - 4)) < (4 * n - 3) * (4 * n - 4) :=
      arith_zero_large k n hk hnk
    omega
  | cons B0 rest =>
    cases rest with
    | nil =>
      -- Exactly one large block B0 with |B0| >= 2n - 2
      have hB0_mem : B0 ∈ large := by rw [hlarge]; exact List.mem_cons_self ..
      rw [List.mem_filter] at hB0_mem
      have hB0_in : B0 ∈ Bs := hB0_mem.1
      have hB0_ge : 2 * n - 2 ≤ B0.card := by simpa [p] using hB0_mem.2
      have hB0_le_N : B0.card ≤ 4 * n - 3 := by
        have := Finset.card_le_univ B0
        simpa using this
      have hv_small : (small.map fv).sum ≤ 4 * n - 3 - B0.card := by
        rw [hlarge] at hpart_v
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hpart_v
        change (Bs.map fv).sum = (B0.card - 1) + (small.map fv).sum at hpart_v
        omega
      have he_tot : (Bs.map fe).sum ≤
          (G.induce (B0 : Set (Fin (4 * n - 3)))).edgeFinset.card + k * (4 * n - 3 - B0.card) := by
        rw [hlarge] at hpart_e
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hpart_e
        change (Bs.map fe).sum = (G.induce (B0 : Set (Fin (4 * n - 3)))).edgeFinset.card + (small.map fe).sum at hpart_e
        have hmul : k * (small.map fv).sum ≤ k * (4 * n - 3 - B0.card) :=
          Nat.mul_le_mul_left k hv_small
        omega
      have hB0_dens : (4 * n - 3) * (4 * n - 4) ≤
          6 * ((G.induce (B0 : Set (Fin (4 * n - 3)))).edgeFinset.card + k * (4 * n - 3 - B0.card)) := by
        omega
      by_cases hbip0 : (G.induce (B0 : Set (Fin (4 * n - 3)))).IsBipartite
      · -- Dominant bipartite block -> Missing Theorem 2 (H2)
        obtain ⟨U, W, hUW_disj, hUW_eq, hU_ind, hW_ind, hU_le_W, he_UW⟩ :=
          extract_bipartite_parts G B0 hbip0
        have hW_cap : W.card ≤ (3 * n - 1) / 2 := hG_ind W hW_ind
        have hcard_B0 : U.card + W.card = B0.card := by
          rw [← Finset.card_union_of_disjoint hUW_disj, hUW_eq]
        have hdens_UW : (4 * n - 3) * (4 * n - 4) ≤
            6 * (U.card * W.card + ((n - 1) / 2) * (4 * n - 3 - (U.card + W.card))) := by
          rw [hkd, hcard_B0]
          omega
        have hU_gt_n : n < U.card := by
          have h4n3 : 4 * n - 3 = 8 * k + 1 := by omega
          have h4n4 : 4 * n - 4 = 8 * k := by omega
          have hdens_k : (8 * k + 1) * (8 * k) ≤ 6 * (U.card * W.card + k * (8 * k + 1 - (U.card + W.card))) := by
            rw [← h4n3, ← h4n4, ← hkd]; exact hdens_UW
          have hlt := bip_density_forces_u_gt_n k U.card W.card hk (by omega) (by omega) (by omega) hdens_k
          omega
        have hatt_UW : ∃ f : Fin (4 * n - 3) → Fin (4 * n - 3),
            (∀ x ∈ U ∪ W, f x = x) ∧
            (∀ u, u ∉ U ∪ W → f u ∈ U ∪ W) ∧
            (∀ u, u ∉ U ∪ W → ∀ x ∈ U ∪ W, (c i0).Adj u x → f u = x) := by
          rw [hUW_eq]
          exact hatt B0 hB0_in
        exact hNo (hBipDom n hn ⟨k, hnk⟩ c hc hInd i0 U W hUW_disj hU_ind hW_ind
          hU_gt_n hU_le_W hW_cap hatt_UW hdens_UW)
      · -- Dominant non-bipartite block
        by_cases hB0_le2n : B0.card ≤ 2 * n
        · have h4 := hmid_bound B0 hB0_in hB0_ge hB0_le2n
          have heB0 : (G.induce (B0 : Set (Fin (4 * n - 3)))).edgeFinset.card ≤ n * n :=
            le_sq_of_four_mul_le _ B0.card n h4 hB0_le2n
          have h2 : 4 * n - 3 - B0.card ≤ 2 * n - 1 := by omega
          have h3 : k * (4 * n - 3 - B0.card) ≤ k * (2 * n - 1) := Nat.mul_le_mul_left k h2
          have h4' : 6 * (n * n + k * (2 * n - 1)) < (4 * n - 3) * (4 * n - 4) :=
            arith_mid_large k n hk hnk
          have htot : (G.induce (B0 : Set (Fin (4 * n - 3)))).edgeFinset.card + k * (4 * n - 3 - B0.card) ≤
              n * n + k * (2 * n - 1) := by omega
          omega
        · -- |B0| >= 2n + 1 -> Odd-First H-BRE (H3)
          have hB0_2c : IsTwoConnectedOn G B0 := by
            rcases hblk B0 hB0_in with ⟨h2, _⟩ | h2c
            · omega
            · exact h2c
          obtain ⟨GB, hdec, hed, hcopy, hconn, hnb, hind⟩ := transfer_to_fin G B0
          have hGB_no : ¬ (cycleGraph n ⊑ GB) := fun hc => hG_no (hcopy n hc)
          have hlt := hNonBipDom n B0.card hn ⟨k, hnk⟩ (by omega) hB0_le_N
            GB (hconn hB0_2c) (hnb hbip0) (hind ((3 * n - 1) / 2) hG_ind) hGB_no
          rw [hkd, hed] at hlt
          omega
    | cons B1 rest2 =>
      cases rest2 with
      | nil =>
        -- Exactly two large blocks B0, B1 with |B0|, |B1| >= 2n - 2
        have hB0_mem : B0 ∈ large := by rw [hlarge]; exact List.mem_cons_self ..
        have hB1_mem : B1 ∈ large := by rw [hlarge]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        rw [List.mem_filter] at hB0_mem hB1_mem
        have hB0_ge : 2 * n - 2 ≤ B0.card := by simpa [p] using hB0_mem.2
        have hB1_ge : 2 * n - 2 ≤ B1.card := by simpa [p] using hB1_mem.2
        rw [hlarge] at hpart_v hpart_e
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hpart_v hpart_e
        change (Bs.map fv).sum = (B0.card - 1) + (B1.card - 1) + (small.map fv).sum at hpart_v
        change (Bs.map fe).sum = (G.induce (B0 : Set (Fin (4 * n - 3)))).edgeFinset.card + (G.induce (B1 : Set (Fin (4 * n - 3)))).edgeFinset.card + (small.map fe).sum at hpart_e
        have hB0_le2n : B0.card ≤ 2 * n := by omega
        have hB1_le2n : B1.card ≤ 2 * n := by omega
        have hv_small : (small.map fv).sum ≤ 2 := by omega
        have h4_0 := hmid_bound B0 hB0_mem.1 hB0_ge hB0_le2n
        have h4_1 := hmid_bound B1 hB1_mem.1 hB1_ge hB1_le2n
        have he0 : (G.induce (B0 : Set (Fin (4 * n - 3)))).edgeFinset.card ≤ n * n :=
          le_sq_of_four_mul_le _ B0.card n h4_0 hB0_le2n
        have he1 : (G.induce (B1 : Set (Fin (4 * n - 3)))).edgeFinset.card ≤ n * n :=
          le_sq_of_four_mul_le _ B1.card n h4_1 hB1_le2n
        have hsmall_le : (small.map fe).sum ≤ 2 * k := by
          have hmul : k * (small.map fv).sum ≤ k * 2 := Nat.mul_le_mul_left k hv_small
          omega
        have hstrict : 6 * (n * n + n * n + 2 * k) < (4 * n - 3) * (4 * n - 4) :=
          arith_two_large k n hk hnk
        have htot : (Bs.map fe).sum ≤ n * n + n * n + 2 * k := by omega
        omega
      | cons B2 rest3 =>
        -- Three or more large blocks: impossible since 3 * (2n - 3) > 4n - 4
        have hB0_mem : B0 ∈ large := by rw [hlarge]; exact List.mem_cons_self ..
        have hB1_mem : B1 ∈ large := by rw [hlarge]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hB2_mem : B2 ∈ large := by rw [hlarge]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [List.mem_filter] at hB0_mem hB1_mem hB2_mem
        have hB0_ge : 2 * n - 2 ≤ B0.card := by simpa [p] using hB0_mem.2
        have hB1_ge : 2 * n - 2 ≤ B1.card := by simpa [p] using hB1_mem.2
        have hB2_ge : 2 * n - 2 ≤ B2.card := by simpa [p] using hB2_mem.2
        rw [hlarge] at hpart_v
        simp only [List.map_cons, List.sum_cons] at hpart_v
        change (Bs.map fv).sum = (B0.card - 1) + ((B1.card - 1) + ((B2.card - 1) + (rest3.map fv).sum)) + (small.map fv).sum at hpart_v
        omega

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1
