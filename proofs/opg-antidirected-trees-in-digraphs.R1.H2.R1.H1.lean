import OMAReductions.R_opg_antidirected_trees_in_digraphs_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic

-- Adapted from the Apache-2.0 open batch PR #183300 by zxcipo753.

open Finset OMA.S_opg_antidirected_trees_in_digraphs

private def arcs {V : Type} (r : V → V → Prop) [DecidableRel r]
    (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p => r p.1 p.2)).card

private lemma arcs_rows {V : Type} (r : V → V → Prop) [DecidableRel r]
    (A B : Finset V) :
    arcs r A B = ∑ x ∈ A, (B.filter (r x)).card := by
  unfold arcs
  simp only [Finset.card_filter, Finset.sum_product]

private lemma arcs_cols {V : Type} (r : V → V → Prop) [DecidableRel r]
    (A B : Finset V) :
    arcs r A B = ∑ y ∈ B, (A.filter (fun x => r x y)).card := by
  rw [arcs_rows]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Prune the two copies of the host independently by choosing a smallest
induced bipartite subgraph with positive edge surplus. -/
private lemma prune {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) [DecidableRel r] (a b : ℕ)
    (h : (b - 1) * Fintype.card V + (a - 1) * Fintype.card V <
      arcs r univ univ) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, b ≤ (B.filter (r x)).card) ∧
      ∀ y ∈ B, a ≤ (A.filter (fun x => r x y)).card := by
  let P (m : ℕ) := ∃ A B : Finset V, A.card + B.card = m ∧
    (b - 1) * A.card + (a - 1) * B.card < arcs r A B
  have hex : ∃ m, P m := ⟨_, univ, univ, rfl, by simpa using h⟩
  obtain ⟨A, B, heq, hgood⟩ := Nat.find_spec hex
  have pos : 0 < arcs r A B := by omega
  obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp pos
  have hxy' := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
  refine ⟨A, B, ⟨x, hxy'.1⟩, ⟨y, hxy'.2⟩, ?_, ?_⟩
  · intro x hx
    by_contra! hdeg
    have hcard := Finset.card_erase_add_one hx
    have hbudget : (b - 1) * A.card = (b - 1) * (A.erase x).card + (b - 1) := by
      rw [← hcard, Nat.mul_add, Nat.mul_one]
    have hedge : arcs r (A.erase x) B + (B.filter (r x)).card = arcs r A B := by
      simp only [arcs_rows]
      exact Finset.sum_erase_add _ _ hx
    have hsmall : P ((A.erase x).card + B.card) := by
      refine ⟨A.erase x, B, rfl, ?_⟩
      omega
    have := Nat.find_min' hex hsmall
    omega
  · intro y hy
    by_contra! hdeg
    have hcard := Finset.card_erase_add_one hy
    have hbudget : (a - 1) * B.card = (a - 1) * (B.erase y).card + (a - 1) := by
      rw [← hcard, Nat.mul_add, Nat.mul_one]
    have hedge : arcs r A (B.erase y) + (A.filter (fun x => r x y)).card = arcs r A B := by
      simp only [arcs_cols]
      exact Finset.sum_erase_add _ _ hy
    have hsmall : P (A.card + (B.erase y).card) := by
      refine ⟨A, B.erase y, rfl, ?_⟩
      omega
    have := Nat.find_min' hex hsmall
    omega

private def sideSize {U : Type} [Fintype U] (c : U → Bool) (i : Bool) : ℕ :=
  (univ.filter (fun x => c x = i)).card

private lemma sideSize_delete {U : Type} [Fintype U] [DecidableEq U]
    (c : U → Bool) (v : U) (i : Bool) :
    sideSize (fun x : {x : U // x ≠ v} => c x.val) i +
      (if c v = i then 1 else 0) = sideSize c i := by
  classical
  let S := univ.filter fun x : U => c x = i
  have bim : (univ.filter (fun x : {x : U // x ≠ v} => c x.val = i)).image Subtype.val =
      S.erase v := by
    ext x
    simp [S, and_comm]
  have hs : (S.erase v).card = sideSize (fun x : {x : U // x ≠ v} => c x.val) i := by
    rw [← bim, Finset.card_image_of_injective _ Subtype.val_injective]
    rfl
  change _ = S.card
  rw [← hs]
  by_cases hi : c v = i
  · simp only [hi, if_true]
    exact Finset.card_erase_add_one (by simp [S, hi])
  · simp [hi, S]

/-- Add a leaf at a fresh neighbor on its prescribed side. The vertex labels
can be reused only across the two sides. -/
private lemma embed_tree {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) [DecidableRel r] (A B : Finset V)
    (ha : A.Nonempty) (hb : B.Nonempty) (a b : ℕ)
    (hOut : ∀ x ∈ A, b ≤ (B.filter (r x)).card)
    (hIn : ∀ y ∈ B, a ≤ (A.filter (fun x => r x y)).card)
    (n : ℕ) : ∀ (U : Type) [Fintype U] [DecidableEq U], Fintype.card U = n →
    ∀ (s : U → U → Prop) (c : U → Bool), (SimpleGraph.fromRel s).IsTree →
    (∀ x y, s x y → c x = true ∧ c y = false) →
    sideSize c true ≤ a → sideSize c false ≤ b →
    ∃ f : U → V, (∀ x, f x ∈ if c x then A else B) ∧
      (∀ x y, s x y → r (f x) (f y)) ∧
      (∀ x y, c x = c y → f x = f y → x = y) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ hn s c htree hcolor hA hB
    let G := SimpleGraph.fromRel s
    rcases subsingleton_or_nontrivial U with hsub | hnon
    · obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      refine ⟨fun u => if c u then x else y, ?_, ?_, fun u v _ _ => hsub.elim u v⟩
      · intro u
        by_cases he : c u = true <;> simp [he, hx, hy]
      · intro u v huv
        exact (by simpa [hsub.elim u v] using hcolor u v huv : False).elim
    · letI : Nontrivial U := hnon
      obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      let W := {u : U // u ≠ v}
      let s' (x y : W) := s x.val y.val
      let c' (x : W) := c x.val
      have hcard : Fintype.card W < n := by
        have hu := Fintype.card_subtype_compl (fun u : U => u = v)
        have he : Fintype.card {u : U // u = v} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun u => Subtype.ext u.property⟩
        rw [he, hn] at hu
        have hh : 0 < n := by rw [← hn]; exact Fintype.card_pos
        change Fintype.card W < n
        simpa [W, hu] using (Nat.sub_lt hh (by decide : 0 < 1))
      have hGraph :
          SimpleGraph.fromRel s' = G.induce ({v}ᶜ : Set U) := by
        ext x y
        change (SimpleGraph.fromRel s').Adj x y ↔ G.Adj x.val y.val
        simp [G, s', SimpleGraph.fromRel_adj, Subtype.coe_inj]
      have htree' : (SimpleGraph.fromRel s').IsTree := by
        rw [hGraph]
        exact ⟨htree.connected.induce_compl_singleton_of_degree_eq_one hv,
          htree.isAcyclic.induce _⟩
      have hside (i : Bool) := sideSize_delete c v i
      obtain ⟨g, hgmem, hgedge, hginj⟩ := ih _ hcard W rfl s' c' htree'
        (fun x y h => hcolor _ _ h)
        (by have ht := hside true; change sideSize c' true + _ = _ at ht; omega)
        (by have ht := hside false; change sideSize c' false + _ = _ at ht; omega)
      let w' : W := ⟨w, hw.ne'⟩
      let used := (univ.filter (fun x : W => c' x = c v)).image g
      have hused : used.card < if c v then a else b := by
        have hle : used.card ≤ sideSize c' (c v) := Finset.card_image_le
        have hd : sideSize c' (c v) + 1 = sideSize c (c v) := by
          simpa [c', W] using hside (c v)
        cases hdv : c v with
        | false => simp [hdv] at hle hd ⊢; omega
        | true => simp [hdv] at hle hd ⊢; omega
      have hcases : s v w ∨ s w v := (SimpleGraph.fromRel_adj _ _ _).mp hw |>.2
      have hchoose : ∃ z, z ∉ used ∧ z ∈ (if c v then A else B) ∧
          (s v w → r z (g w')) ∧ (s w v → r (g w') z) := by
        cases hvcolor : c v with
        | false =>
          have hArc : s w v := hcases.resolve_left (fun q => by
            have hh := (hcolor v w q).1
            simp [hvcolor] at hh)
          have hwcolor := (hcolor _ _ hArc).1
          have hm : g w' ∈ A := by simpa [c', w', hwcolor] using hgmem w'
          have hN := hOut _ hm
          have hlt : used.card < (B.filter (r (g w'))).card := by simp [hvcolor] at hused; omega
          obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          have hz' := Finset.mem_filter.mp hz.1
          refine ⟨z, hz.2, by simpa [hvcolor] using hz'.1, ?_, fun _ => hz'.2⟩
          intro q
          have := (hcolor _ _ q).1
          simp [hvcolor] at this
        | true =>
          have hArc : s v w := hcases.resolve_right (fun q => by
            have hh := (hcolor w v q).2
            simp [hvcolor] at hh)
          have hwcolor := (hcolor _ _ hArc).2
          have hm : g w' ∈ B := by simpa [c', w', hwcolor] using hgmem w'
          have hN := hIn _ hm
          have hlt : used.card < (A.filter (fun x => r x (g w'))).card := by simp [hvcolor] at hused; omega
          obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          have hz' := Finset.mem_filter.mp hz.1
          refine ⟨z, hz.2, by simpa [hvcolor] using hz'.1, fun _ => hz'.2, ?_⟩
          intro q
          have := (hcolor _ _ q).2
          simp [hvcolor] at this
      obtain ⟨z, hz, hzmem, hzout, hzin⟩ := hchoose
      let f (x : U) := if hx : x = v then z else g ⟨x, hx⟩
      have fv : f v = z := by simp [f]
      have felse (x : W) : f x.val = g x := by simp [f, x.property]
      have hnew (x : W) (he : c x.val = c v) : g x ≠ z := fun eq =>
        hz (Finset.mem_image.mpr ⟨x, by simp [c', he], eq⟩)
      refine ⟨f, ?_, ?_, ?_⟩
      · intro x
        by_cases hx : x = v
        · simpa [hx, fv] using hzmem
        · exact felse ⟨x, hx⟩ ▸ hgmem ⟨x, hx⟩
      · intro x y hxy
        by_cases hx : x = v
        · subst x
          have hy : y ≠ v := fun e => by
            subst y
            have := hcolor _ _ hxy
            simp_all
          have hyw : y = w := huniq y ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨Ne.symm hy, Or.inl hxy⟩)
          subst y
          rw [fv, felse w']
          exact hzout hxy
        · by_cases hy : y = v
          · subst y
            have hxw : x = w := huniq x ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨Ne.symm hx, Or.inr hxy⟩)
            subst x
            rw [fv, felse w']
            exact hzin hxy
          · rw [felse (⟨x, hx⟩ : W), felse (⟨y, hy⟩ : W)]
            exact hgedge _ _ hxy
      · intro x y hcol heq
        by_cases hx : x = v <;> by_cases hy : y = v
        · exact hx.trans hy.symm
        · subst x
          rw [fv, felse (⟨y, hy⟩ : W)] at heq
          exact (hnew ⟨y, hy⟩ hcol.symm heq.symm).elim
        · subst y
          rw [felse (⟨x, hx⟩ : W), fv] at heq
          exact (hnew ⟨x, hx⟩ hcol heq).elim
        · rw [felse (⟨x, hx⟩ : W), felse (⟨y, hy⟩ : W)] at heq
          exact congrArg Subtype.val (hginj ⟨x, hx⟩ ⟨y, hy⟩ hcol heq)

theorem OMA.solution : OMA.R_opg_antidirected_trees_in_digraphs_R1_H2_R1.H1 := by
  classical
  intro V _ _ D _ k hk hh T hT
  let c (x : Fin k) := decide (∃ u, T.Adj x u)
  have color (x y : Fin k) (hxy : T.Adj x y) : c x = true ∧ c y = false := by
    have hn : ¬ ∃ u, T.Adj y u := by
      intro ⟨u, hu⟩
      rcases hT.2.2 y with hy | hy
      · exact hy _ hxy
      · exact hy _ hu
    simp [c, show ∃ u, T.Adj x u from ⟨y, hxy⟩, hn]
  let a := sideSize c true
  let b := sideSize c false
  have hab : a + b = k := by
    have he := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun x => c x = true)
    simpa [a, b, sideSize, Bool.not_eq_true] using he
  have edges : ∃ x y : Fin k, T.Adj x y := by
    obtain ⟨p⟩ := hT.2.1.connected (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩
    cases p with
    | cons h _ =>
      rcases (SimpleGraph.fromRel_adj _ _ _).mp h |>.2 with h | h
      · exact ⟨_, _, h⟩
      · exact ⟨_, _, h⟩
  obtain ⟨x, y, he⟩ := edges
  have ha : 0 < a := Finset.card_pos.mpr ⟨x, by simp [(color x y he).1]⟩
  have hb : 0 < b := Finset.card_pos.mpr ⟨y, by simp [(color x y he).2]⟩
  have heq : (b - 1) + (a - 1) = k - 2 := by omega
  have hh' : (b - 1) * Fintype.card V + (a - 1) * Fintype.card V <
      arcs D.Adj univ univ := by
    rw [← Nat.add_mul, heq]
    simpa [arcs, Finset.univ_product_univ] using hh
  obtain ⟨A, B, hA, hB, hOut, hIn⟩ := prune D.Adj a b hh'
  obtain ⟨f, _, hf, inj⟩ := embed_tree D.Adj A B hA hB a b hOut hIn k
    (Fin k) (Fintype.card_fin _) T.Adj c hT.2.1 color le_rfl le_rfl
  refine ⟨f, hf, ?_⟩
  intro x y hcol eq
  exact inj x y (by simp [c, hcol]) eq
