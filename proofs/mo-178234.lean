import OMAStatements.S_mo_178234
import Mathlib

namespace OMA.S_mo_178234

/-!
A finite prefix may be built by adding one minimal eligible graph at a time.
To keep the prescribed order type, we embed each order into the other by
skipping finitely many entries. Both orders have successors everywhere,
since a larger complete graph contains the given graph as a proper minor.
-/

theorem vertices_mk {n : ℕ} (G : SimpleGraph (Fin n)) : vertices (mkGraph G) = n := rfl

theorem arcs_mk {n : ℕ} (G : SimpleGraph (Fin n)) :
    arcs (mkGraph G) = Nat.card {p : Fin n × Fin n // G.Adj p.1 p.2} := rfl

-- Choose one vertex from each branch and one witnessing arc for each arc of H.
-- Equality in both bounds makes both injections bijective, so that the
-- branches are singletons and every arc of G appears in the model.
private theorem step_counts {x y : Graph} (h : MinorStep x y) :
    vertices x ≤ vertices y ∧ arcs x ≤ arcs y ∧
    vertices x + arcs x < vertices y + arcs y := by
  rcases h with ⟨hne, n, m, H, G, rfl, rfl, B, hc, hd, he⟩
  have uniq {i j : Fin n} {z : Fin m} (hi : z ∈ B i) (hj : z ∈ B j) : i = j :=
    Classical.byContradiction fun h => Set.disjoint_left.mp (hd i j h) hi hj
  have hB (i : Fin n) : (B i).Nonempty := by
    obtain ⟨z⟩ := (hc i).nonempty
    exact ⟨z, z.property⟩
  choose f hf using hB
  have fi : Function.Injective f := by
    intro i j hij
    apply uniq (hf i)
    rw [hij]
    exact hf j
  have hv : n ≤ m := by simpa using Fintype.card_le_of_injective f fi
  let A := {p : Fin n × Fin n // H.Adj p.1 p.2}
  let D := {q : Fin m × Fin m // G.Adj q.1 q.2}
  have lift (p : A) : ∃ q : D, q.val.1 ∈ B p.val.1 ∧ q.val.2 ∈ B p.val.2 := by
    obtain ⟨u, hu, v, hv', huv⟩ := he _ _ p.property
    exact ⟨⟨(u, v), huv⟩, hu, hv'⟩
  choose φ hφ using lift
  have φi : Function.Injective φ := by
    intro p q hpq
    have hp := hφ p
    rw [hpq] at hp
    exact Subtype.ext (Prod.ext (uniq hp.1 (hφ q).1) (uniq hp.2 (hφ q).2))
  have ha := Nat.card_le_card_of_injective φ φi
  refine ⟨hv, ha, ?_⟩
  change n + Nat.card A < m + Nat.card D
  by_contra hle
  have fb := fi.bijective_of_nat_card_le (by rw [Nat.card_fin, Nat.card_fin]; omega)
  have φb := φi.bijective_of_nat_card_le (by omega)
  have single {i : Fin n} {z : Fin m} (hz : z ∈ B i) : f i = z := by
    obtain ⟨j, rfl⟩ := fb.2 z
    rw [uniq hz (hf j)]
  apply hne
  apply Quotient.sound
  change Nonempty (SimpleGraph.Iso H G)
  refine ⟨{ toEquiv := Equiv.ofBijective f fb, map_rel_iff' := ?_ }⟩
  intro i j
  change G.Adj (f i) (f j) ↔ H.Adj i j
  constructor
  · intro hij
    obtain ⟨p, hp⟩ := φb.2 ⟨(f i, f j), hij⟩
    have ht := hφ p
    rw [hp] at ht
    rw [uniq (hf i) ht.1, uniq (hf j) ht.2]
    exact p.property
  · intro hij
    obtain ⟨u, hu, v, hv', huv⟩ := he i j hij
    rw [single hu, single hv']
    exact huv

theorem proper_counts {x y : Graph} (h : ProperMinor x y) :
    vertices x ≤ vertices y ∧ arcs x ≤ arcs y ∧
    vertices x + arcs x < vertices y + arcs y := by
  induction h with
  | single h => exact step_counts h
  | tail _ h ih =>
    obtain ⟨hv, ha, hs⟩ := step_counts h
    exact ⟨ih.1.trans hv, ih.2.1.trans ha, ih.2.2.trans hs⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/reductions/opg-high-connectivity-no-k-n.R1.lean#L51-L57 (via LTS Wiki)
lemma induce_singleton_connected {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨v, rfl⟩⟩⟩
  have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
    (Set.mem_singleton_iff.mp b.2).symm)
  rw [hab]

/-- The complete graph with one more vertex admits singleton branch sets. -/
theorem minor_larger (x : Graph) : ∃ y, ProperMinor x y := by
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨n,G⟩ := p
    let H := (⊤ : SimpleGraph (Fin (n + 1)))
    refine ⟨mkGraph H, Relation.TransGen.single ?_⟩
    refine ⟨?_,n,n+1,G,H,rfl,rfl,fun i => {i.castSucc},?_,?_,?_⟩
    · intro h
      have hn : n = n + 1 := congrArg vertices h
      omega
    · exact fun i => induce_singleton_connected H i.castSucc
    · exact fun i j h => Set.disjoint_singleton.mpr ((Fin.castSucc_injective n).ne h)
    · exact fun i j h => ⟨i.castSucc,rfl,j.castSucc,rfl,
        (SimpleGraph.top_adj _ _).mpr ((Fin.castSucc_injective n).ne h.ne)⟩

theorem minor_finite (x : Graph) : {y | ProperMinor y x}.Finite := by
  let P := Σ n : Fin (vertices x + 1), SimpleGraph (Fin n.val)
  let f : P → Graph := fun p => mkGraph p.2
  refine (Set.finite_range f).subset ?_
  rintro y hy
  have h := (proper_counts hy).1
  induction y using Quotient.inductionOn with
  | _ p =>
    obtain ⟨n,G⟩ := p
    exact ⟨⟨⟨n,Nat.lt_succ_of_le h⟩,G⟩,rfl⟩

/-- Distinct edgeless graphs provide arbitrarily many positions before x. -/
theorem minor_avoiding {x : Graph} (hx : 0 < arcs x) :
    {y | x ≠ y ∧ ¬ ProperMinor x y}.Infinite := by
  let f (n : ℕ) := mkGraph (⊥ : SimpleGraph (Fin n))
  have hf : Function.Injective f := fun _ _ h => congrArg vertices h
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨n,rfl⟩
  have hz : arcs (f n) = 0 := by
    change Nat.card {p : Fin n × Fin n // (⊥ : SimpleGraph (Fin n)).Adj p.1 p.2} = 0
    have : IsEmpty {p : Fin n × Fin n // (⊥ : SimpleGraph (Fin n)).Adj p.1 p.2} :=
      ⟨fun p => p.property⟩
    simp
  exact ⟨fun e => (ne_of_gt hx) ((congrArg arcs e).trans hz),
    fun h => (not_le_of_gt hx) ((proper_counts h).2.1.trans hz.le)⟩

theorem finiteGraphClass_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    (a b : V) (h : G.Adj a b) : 0 < arcs (finiteGraphClass G) := by
  let e := Fintype.equivFin V
  change 0 < Nat.card {p : Fin (Fintype.card V) × Fin (Fintype.card V) //
    (G.comap e.symm).Adj p.1 p.2}
  refine Nat.card_pos_iff.mpr ⟨⟨⟨(e a,e b),?_⟩⟩, inferInstance⟩
  simpa using h

theorem k33_edge : 0 < arcs K33 := by
  exact finiteGraphClass_edge _ (Sum.inl 0) (Sum.inr 0) (Or.inl ⟨rfl,rfl⟩)

theorem k5_edge : 0 < arcs K5 := by
  change 0 < Nat.card {p : Fin 5 × Fin 5 // (⊤ : SimpleGraph (Fin 5)).Adj p.1 p.2}
  exact Nat.card_pos_iff.mpr ⟨⟨⟨(0,1),(SimpleGraph.top_adj _ _).mpr (by decide)⟩⟩, inferInstance⟩

theorem petersen_edge : 0 < arcs Petersen := by
  refine finiteGraphClass_edge petersen ⟨{0,1},by decide⟩ ⟨{2,3},by decide⟩ ?_
  exact ⟨by decide, Or.inl (by decide)⟩

open Ordinal

/-- A well-order without a last element embeds into itself avoiding any
finite set. Skip its points from smallest to largest, shifting each tail
one successor forward. -/
private theorem avoid_points {A : Type} (r : A → A → Prop) [IsWellOrder A r]
    (hmore : ∀ a, ∃ b, r a b) (S : Finset A) :
    ∃ f : A → A, (∀ a b, r a b → r (f a) (f b)) ∧ ∀ a, f a ∉ S := by
  classical
  have hs (a : A) : Order.succ (typein r a) < type r := by
    obtain ⟨b, hb⟩ := hmore a
    exact (Order.succ_le_of_lt ((typein_lt_typein r).mpr hb)).trans_lt (typein_lt_type r b)
  let next (a : A) := enum r ⟨Order.succ (typein r a), hs a⟩
  have hn (a : A) : typein r (next a) = Order.succ (typein r a) := typein_enum r _
  induction S using Finset.induction_on_max_value (typein r) with
  | empty => exact ⟨id, fun _ _ h => h, by simp⟩
  | insert a s _ hmax ih =>
    obtain ⟨f, hf, ha⟩ := ih
    let shift (b : A) := if typein r b < typein r a then b else next b
    refine ⟨shift ∘ f, ?_, ?_⟩
    · intro b c h
      have hbc := (typein_lt_typein r).mpr (hf b c h)
      apply (typein_lt_typein r).mp
      simp only [Function.comp_apply, shift]
      split_ifs with hb hc hc
      · exact hbc
      · rw [hn]
        exact hbc.trans (Order.lt_succ _)
      · exact (hb (hbc.trans hc)).elim
      · rw [hn, hn]
        exact Order.succ_lt_succ hbc
    · intro b
      simp only [Function.comp_apply, shift, Finset.mem_insert]
      split_ifs with hb
      · exact not_or.mpr ⟨fun e => hb.ne (congrArg (typein r) e), ha b⟩
      · have hgt : typein r a < typein r (next (f b)) := by
          rw [hn]
          exact lt_of_le_of_lt (le_of_not_gt hb) (Order.lt_succ _)
        exact not_or.mpr ⟨fun e => hgt.ne' (congrArg (typein r) e),
          fun hm => hgt.not_ge (hmax _ hm)⟩

private theorem type_le_of_agree {A : Type} (r s : A → A → Prop)
    [IsWellOrder A r] [IsWellOrder A s] (hmore : ∀ a, ∃ b, r a b) (S : Finset A)
    (h : ∀ a b, a ∉ S → b ∉ S → r a b → s a b) : type r ≤ type s := by
  obtain ⟨f, hf, ha⟩ := avoid_points r hmore S
  exact (RelEmbedding.ofMonotone f (fun a b hab => h _ _ (ha a) (ha b) (hf a b hab))).ordinal_type_le

/-- Fill the desired finite prefix by repeatedly adjoining the first available
graph which does not contain G as a minor. -/
private theorem make_prefix (r : Graph → Graph → Prop) [IsWellOrder Graph r]
    (hr : ExtendsMinor r) (G : Graph) (hg : 0 < arcs G) (n : ℕ)
    (hn : {H | ProperMinor H G}.ncard ≤ n) :
    ∃ F : Finset Graph, F.card = n ∧ G ∉ F ∧
      (∀ x, ProperMinor x G → x ∈ F) ∧
      (∀ x y, ProperMinor x y → y ∈ F → x ∈ F) := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨(minor_finite G).toFinset, (Set.ncard_eq_toFinset_card _ (minor_finite G)).symm, ?_,
      fun x hx => (Set.Finite.mem_toFinset (minor_finite G)).mpr hx, ?_⟩
    · intro h
      have hh : ProperMinor G G := (Set.Finite.mem_toFinset (minor_finite G)).mp h
      exact (lt_irrefl _) (proper_counts hh).2.2
    · intro x y hxy hy
      exact (Set.Finite.mem_toFinset (minor_finite G)).mpr
        (Relation.TransGen.trans hxy ((Set.Finite.mem_toFinset (minor_finite G)).mp hy))
  | succ n _ ih =>
    obtain ⟨F,hF,hG,hpre,hdown⟩ := ih
    let U := {y | G ≠ y ∧ ¬ ProperMinor G y ∧ y ∉ F}
    have hU : U.Nonempty := by
      obtain ⟨z, ⟨hz, hzn⟩, hzF⟩ := (minor_avoiding hg).exists_notMem_finset F
      exact ⟨z, hz, hzn, hzF⟩
    obtain ⟨z, ⟨hz,hzn,hzF⟩, hmin⟩ := (IsWellFounded.wf (r := r)).has_min U hU
    refine ⟨insert z F, by rw [Finset.card_insert_of_notMem hzF, hF], by simp [hz, hG],
      fun x hx => Finset.mem_insert_of_mem (hpre x hx), ?_⟩
    intro x y hxy hy
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hy with rfl | hy
    · by_contra hx
      exact hmin x ⟨fun e => hzn (e.symm ▸ hxy), fun h => hzn (Relation.TransGen.trans h hxy), hx⟩
        (hr x y hxy)
    · exact hdown x y hxy hy

private theorem place_lower (s : Graph → Graph → Prop) [IsWellOrder Graph s]
    (hs : ExtendsMinor s) (G : Graph) (n : ℕ) (hp : typein s G = n) :
    {H | ProperMinor H G}.ncard ≤ n := by
  let := (minor_finite G).fintype
  let f : {H | ProperMinor H G} → {H // s H G} := fun x => ⟨x, hs _ _ x.2⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : {H // s H G} => z.val) e)
  have hc := Cardinal.mk_le_of_injective hi
  rw [Cardinal.mk_fintype, ← Ordinal.card_typein, hp, Ordinal.card_nat] at hc
  rw [← Set.fintypeCard_eq_ncard]
  exact_mod_cast hc

private theorem places_of_edge (r : Graph → Graph → Prop) [IsWellOrder Graph r]
    (hr : ExtendsMinor r) (G : Graph) (hg : 0 < arcs G) : Places r G := by
  classical
  intro n
  constructor
  · intro hn
    obtain ⟨F,hF,hG,hpre,hdown⟩ := make_prefix r hr G hg n hn
    let tag (x : Graph) : ℕ := if x ∈ F then 0 else if x = G then 1 else 2
    let key (x : Graph) := (tag x, x)
    have hk : Function.Injective key := fun _ _ e => congrArg Prod.snd e
    let s := Function.onFun (Prod.Lex (· < ·) r) key
    have hw : IsWellOrder Graph s := hk.isWellOrder _
    have hs (x y : Graph) : s x y ↔ tag x < tag y ∨ tag x = tag y ∧ r x y := Prod.lex_iff
    have he : ExtendsMinor s := by
      intro x y hxy
      have hm : tag x ≤ tag y := by
        by_cases hy : y ∈ F
        · simp [tag, hy, hdown x y hxy hy]
        by_cases hy' : y = G
        · subst y
          simp [tag, hpre x hxy]
        simp [tag, hy, hy']
        split_ifs <;> decide
      exact (hs x y).mpr (hm.eq_or_lt.elim (fun e => .inr ⟨e, hr _ _ hxy⟩) Or.inl)
    have ho (x y : Graph) (hx : x ∉ insert G F) (hy : y ∉ insert G F) :
        s x y ↔ r x y := by
      simp only [Finset.mem_insert, not_or] at hx hy
      simp [hs, tag, hx.1, hx.2, hy.1, hy.2]
    refine ⟨s, hw, he, le_antisymm ?_ ?_, ?_⟩
    · apply type_le_of_agree s r _ (insert G F) (fun x y hx hy => (ho x y hx hy).mp)
      intro x
      obtain ⟨y, hy⟩ := minor_larger x
      exact ⟨y, he x y hy⟩
    · apply type_le_of_agree r s _ (insert G F) (fun x y hx hy => (ho x y hx hy).mpr)
      intro x
      obtain ⟨y, hy⟩ := minor_larger x
      exact ⟨y, hr x y hy⟩
    · have hset : {x | s x G} = (↑F : Set Graph) := by
        ext x
        by_cases hx : x = G
        · subst x
          simp [hG, show ¬ s G G from fun e => lt_irrefl _ ((typein_lt_typein s).mpr e)]
        by_cases hmem : x ∈ F <;> simp [hs, tag, hG, hx, hmem]
      apply Ordinal.card_eq_nat.mp
      rw [Ordinal.card_typein]
      change Cardinal.mk {x | s x G} = n
      rw [hset, Cardinal.mk_fintype]
      simp [hF]
  · rintro ⟨s, hw, hs, _, hp⟩
    exact place_lower s hs G n hp

end OMA.S_mo_178234

open OMA.S_mo_178234 in
theorem OMA.solution : type_of% @OMA.S_mo_178234.main := by
  constructor
  · let key (x : Graph) := (vertices x + arcs x, x)
    have hk : Function.Injective key := fun _ _ e => congrArg Prod.snd e
    let r : Graph → Graph → Prop := WellOrderingRel
    have hw : IsWellOrder Graph r := WellOrderingRel.isWellOrder
    let s := Function.onFun (Prod.Lex (· < ·) r) key
    have hs : IsWellOrder Graph s := hk.isWellOrder _
    refine ⟨s, hs, ?_⟩
    intro x y hxy
    exact Prod.Lex.left _ _ (proper_counts hxy).2.2
  · intro r hw hr
    have h := places_of_edge r hr
    exact ⟨h, h _ k33_edge, h _ k5_edge, h _ petersen_edge⟩
