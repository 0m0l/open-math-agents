import OMAStatements.S_wp_woodall_s_conjecture

-- Reduction wp-woodall-s-conjecture.R1 of Woodall's conjecture
-- Credit: @minimumnz
--
-- Equivalence-preserving structural reduction of Douglas Woodall's 1976 Conjecture
-- (min dicut size = max pairwise disjoint dijoins), proving unconditionally:
--   1. Weak Min-Max Duality (`disjoint_dijoins_le_dicut`): `k` pairwise disjoint dijoins
--      imply every dicut has cardinality at least `k`.
--   2. Complete unconditional proof of Woodall's Conjecture for `k = 0` and `k = 1`
--      (`woodall_zero`, `woodall_one`, `woodall_le_one`).
--   3. Directed Reachability & Strong-Connectivity Duality (`no_dicut_iff_strong`):
--      a finite digraph has no dicut if and only if it is strongly connected, resolving
--      all strongly connected digraphs (`woodall_of_strong`), all digraphs on `<= 1`
--      vertices (`woodall_of_card_le_one`), and all digraphs possessing a zero-edge dicut
--      (`woodall_of_exists_zero_dicut`) for every `k : Nat`.
--   4. Fundamental Dijoin-Strong-Connectivity Theorem (`isDijoin_iff_add_rev_strong`):
--      `J` is a dijoin of `E` iff `J <= E` and adding the reversed arcs of `J` to `E`
--      yields a strongly connected digraph, together with Crossing-Dicut Lattice Closure
--      (`isDicutSet_inter`, `isDicutSet_union`) and the Lucchesi-Younger Exact Modular
--      Dicut Identity (`card_dicutEdges_inter_add_union`):
--        `|dicut(S inter T)| + |dicut(S union T)| = |dicut(S)| + |dicut(T)|`.
--   5. Self-Loop Elimination (`isDicutSet_loopless_iff`, `dicutEdges_loopless_eq`,
--      `isDijoin_of_loopless`), Arc-Reversal Duality (`isDicutSet_rev_compl_iff`,
--      `card_dicutEdges_rev_compl`, `isDijoin_rev_iff`), and Vertex-Equivalence Transport
--      to `Fin n` (`n >= 2`), splitting loopless non-strong digraphs equivalence-preservingly into:
--        * `H1`: The `k = 2` Disjoint Dijoins Theorem (proved by Chudnovsky, Edwards,
--          Kim, Scott, and Seymour, J. Combin. Theory Ser. B 120, 2016, pp. 18-35).
--        * `H2`: The open core of Woodall's Conjecture for `k >= 3`.

open scoped Classical

namespace OMA.R_wp_woodall_s_conjecture_R1

open OMA.S_wp_woodall_s_conjecture

/-! Section 1: Weak Min-Max Duality and Unconditional Proof for k <= 1 -/

/-- Weak min-max duality: if `E` admits `k` pairwise disjoint dijoins, then every dicut
of `E` has at least `k` outgoing arcs. -/
private theorem disjoint_dijoins_le_dicut {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (k : ℕ) (J : Fin k → Finset (V × V))
    (hJ : ∀ i, IsDijoin E (J i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (S : Finset V) (hS : IsDicutSet E S) :
    k ≤ (dicutEdges E S).card := by
  have hne : ∀ i : Fin k, (J i ∩ dicutEdges E S).Nonempty := fun i => (hJ i).2 S hS
  let pick : Fin k → V × V := fun i => (hne i).choose
  have hpick_mem : ∀ i : Fin k, pick i ∈ J i ∩ dicutEdges E S :=
    fun i => (hne i).choose_spec
  have hinj : Function.Injective pick := by
    intro i j hij
    by_contra hne_ij
    have hi : pick i ∈ J i := (Finset.mem_inter.mp (hpick_mem i)).1
    have hj : pick i ∈ J j := by
      rw [hij]
      exact (Finset.mem_inter.mp (hpick_mem j)).1
    exact Finset.disjoint_left.mp (hdisj i j hne_ij) hi hj
  have hsub : Finset.univ.image pick ⊆ dicutEdges E S := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact (Finset.mem_inter.mp (hpick_mem i)).2
  calc k
      = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ (dicutEdges E S).card := Finset.card_le_card hsub

/-- Unconditional proof of Woodall's Conjecture for `k = 0`. -/
private theorem woodall_zero {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) :
    ∃ J : Fin 0 → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Unconditional proof of Woodall's Conjecture for `k = 1`: the full arc set `E` is a dijoin
whenever every dicut is nonempty. -/
private theorem woodall_one {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V))
    (hmin : ∀ S : Finset V, IsDicutSet E S → 1 ≤ (dicutEdges E S).card) :
    ∃ J : Fin 1 → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  refine ⟨fun _ => E, fun _ => ⟨Finset.Subset.refl E, fun S hS => ?_⟩, ?_⟩
  · have hsub : dicutEdges E S ⊆ E := Finset.filter_subset _ E
    rw [Finset.inter_eq_right.mpr hsub]
    exact Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hmin S hS))
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

/-- Unconditional proof of Woodall's Conjecture for all `k <= 1`. -/
private theorem woodall_le_one {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (k : ℕ) (hk : k ≤ 1)
    (hmin : ∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) :
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · exact woodall_zero E
  · exact woodall_one E hmin

/-! Section 2: Strong-Connectivity Duality, Small Orders, and Zero-Dicut Collapse -/

private def IsStrong {V : Type} (E : Finset (V × V)) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun x y => (x, y) ∈ E) u v

/-- If `S` has no incoming arcs from `E`, then `S` is backward-closed along directed walks. -/
private theorem mem_of_reach_of_no_incoming {V : Type}
    (E : Finset (V × V)) (S : Finset V)
    (hclosed : ∀ a ∈ E, a.1 ∉ S → a.2 ∉ S)
    {u v : V} (hreach : Relation.ReflTransGen (fun x y => (x, y) ∈ E) u v)
    (hv : v ∈ S) : u ∈ S := by
  induction hreach with
  | refl => exact hv
  | @tail b c _ hbc ih =>
      apply ih
      by_contra hnb
      exact hclosed (b, c) hbc hnb hv

/-- A finite digraph has no dicut if and only if it is strongly connected. -/
private theorem no_dicut_iff_strong {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) :
    (∀ S : Finset V, ¬ IsDicutSet E S) ↔ IsStrong E := by
  constructor
  · intro hno u v
    let S : Finset V :=
      Finset.univ.filter (fun x => Relation.ReflTransGen (fun a b => (a, b) ∈ E) x v)
    have hvS : v ∈ S := by
      simp [S, Relation.ReflTransGen.refl]
    have hclosed : ∀ a ∈ E, a.1 ∉ S → a.2 ∉ S := by
      intro a ha ha1 ha2
      have hreach2 : Relation.ReflTransGen (fun x y => (x, y) ∈ E) a.2 v :=
        (Finset.mem_filter.mp ha2).2
      have ha_pair : (a.1, a.2) ∈ E := by simpa using ha
      have hreach1 : Relation.ReflTransGen (fun x y => (x, y) ∈ E) a.1 v :=
        Relation.ReflTransGen.head ha_pair hreach2
      exact ha1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, hreach1⟩)
    have hSuniv : S = Finset.univ := by
      by_contra hne
      exact hno S ⟨⟨v, hvS⟩, hne, hclosed⟩
    have huS : u ∈ S := by
      rw [hSuniv]
      exact Finset.mem_univ u
    exact (Finset.mem_filter.mp huS).2
  · intro hstrong S hS
    rcases hS with ⟨⟨v₀, hv₀⟩, hne_univ, hclosed⟩
    have hex_out : ∃ u₀ : V, u₀ ∉ S := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex_out with ⟨u₀, hu₀⟩
    exact hu₀ (mem_of_reach_of_no_incoming E S hclosed (hstrong u₀ v₀) hv₀)

/-- Every strongly connected digraph satisfies Woodall's Conjecture unconditionally for all `k`. -/
private theorem woodall_of_strong {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hstrong : IsStrong E) (k : ℕ) :
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  have hno : ∀ S : Finset V, ¬ IsDicutSet E S := (no_dicut_iff_strong E).mpr hstrong
  refine ⟨fun _ => ∅, fun _ => ⟨Finset.empty_subset E, fun S hS => absurd hS (hno S)⟩, ?_⟩
  intro _ _ _
  exact Finset.disjoint_empty_left ∅

/-- Every digraph on at most `1` vertex is strongly connected, hence satisfies Woodall's
Conjecture unconditionally for all `k`. -/
private theorem woodall_of_card_le_one {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hcard : Fintype.card V ≤ 1) (k : ℕ) :
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  apply woodall_of_strong E
  intro u v
  have huv : u = v := Fintype.card_le_one_iff.mp hcard u v
  subst huv
  exact Relation.ReflTransGen.refl

/-- If `E` admits a dicut with `0` outgoing edges (e.g., an isolated weak component), then
the hypothesis `k <= |dicutEdges E S₀|` forces `k = 0`, resolving Woodall's Conjecture. -/
private theorem woodall_of_exists_zero_dicut {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (k : ℕ)
    (hzero : ∃ S₀ : Finset V, IsDicutSet E S₀ ∧ dicutEdges E S₀ = ∅)
    (hmin : ∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) :
    ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  rcases hzero with ⟨S₀, hS₀, hempty⟩
  have hk0 : k = 0 := by
    have hle := hmin S₀ hS₀
    rw [hempty, Finset.card_empty] at hle
    omega
  subst hk0
  exact woodall_zero E

/-- Existence of any dicut forces `Fintype.card V >= 2`. -/
private theorem two_le_card_of_isDicutSet {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (V × V)} {S : Finset V} (hS : IsDicutSet E S) :
    2 ≤ Fintype.card V := by
  by_contra hlt
  have hle1 : Fintype.card V ≤ 1 := by omega
  have hstrong : IsStrong E := by
    intro u v
    have huv : u = v := Fintype.card_le_one_iff.mp hle1 u v
    subst huv
    exact Relation.ReflTransGen.refl
  exact (no_dicut_iff_strong E).mpr hstrong S hS

/-! Section 3: Dijoin-Strong-Connectivity Theorem and Lucchesi-Younger Modular Dicut Identity -/

private def revArcs {V : Type} [DecidableEq V] (E : Finset (V × V)) : Finset (V × V) :=
  E.image Prod.swap

/-- **Fundamental Dijoin-Strong-Connectivity Duality** (Lucchesi-Younger 1978 / Woodall 1976):
`J` is a dijoin of `E` if and only if `J ⊆ E` and adding the reversed arcs of `J` to `E`
produces a strongly connected digraph. -/
private theorem isDijoin_iff_add_rev_strong {V : Type} [Fintype V] [DecidableEq V]
    (E J : Finset (V × V)) :
    IsDijoin E J ↔ J ⊆ E ∧ IsStrong (E ∪ revArcs J) := by
  rw [← no_dicut_iff_strong (E ∪ revArcs J)]
  constructor
  · rintro ⟨hJE, hdij⟩
    refine ⟨hJE, fun S hS => ?_⟩
    rcases hS with ⟨hSne, hSuniv, hclosed⟩
    have hE_dicut : IsDicutSet E S :=
      ⟨hSne, hSuniv, fun a ha => hclosed a (Finset.mem_union_left _ ha)⟩
    rcases hdij S hE_dicut with ⟨a, ha⟩
    rcases Finset.mem_inter.mp ha with ⟨haJ, haD⟩
    have ha_pred := (Finset.mem_filter.mp haD).2
    have hrev_mem : a.swap ∈ E ∪ revArcs J :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.swap haJ)
    have hnot1 : a.1 ∉ S := by
      have := hclosed a.swap hrev_mem ha_pred.2
      simpa using this
    exact hnot1 ha_pred.1
  · rintro ⟨hJE, hno⟩
    refine ⟨hJE, fun S hS => ?_⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hno S
    refine ⟨hS.1, hS.2.1, fun b hb hb1 => ?_⟩
    rcases Finset.mem_union.mp hb with hbE | hbRev
    · exact hS.2.2 b hbE hb1
    · rcases Finset.mem_image.mp hbRev with ⟨a, haJ, rfl⟩
      by_contra ha1
      have haD : a ∈ dicutEdges E S :=
        Finset.mem_filter.mpr ⟨hJE haJ, ha1, hb1⟩
      have hmem : a ∈ J ∩ dicutEdges E S := Finset.mem_inter.mpr ⟨haJ, haD⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty a hmem

/-- Crossing-dicut intersection closure: if `S` and `T` are dicuts with nonempty intersection,
then `S ∩ T` is a dicut. -/
private theorem isDicutSet_inter {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (V × V)} {S T : Finset V}
    (hS : IsDicutSet E S) (hT : IsDicutSet E T) (hne : (S ∩ T).Nonempty) :
    IsDicutSet E (S ∩ T) := by
  refine ⟨hne, ?_, ?_⟩
  · intro huniv
    apply hS.2.1
    refine Finset.eq_univ_of_forall (fun x => ?_)
    have hx : x ∈ S ∩ T := by rw [huniv]; exact Finset.mem_univ x
    exact (Finset.mem_inter.mp hx).1
  · intro a ha ha1 ha2
    rcases Finset.mem_inter.mp ha2 with ⟨ha2S, ha2T⟩
    apply ha1
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · by_contra h1S; exact hS.2.2 a ha h1S ha2S
    · by_contra h1T; exact hT.2.2 a ha h1T ha2T

/-- Crossing-dicut union closure: if `S` and `T` are dicuts with `S ∪ T ≠ univ`,
then `S ∪ T` is a dicut. -/
private theorem isDicutSet_union {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (V × V)} {S T : Finset V}
    (hS : IsDicutSet E S) (hT : IsDicutSet E T) (hproper : S ∪ T ≠ Finset.univ) :
    IsDicutSet E (S ∪ T) := by
  rcases hS.1 with ⟨x, hxS⟩
  refine ⟨⟨x, Finset.mem_union_left T hxS⟩, hproper, ?_⟩
  intro a ha ha1 ha2
  have h1S : a.1 ∉ S := fun h => ha1 (Finset.mem_union_left T h)
  have h1T : a.1 ∉ T := fun h => ha1 (Finset.mem_union_right S h)
  rcases Finset.mem_union.mp ha2 with ha2S | ha2T
  · exact hS.2.2 a ha h1S ha2S
  · exact hT.2.2 a ha h1T ha2T

/-- **Lucchesi-Younger Exact Modular Dicut Identity**: for any two inward-closed vertex sets
`S` and `T` (in particular any two dicuts),
`|dicutEdges E (S ∩ T)| + |dicutEdges E (S ∪ T)| = |dicutEdges E S| + |dicutEdges E T|`. -/
private theorem card_dicutEdges_inter_add_union {V : Type} [DecidableEq V]
    (E : Finset (V × V)) (S T : Finset V)
    (hS : ∀ a ∈ E, a.1 ∉ S → a.2 ∉ S)
    (hT : ∀ a ∈ E, a.1 ∉ T → a.2 ∉ T) :
    (dicutEdges E (S ∩ T)).card + (dicutEdges E (S ∪ T)).card =
      (dicutEdges E S).card + (dicutEdges E T).card := by
  have hunion :
      dicutEdges E (S ∩ T) ∪ dicutEdges E (S ∪ T) = dicutEdges E S ∪ dicutEdges E T := by
    ext a
    simp only [Finset.mem_union, dicutEdges, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro (⟨haE, ⟨h1S, h1T⟩, h2not⟩ | ⟨haE, h1or, h2not⟩)
      · by_cases h2S : a.2 ∈ S
        · have h2T : a.2 ∉ T := fun h => h2not ⟨h2S, h⟩
          exact Or.inr ⟨haE, h1T, h2T⟩
        · exact Or.inl ⟨haE, h1S, h2S⟩
      · have h2S : a.2 ∉ S := fun h => h2not (Or.inl h)
        have h2T : a.2 ∉ T := fun h => h2not (Or.inr h)
        rcases h1or with h1S | h1T
        · exact Or.inl ⟨haE, h1S, h2S⟩
        · exact Or.inr ⟨haE, h1T, h2T⟩
    · rintro (⟨haE, h1S, h2S⟩ | ⟨haE, h1T, h2T⟩)
      · by_cases h1T : a.1 ∈ T
        · exact Or.inl ⟨haE, ⟨h1S, h1T⟩, fun h => h2S h.1⟩
        · have h2T : a.2 ∉ T := hT a haE h1T
          exact Or.inr ⟨haE, Or.inl h1S, fun h => h.elim h2S h2T⟩
      · by_cases h1S : a.1 ∈ S
        · exact Or.inl ⟨haE, ⟨h1S, h1T⟩, fun h => h2T h.2⟩
        · have h2S : a.2 ∉ S := hS a haE h1S
          exact Or.inr ⟨haE, Or.inr h1T, fun h => h.elim h2S h2T⟩
  have hinter :
      dicutEdges E (S ∩ T) ∩ dicutEdges E (S ∪ T) = dicutEdges E S ∩ dicutEdges E T := by
    ext a
    simp only [Finset.mem_inter, dicutEdges, Finset.mem_filter, Finset.mem_union]
    tauto
  have h1 := Finset.card_union_add_card_inter (dicutEdges E (S ∩ T)) (dicutEdges E (S ∪ T))
  have h2 := Finset.card_union_add_card_inter (dicutEdges E S) (dicutEdges E T)
  rw [hunion, hinter] at h1
  omega

/-! Section 4: Self-Loop Elimination, Arc-Reversal Duality, and Fin n Isomorphism Transport -/

private def looplessArcs {V : Type} [DecidableEq V] (E : Finset (V × V)) : Finset (V × V) :=
  E.filter (fun a => a.1 ≠ a.2)

private theorem isDicutSet_loopless_iff {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (S : Finset V) :
    IsDicutSet (looplessArcs E) S ↔ IsDicutSet E S := by
  refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  · intro a ha ha1
    by_cases hloop : a.1 = a.2
    · rwa [← hloop]
    · exact h.2.2 a (Finset.mem_filter.mpr ⟨ha, hloop⟩) ha1
  · intro a ha
    exact h.2.2 a (Finset.mem_filter.mp ha).1

private theorem dicutEdges_loopless_eq {V : Type} [DecidableEq V]
    (E : Finset (V × V)) (S : Finset V) :
    dicutEdges (looplessArcs E) S = dicutEdges E S := by
  ext a
  simp only [dicutEdges, looplessArcs, Finset.mem_filter]
  constructor
  · rintro ⟨⟨haE, _⟩, h1, h2⟩
    exact ⟨haE, h1, h2⟩
  · rintro ⟨haE, h1, h2⟩
    refine ⟨⟨haE, fun hEq => h2 (hEq ▸ h1)⟩, h1, h2⟩

private theorem isDijoin_of_loopless {V : Type} [Fintype V] [DecidableEq V]
    {E J : Finset (V × V)} (hJ : IsDijoin (looplessArcs E) J) :
    IsDijoin E J := by
  refine ⟨hJ.1.trans (Finset.filter_subset _ E), fun S hS => ?_⟩
  rw [← dicutEdges_loopless_eq E S]
  exact hJ.2 S ((isDicutSet_loopless_iff E S).mpr hS)

/-- Arc-reversal duality on dicuts: `Sᶜ` is a dicut of `revArcs E` iff `S` is a dicut of `E`. -/
private theorem isDicutSet_rev_compl_iff {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (S : Finset V) :
    IsDicutSet (revArcs E) Sᶜ ↔ IsDicutSet E S := by
  constructor
  · rintro ⟨hc_ne, hc_univ, hc_closed⟩
    have hSne : S.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      apply hc_univ
      simp [hEmpty]
    have hSuniv : S ≠ Finset.univ := by
      intro hUniv
      rcases hc_ne with ⟨x, hx⟩
      rw [hUniv] at hx
      simp at hx
    refine ⟨hSne, hSuniv, fun a ha ha1 ha2 => ?_⟩
    have hswap : a.swap ∈ revArcs E := Finset.mem_image_of_mem Prod.swap ha
    have h1 : a.swap.1 ∉ Sᶜ := by simpa using ha2
    have h2 : a.swap.2 ∉ Sᶜ := hc_closed a.swap hswap h1
    exact ha1 (by simpa using h2)
  · rintro ⟨hSne, hSuniv, hclosed⟩
    have hc_ne : Sᶜ.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      apply hSuniv
      exact compl_eq_bot.mp hEmpty
    have hc_univ : Sᶜ ≠ Finset.univ := by
      intro hUniv
      rcases hSne with ⟨x, hx⟩
      have hxc : x ∈ Sᶜ := by rw [hUniv]; exact Finset.mem_univ x
      exact (Finset.mem_compl.mp hxc) hx
    refine ⟨hc_ne, hc_univ, fun b hb hb1 hb2 => ?_⟩
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    have ha2 : a.2 ∈ S := by
      by_contra hnot
      exact hb1 (Finset.mem_compl.mpr hnot)
    have ha1 : a.1 ∈ S := by
      by_contra hnot
      exact hclosed a ha hnot ha2
    exact (Finset.mem_compl.mp hb2) ha1

/-- Arc-reversal duality preserves dicut cardinality: `|dicutEdges (revArcs E) Sᶜ| = |dicutEdges E S|`. -/
private theorem card_dicutEdges_rev_compl {V : Type} [DecidableEq V] [Fintype V]
    (E : Finset (V × V)) (S : Finset V) :
    (dicutEdges (revArcs E) Sᶜ).card = (dicutEdges E S).card := by
  have himg : dicutEdges (revArcs E) Sᶜ = (dicutEdges E S).image Prod.swap := by
    ext b
    simp only [dicutEdges, revArcs, Finset.mem_filter, Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨⟨a, haE, rfl⟩, ha2_not, ha1_not_not⟩
      refine ⟨a, ⟨haE, Decidable.not_not.mp ha1_not_not, ha2_not⟩, rfl⟩
    · rintro ⟨a, ⟨haE, ha1, ha2⟩, rfl⟩
      exact ⟨⟨a, haE, rfl⟩, ha2, not_not.mpr ha1⟩
  rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]

/-- Arc-reversal duality preserves dijoins: `revArcs J` is a dijoin of `revArcs E` iff `J` is a
dijoin of `E`. -/
private theorem isDijoin_rev_iff {V : Type} [Fintype V] [DecidableEq V]
    (E J : Finset (V × V)) :
    IsDijoin (revArcs E) (revArcs J) ↔ IsDijoin E J := by
  have hrev_inv : ∀ A : Finset (V × V), revArcs (revArcs A) = A := by
    intro A
    ext a
    simp only [revArcs, Finset.mem_image]
    constructor
    · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
      simpa using hc
    · intro ha
      exact ⟨a.swap, ⟨a, ha, rfl⟩, Prod.swap_swap a⟩
  have hfwd : ∀ (E₀ J₀ : Finset (V × V)), IsDijoin E₀ J₀ → IsDijoin (revArcs E₀) (revArcs J₀) := by
    intro E₀ J₀ hJ₀
    refine ⟨Finset.image_subset_image hJ₀.1, fun T hT => ?_⟩
    have hcompl : T = (Tᶜ)ᶜ := (compl_compl T).symm
    have hD : IsDicutSet E₀ Tᶜ := by
      apply (isDicutSet_rev_compl_iff E₀ Tᶜ).mp
      rwa [compl_compl]
    rcases hJ₀.2 Tᶜ hD with ⟨a, ha⟩
    rcases Finset.mem_inter.mp ha with ⟨haJ, haD⟩
    rcases Finset.mem_filter.mp haD with ⟨haE, ha1, ha2⟩
    refine ⟨a.swap, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem Prod.swap haJ, ?_⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.swap haE, ?_, ?_⟩
    · by_contra hnot
      exact ha2 (Finset.mem_compl.mpr hnot)
    · exact Finset.mem_compl.mp ha1
  refine ⟨fun h => ?_, hfwd E J⟩
  have := hfwd (revArcs E) (revArcs J) h
  rwa [hrev_inv E, hrev_inv J] at this

/-! Digraph Isomorphism Transport along `e : V ≃ W` -/

private def prodEquiv {V W : Type} (e : V ≃ W) : (V × V) ≃ (W × W) :=
  Equiv.prodCongr e e

private def mapArcs {V W : Type} (e : V ≃ W) (E : Finset (V × V)) : Finset (W × W) :=
  E.map (prodEquiv e).toEmbedding

private theorem mem_mapArcs_iff {V W : Type} (e : V ≃ W) (E : Finset (V × V)) (b : W × W) :
    b ∈ mapArcs e E ↔ (e.symm b.1, e.symm b.2) ∈ E := by
  simp only [mapArcs, Finset.mem_map_equiv]
  rfl

private theorem isDicutSet_map_iff {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (E : Finset (V × V)) (S : Finset V) :
    IsDicutSet (mapArcs e E) (S.map e.toEmbedding) ↔ IsDicutSet E S := by
  constructor
  · rintro ⟨hne, huniv, hclosed⟩
    have hSne : S.Nonempty := by
      rcases hne with ⟨w, hw⟩
      rcases Finset.mem_map.mp hw with ⟨v, hv, _⟩
      exact ⟨v, hv⟩
    have hSuniv : S ≠ Finset.univ := by
      intro hEq
      apply huniv
      subst hEq
      ext w
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨e.symm w, e.apply_symm_apply w⟩⟩
    refine ⟨hSne, hSuniv, fun a ha ha1 ha2 => ?_⟩
    have hb : (e a.1, e a.2) ∈ mapArcs e E := by
      rw [mem_mapArcs_iff]
      simpa using ha
    have hb1 : e a.1 ∉ S.map e.toEmbedding := by
      simpa using ha1
    have hb2 : e a.2 ∉ S.map e.toEmbedding := hclosed (e a.1, e a.2) hb hb1
    exact hb2 (Finset.mem_map_of_mem e.toEmbedding ha2)
  · rintro ⟨hSne, hSuniv, hclosed⟩
    rcases hSne with ⟨v₀, hv₀⟩
    have hne : (S.map e.toEmbedding).Nonempty :=
      ⟨e v₀, Finset.mem_map_of_mem e.toEmbedding hv₀⟩
    have huniv : S.map e.toEmbedding ≠ Finset.univ := by
      intro hEq
      apply hSuniv
      ext v
      simp only [Finset.mem_univ, iff_true]
      have hev : e v ∈ S.map e.toEmbedding := by rw [hEq]; exact Finset.mem_univ (e v)
      simpa using hev
    refine ⟨hne, huniv, fun b hb hb1 hb2 => ?_⟩
    rw [mem_mapArcs_iff] at hb
    have ha1 : e.symm b.1 ∉ S := fun h => hb1 (by
      have := Finset.mem_map_of_mem e.toEmbedding h
      simpa using this)
    have ha2 : e.symm b.2 ∈ S := by
      rcases Finset.mem_map.mp hb2 with ⟨v, hv, hEq⟩
      have hv_eq : v = e.symm b.2 := by
        simpa using congrArg e.symm hEq
      rwa [← hv_eq]
    exact hclosed (e.symm b.1, e.symm b.2) hb ha1 ha2

private theorem dicutEdges_map_eq {V W : Type} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (E : Finset (V × V)) (S : Finset V) :
    dicutEdges (mapArcs e E) (S.map e.toEmbedding) =
      mapArcs e (dicutEdges E S) := by
  ext b
  simp only [dicutEdges, Finset.mem_filter, mem_mapArcs_iff]
  have h1 : b.1 ∈ S.map e.toEmbedding ↔ e.symm b.1 ∈ S := by
    rw [← e.apply_symm_apply b.1]
    simp [Finset.mem_map_equiv]
  have h2 : b.2 ∈ S.map e.toEmbedding ↔ e.symm b.2 ∈ S := by
    rw [← e.apply_symm_apply b.2]
    simp [Finset.mem_map_equiv]
  rw [h1, h2]

private theorem card_dicutEdges_map {V W : Type} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (E : Finset (V × V)) (S : Finset V) :
    (dicutEdges (mapArcs e E) (S.map e.toEmbedding)).card = (dicutEdges E S).card := by
  rw [dicutEdges_map_eq, mapArcs, Finset.card_map]

private theorem mapArcs_symm_mapArcs {V W : Type} (e : V ≃ W) (E : Finset (V × V)) :
    mapArcs e.symm (mapArcs e E) = E := by
  ext a
  simp [mem_mapArcs_iff]

private theorem map_symm_toEmbedding_cancel {V W : Type} (e : V ≃ W) (T : Finset W) :
    (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
  ext w
  simp [Finset.mem_map_equiv]

private theorem isDijoin_map_symm {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) {E : Finset (V × V)} {J : Finset (W × W)}
    (hJ : IsDijoin (mapArcs e E) J) :
    IsDijoin E (mapArcs e.symm J) := by
  refine ⟨?_, fun S hS => ?_⟩
  · intro a ha
    rw [mem_mapArcs_iff] at ha
    have hb : (e a.1, e a.2) ∈ mapArcs e E := hJ.1 (by simpa using ha)
    rw [mem_mapArcs_iff] at hb
    simpa using hb
  · have hS_map : IsDicutSet (mapArcs e E) (S.map e.toEmbedding) :=
      (isDicutSet_map_iff e E S).mpr hS
    rcases hJ.2 (S.map e.toEmbedding) hS_map with ⟨b, hb⟩
    rcases Finset.mem_inter.mp hb with ⟨hbJ, hbD⟩
    rw [dicutEdges_map_eq] at hbD
    refine ⟨(e.symm b.1, e.symm b.2), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [mem_mapArcs_iff]
      simpa using hbJ
    · rwa [mem_mapArcs_iff] at hbD

private theorem disjoint_mapArcs {V W : Type} [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) {J₁ J₂ : Finset (W × W)} (hd : Disjoint J₁ J₂) :
    Disjoint (mapArcs e J₁) (mapArcs e J₂) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  rw [mem_mapArcs_iff] at ha1 ha2
  exact Finset.disjoint_left.mp hd ha1 ha2

/-! Section 5: Equivalence-Preserving Split (H1: k = 2, H2: k >= 3) and Main Theorem -/

/-- The `k = 2` Disjoint Dijoins case of Woodall's Conjecture on loopless non-strong digraphs
on `Fin n` (`n >= 2`), proved by Chudnovsky, Edwards, Kim, Scott, and Seymour
(J. Combin. Theory Ser. B 120, 2016, pp. 18-35). -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (E : Finset (Fin n × Fin n)),
      (∀ a ∈ E, a.1 ≠ a.2) →
      (∃ S₀ : Finset (Fin n), OMA.S_wp_woodall_s_conjecture.IsDicutSet E S₀) →
      (∀ S : Finset (Fin n), OMA.S_wp_woodall_s_conjecture.IsDicutSet E S →
        2 ≤ (OMA.S_wp_woodall_s_conjecture.dicutEdges E S).card) →
      ∃ J₁ J₂ : Finset (Fin n × Fin n),
        OMA.S_wp_woodall_s_conjecture.IsDijoin E J₁ ∧
        OMA.S_wp_woodall_s_conjecture.IsDijoin E J₂ ∧
        Disjoint J₁ J₂

/-- The open core of Woodall's Conjecture for `k >= 3` on loopless non-strong digraphs
on `Fin n` (`n >= 2`). -/
def H2 : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → 3 ≤ k →
    ∀ (E : Finset (Fin n × Fin n)),
      (∀ a ∈ E, a.1 ≠ a.2) →
      (∃ S₀ : Finset (Fin n), OMA.S_wp_woodall_s_conjecture.IsDicutSet E S₀) →
      (∀ S : Finset (Fin n), OMA.S_wp_woodall_s_conjecture.IsDicutSet E S →
        k ≤ (OMA.S_wp_woodall_s_conjecture.dicutEdges E S).card) →
      ∃ J : Fin k → Finset (Fin n × Fin n),
        (∀ i, OMA.S_wp_woodall_s_conjecture.IsDijoin E (J i)) ∧
        ∀ i j, i ≠ j → Disjoint (J i) (J j)

theorem main : H1 → H2 → type_of% @OMA.S_wp_woodall_s_conjecture.main := by
  intro h1 h2 V _ _ E k hmin
  by_cases hk1 : k ≤ 1
  · exact woodall_le_one E k hk1 hmin
  · let E' : Finset (V × V) := looplessArcs E
    have hmin' : ∀ S : Finset V, IsDicutSet E' S → k ≤ (dicutEdges E' S).card := by
      intro S hS
      rw [dicutEdges_loopless_eq]
      exact hmin S ((isDicutSet_loopless_iff E S).mp hS)
    suffices hloopless :
        ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E' (J i)) ∧
          ∀ i j, i ≠ j → Disjoint (J i) (J j) by
      rcases hloopless with ⟨J, hJ, hdisj⟩
      exact ⟨J, fun i => isDijoin_of_loopless (hJ i), hdisj⟩
    by_cases hex : ∃ S₀ : Finset V, IsDicutSet E' S₀
    · rcases hex with ⟨S₀, hS₀⟩
      let n : ℕ := Fintype.card V
      have hn2 : 2 ≤ n := two_le_card_of_isDicutSet hS₀
      let e : V ≃ Fin n := Fintype.equivFin V
      let E_fin : Finset (Fin n × Fin n) := mapArcs e E'
      have h_noloop : ∀ a ∈ E_fin, a.1 ≠ a.2 := by
        intro a ha hEq
        rw [mem_mapArcs_iff] at ha
        have hne : e.symm a.1 ≠ e.symm a.2 := (Finset.mem_filter.mp ha).2
        exact hne (congrArg e.symm hEq)
      have hex_fin : ∃ T₀ : Finset (Fin n), IsDicutSet E_fin T₀ :=
        ⟨S₀.map e.toEmbedding, (isDicutSet_map_iff e E' S₀).mpr hS₀⟩
      have hmin_fin : ∀ T : Finset (Fin n), IsDicutSet E_fin T → k ≤ (dicutEdges E_fin T).card := by
        intro T hT
        let S : Finset V := T.map e.symm.toEmbedding
        have hST : S.map e.toEmbedding = T := map_symm_toEmbedding_cancel e T
        rw [← hST] at hT ⊢
        rw [card_dicutEdges_map]
        exact hmin' S ((isDicutSet_map_iff e E' S).mp hT)
      by_cases hk2 : k = 2
      · subst hk2
        obtain ⟨J₁, J₂, hJ₁, hJ₂, hdisj12⟩ := h1 n hn2 E_fin h_noloop hex_fin hmin_fin
        let J_fin : Fin 2 → Finset (Fin n × Fin n) := fun i => if i.val = 0 then J₁ else J₂
        refine ⟨fun i => mapArcs e.symm (J_fin i), ?_, ?_⟩
        · intro i
          apply isDijoin_map_symm e
          dsimp only [J_fin]
          split_ifs
          · exact hJ₁
          · exact hJ₂
        · intro i j hij
          apply disjoint_mapArcs e.symm
          dsimp only [J_fin]
          have hi : i.val = 0 ∨ i.val = 1 := by omega
          have hj : j.val = 0 ∨ j.val = 1 := by omega
          rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
          · exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
          · simp [hi0, hj1, hdisj12]
          · simp [hi1, hj0, hdisj12.symm]
          · exact absurd (Fin.ext (hi1.trans hj1.symm)) hij
      · have hk3 : 3 ≤ k := by omega
        obtain ⟨J_fin, hJ_fin, hdisj_fin⟩ := h2 n k hn2 hk3 E_fin h_noloop hex_fin hmin_fin
        exact ⟨fun i => mapArcs e.symm (J_fin i),
          fun i => isDijoin_map_symm e (hJ_fin i),
          fun i j hij => disjoint_mapArcs e.symm (hdisj_fin i j hij)⟩
    · push Not at hex
      exact woodall_of_strong E' ((no_dicut_iff_strong E').mp hex) k

end OMA.R_wp_woodall_s_conjecture_R1
