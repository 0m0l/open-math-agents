import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Normalize Pattern1 via the 14 ↔ 15 automorphism, normalize all five 3-secants
through point 0 via the {16, 17, 18} automorphism, and classify the 3-secants
through (5, 6) and (5, 7).
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def layout (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1],[0,2],[1,2],[0,3],[1,3],[2,3],[0,4],[1,4],[2,5],[3,4,5],
     [0],[1],[2],[3],[4],[4],[5],[5],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private def Base (M : Model) : Prop :=
  Valid M ∧ (∀ p : Fin 19, A M (.inl p) = layout p) ∧
  Triple M 0 9 12 ∧ Triple M 1 9 11 ∧ Triple M 2 9 10

private def NoSmall (M : Model) : Prop :=
  ∀ b : Fin 37,
    (univ.filter fun p : Fin 9 => T M b (.inl ⟨p.val, by omega⟩) = true).card ≤ 2

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triple_symm12 {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M q p r := by
  rcases h with ⟨b, hp, hq, hr⟩; exact ⟨b, hq, hp, hr⟩

private lemma triple_symm23 {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M p r q := by
  rcases h with ⟨b, hp, hq, hr⟩; exact ⟨b, hp, hr, hq⟩

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : Triple M p q r) (h2 : Triple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have hb : b1 = b2 :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans
      (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm))
  subst hb
  by_contra rs
  let S := univ.filter fun t : Fin 19 => T M b1 (.inl t) = true
  have hsub : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r, s} : Finset (Fin 19)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [rs]
    · simp [rq.symm, sq.symm]
    · simp [pq, rp.symm, sp.symm]
  have hle := card_le_card hsub
  have hS : S.card = 3 := valid.2.2.2.2.2.1 b1
  omega

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y, yes, only⟩ := h
  refine ⟨e.symm y, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using yes
  · intro x hx
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using only (e x) hx

private def reindexP (σ : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M l ((Equiv.sumCongr σ (Equiv.refl (Fin 92))) p)

private lemma valid_reindexP (σ : Equiv.Perm (Fin 19)) {M : Model} (v : Valid M) :
    Valid (reindexP σ M) := by
  rcases v with ⟨rowSizes, colSizes, rowPairs, colPairs, aSizes, bSizes, cSizes, inside, outside⟩
  let c := Equiv.sumCongr σ (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M l p = true)).trans (rowSizes l)
  · intro p
    exact colSizes (c p)
  · intro l m neq
    exact unique_relabel c (fun p => M l p = true ∧ M m p = true) (rowPairs l m neq)
  · intro p q neq
    exact colPairs (c p) (c q) (fun h => neq (c.injective h))
  · intro a
    exact (card_filter_relabel σ (fun p : Fin 19 => M (.inl a) (.inl p) = true)).trans (aSizes a)
  · intro b
    exact (card_filter_relabel σ (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true)).trans (bSizes b)
  · intro c0
    exact (card_filter_relabel σ (fun p : Fin 19 => M (.inr (.inr c0)) (.inl p) = true)).trans (cSizes c0)
  · intro p
    exact inside (σ p)
  · intro p
    exact outside p

private lemma base_reindexP (σ : Equiv.Perm (Fin 19)) {M : Model} (base : Base M)
    (hlay : ∀ p : Fin 19, layout (σ p) = layout p)
    (h0 : σ 0 = 0) (h1 : σ 1 = 1) (h2 : σ 2 = 2) (h9 : σ 9 = 9)
    (h10 : σ 10 = 10) (h11 : σ 11 = 11) (h12 : σ 12 = 12) :
    Base (reindexP σ M) := by
  refine ⟨valid_reindexP σ base.1, ?_, ?_, ?_, ?_⟩
  · intro p
    change A M (.inl (σ p)) = layout p
    rw [base.2.1 (σ p), hlay p]
  · change Triple M (σ 0) (σ 9) (σ 12); rw [h0, h9, h12]; exact base.2.2.1
  · change Triple M (σ 1) (σ 9) (σ 11); rw [h1, h9, h11]; exact base.2.2.2.1
  · change Triple M (σ 2) (σ 9) (σ 10); rw [h2, h9, h10]; exact base.2.2.2.2

private lemma noSmall_reindexP (σ : Equiv.Perm (Fin 19)) {M : Model} (h : NoSmall M)
    (hfix : ∀ p : Fin 9, σ ⟨p.val, by omega⟩ = ⟨p.val, by omega⟩) :
    NoSmall (reindexP σ M) := by
  intro b
  have heq : (univ.filter fun p : Fin 9 => T (reindexP σ M) b (.inl ⟨p.val, by omega⟩) = true) =
      (univ.filter fun p : Fin 9 => T M b (.inl ⟨p.val, by omega⟩) = true) := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    change T M b (.inl (σ ⟨p.val, by omega⟩)) = true ↔ T M b (.inl ⟨p.val, by omega⟩) = true
    rw [hfix p]
  rw [heq]
  exact h b

private lemma triple_reindexP (σ : Equiv.Perm (Fin 19)) {M : Model} {p q r : Fin 19}
    (h : Triple M (σ p) (σ q) (σ r)) : Triple (reindexP σ M) p q r := h

private lemma not_share {M : Model} (v : Valid M) {a b c d : Fin 19}
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) (cd : c ≠ d)
    (h1 : Triple M a b c) (h2 : Triple M a b d) : False :=
  cd (triple_unique v ab ca cb da db h1 h2)

private lemma choices0u {M : Model} (base : Base M) {u : Fin 19}
    (hu : u = 16 ∨ u = 17 ∨ u = 18) :
    Triple M 0 u 5 ∨ Triple M 0 u 13 ∨ Triple M 0 u 14 ∨ Triple M 0 u 15 := by
  have hne : (0 : Fin 19) ≠ u := by rcases hu with rfl | rfl | rfl <;> decide
  have hdisj : Disjoint (layout 0) (layout u) := by rcases hu with rfl | rfl | rfl <;> decide
  obtain ⟨r, hr0, hru, hd0, hdu, ht⟩ := triangle M base.1 base.2.1 0 u hne hdisj
  have hc : ∀ t : Fin 19, t ≠ 0 → t ≠ u → Disjoint (layout t) (layout 0) →
      Disjoint (layout t) (layout u) → t = 5 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by
    rcases hu with rfl | rfl | rfl <;> decide
  rcases hc r hr0 hru hd0 hdu with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ht
  · exfalso
    have h012 : Triple M 0 12 9 := triple_symm23 base.2.2.1
    have h012' : Triple M 0 12 u := triple_symm23 ht
    have hu0 : u ≠ 0 := by rcases hu with rfl | rfl | rfl <;> decide
    have hu12 : u ≠ 12 := by rcases hu with rfl | rfl | rfl <;> decide
    have h9u : (9 : Fin 19) ≠ u := by rcases hu with rfl | rfl | rfl <;> decide
    exact not_share base.1 (by decide) (by decide) (by decide) hu0 hu12 h9u h012 h012'
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr (Or.inl ht))
  · exact Or.inr (Or.inr (Or.inr ht))

private lemma choices0u_avoid13 {M : Model} (base : Base M) {u : Fin 19}
    (hu : u = 16 ∨ u = 17 ∨ u = 18) (h80 : Triple M 8 0 13) :
    Triple M 0 5 u ∨ Triple M 0 14 u ∨ Triple M 0 15 u := by
  have h013 : Triple M 0 13 8 := triple_symm23 (triple_symm12 h80)
  have no13 : ¬ Triple M 0 u 13 := by
    intro h
    have hu0 : u ≠ 0 := by rcases hu with rfl | rfl | rfl <;> decide
    have hu13 : u ≠ 13 := by rcases hu with rfl | rfl | rfl <;> decide
    have h8u : (8 : Fin 19) ≠ u := by rcases hu with rfl | rfl | rfl <;> decide
    exact not_share base.1 (by decide) (by decide) (by decide) hu0 hu13 h8u h013 (triple_symm23 h)
  rcases choices0u base hu with h5 | h13 | h14 | h15
  · exact Or.inl (triple_symm23 h5)
  · exact (no13 h13).elim
  · exact Or.inr (Or.inl (triple_symm23 h14))
  · exact Or.inr (Or.inr (triple_symm23 h15))

private lemma normalize0_13 {M : Model} (base : Base M) (h80 : Triple M 8 0 13) :
    ∃ σ : Equiv.Perm (Fin 19),
      (∀ p : Fin 19, p.val < 16 → σ p = p) ∧
      (∀ p : Fin 19, layout (σ p) = layout p) ∧
      Triple (reindexP σ M) 0 5 16 ∧
      Triple (reindexP σ M) 0 14 17 ∧
      Triple (reindexP σ M) 0 15 18 := by
  have c16 := choices0u_avoid13 base (Or.inl rfl) h80
  have c17 := choices0u_avoid13 base (Or.inr (Or.inl rfl)) h80
  have c18 := choices0u_avoid13 base (Or.inr (Or.inr rfl)) h80
  have clash : ∀ {a u v : Fin 19},
      (a = 5 ∨ a = 14 ∨ a = 15) →
      (u = 16 ∨ u = 17 ∨ u = 18) →
      (v = 16 ∨ v = 17 ∨ v = 18) →
      u ≠ v → ¬ (Triple M 0 a u ∧ Triple M 0 a v) := by
    intro a u v ha hu hv huv ⟨h1, h2⟩
    have h0a : (0 : Fin 19) ≠ a := by rcases ha with rfl | rfl | rfl <;> decide
    have hu0 : u ≠ 0 := by rcases hu with rfl | rfl | rfl <;> decide
    have hua : u ≠ a := by rcases ha with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> decide
    have hv0 : v ≠ 0 := by rcases hv with rfl | rfl | rfl <;> decide
    have hva : v ≠ a := by rcases ha with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
    exact not_share base.1 h0a hu0 hua hv0 hva huv h1 h2
  have mk (σ : Equiv.Perm (Fin 19))
      (hfix : ∀ p : Fin 19, p.val < 16 → σ p = p)
      (hlay : ∀ p : Fin 19, layout (σ p) = layout p)
      (t1 : Triple M 0 5 (σ 16)) (t2 : Triple M 0 14 (σ 17)) (t3 : Triple M 0 15 (σ 18)) :
      ∃ τ : Equiv.Perm (Fin 19),
        (∀ p : Fin 19, p.val < 16 → τ p = p) ∧
        (∀ p : Fin 19, layout (τ p) = layout p) ∧
        Triple (reindexP τ M) 0 5 16 ∧
        Triple (reindexP τ M) 0 14 17 ∧
        Triple (reindexP τ M) 0 15 18 := by
    refine ⟨σ, hfix, hlay, ?_, ?_, ?_⟩
    · exact triple_reindexP σ (by rw [hfix 0 (by decide), hfix 5 (by decide)]; exact t1)
    · exact triple_reindexP σ (by rw [hfix 0 (by decide), hfix 14 (by decide)]; exact t2)
    · exact triple_reindexP σ (by rw [hfix 0 (by decide), hfix 15 (by decide)]; exact t3)
  rcases c16 with h16 | h16 | h16 <;>
  rcases c17 with h17 | h17 | h17 <;>
  rcases c18 with h18 | h18 | h18
  · exact (clash (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim
  · exact (clash (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim
  · exact (clash (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim
  · exact (clash (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) ⟨h16, h18⟩).elim
  · exact (clash (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) ⟨h17, h18⟩).elim
  · exact mk 1 (by decide) (by decide) h16 h17 h18
  · exact (clash (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) ⟨h16, h18⟩).elim
  · exact mk (Equiv.swap 17 18) (by decide) (by decide) h16 h18 h17
  · exact (clash (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) ⟨h17, h18⟩).elim
  · exact (clash (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) ⟨h17, h18⟩).elim
  · exact (clash (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) ⟨h16, h18⟩).elim
  · exact mk (Equiv.swap 16 17) (by decide) (by decide) h17 h16 h18
  · exact (clash (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim
  · exact (clash (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim
  · exact (clash (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim
  · exact mk (Equiv.swap 16 18 * Equiv.swap 17 18) (by decide) (by decide) h18 h16 h17
  · exact (clash (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) ⟨h16, h18⟩).elim
  · exact (clash (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) ⟨h17, h18⟩).elim
  · exact (clash (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) ⟨h17, h18⟩).elim
  · exact mk (Equiv.swap 16 17 * Equiv.swap 17 18) (by decide) (by decide) h17 h18 h16
  · exact (clash (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) ⟨h16, h18⟩).elim
  · exact mk (Equiv.swap 16 18) (by decide) (by decide) h18 h17 h16
  · exact (clash (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) ⟨h17, h18⟩).elim
  · exact (clash (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) ⟨h16, h18⟩).elim
  · exact (clash (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim
  · exact (clash (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim
  · exact (clash (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ⟨h16, h17⟩).elim

private lemma choices5_6 {M : Model} (base : Base M) :
    Triple M 5 6 11 ∨ Triple M 5 6 16 ∨ Triple M 5 6 17 ∨ Triple M 5 6 18 := by
  obtain ⟨r, hr5, hr6, hd5, hd6, ht⟩ := triangle M base.1 base.2.1 5 6 (by decide) (by decide)
  have hc : ∀ t : Fin 19, t ≠ 5 → t ≠ 6 → Disjoint (layout t) (layout 5) →
      Disjoint (layout t) (layout 6) → t = 11 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases hc r hr5 hr6 hd5 hd6 with rfl | rfl | rfl | rfl <;> tauto

private lemma choices5_7 {M : Model} (base : Base M) :
    Triple M 5 7 10 ∨ Triple M 5 7 16 ∨ Triple M 5 7 17 ∨ Triple M 5 7 18 := by
  obtain ⟨r, hr5, hr7, hd5, hd7, ht⟩ := triangle M base.1 base.2.1 5 7 (by decide) (by decide)
  have hc : ∀ t : Fin 19, t ≠ 5 → t ≠ 7 → Disjoint (layout t) (layout 5) →
      Disjoint (layout t) (layout 7) → t = 10 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases hc r hr5 hr7 hd5 hd7 with rfl | rfl | rfl | rfl <;> tauto

def H1 : Prop :=
  ∀ M : Model, Base M → NoSmall M →
    Triple M 8 0 13 → Triple M 8 3 14 → Triple M 8 4 15 → Triple M 8 6 11 → Triple M 8 7 10 →
    Triple M 0 5 16 → Triple M 0 14 17 → Triple M 0 15 18 →
    Triple M 5 6 17 → Triple M 5 7 18 → False

def H2 : Prop :=
  ∀ M : Model, Base M → NoSmall M →
    Triple M 8 0 13 → Triple M 8 3 14 → Triple M 8 4 15 → Triple M 8 6 11 → Triple M 8 7 10 →
    Triple M 0 5 16 → Triple M 0 14 17 → Triple M 0 15 18 →
    Triple M 5 6 18 → Triple M 5 7 17 → False

theorem main : H1 → H2 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 M base hsmall pat
  have finish : ∀ {N : Model}, Base N → NoSmall N →
      Triple N 8 0 13 → Triple N 8 3 14 → Triple N 8 4 15 → Triple N 8 6 11 → Triple N 8 7 10 → False := by
    intro N bN nsN t0 t3 t4 t6 t7
    obtain ⟨σ, hfix, hlay, z0, z1, z2⟩ := normalize0_13 bN t0
    have b' : Base (reindexP σ N) := base_reindexP σ bN hlay
      (hfix 0 (by decide)) (hfix 1 (by decide)) (hfix 2 (by decide)) (hfix 9 (by decide))
      (hfix 10 (by decide)) (hfix 11 (by decide)) (hfix 12 (by decide))
    have ns' : NoSmall (reindexP σ N) :=
      noSmall_reindexP σ nsN (fun p => hfix ⟨p.val, by omega⟩ (Nat.lt_trans p.isLt (by decide)))
    have tr : ∀ {p q r : Fin 19}, p.val < 16 → q.val < 16 → r.val < 16 →
        Triple N p q r → Triple (reindexP σ N) p q r := fun hp hq hr h =>
      triple_reindexP σ (by rw [hfix _ hp, hfix _ hq, hfix _ hr]; exact h)
    have t0' := tr (by decide) (by decide) (by decide) t0
    have t3' := tr (by decide) (by decide) (by decide) t3
    have t4' := tr (by decide) (by decide) (by decide) t4
    have t6' := tr (by decide) (by decide) (by decide) t6
    have t7' := tr (by decide) (by decide) (by decide) t7
    have h56 : Triple (reindexP σ N) 5 6 17 ∨ Triple (reindexP σ N) 5 6 18 := by
      rcases choices5_6 b' with h | h | h | h
      · exact (not_share b'.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (triple_symm23 (triple_symm12 h)) (triple_symm23 (triple_symm12 t6'))).elim
      · exact (not_share b'.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (triple_symm23 h) (triple_symm23 (triple_symm12 z0))).elim
      · exact Or.inl h
      · exact Or.inr h
    have h57 : Triple (reindexP σ N) 5 7 17 ∨ Triple (reindexP σ N) 5 7 18 := by
      rcases choices5_7 b' with h | h | h | h
      · exact (not_share b'.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (triple_symm23 (triple_symm12 h)) (triple_symm23 (triple_symm12 t7'))).elim
      · exact (not_share b'.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (triple_symm23 h) (triple_symm23 (triple_symm12 z0))).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases h56 with a | a <;> rcases h57 with b | b
    · exact not_share b'.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (triple_symm23 a) (triple_symm23 b)
    · exact h1 (reindexP σ N) b' ns' t0' t3' t4' t6' t7' z0 z1 z2 a b
    · exact h2 (reindexP σ N) b' ns' t0' t3' t4' t6' t7' z0 z1 z2 a b
    · exact not_share b'.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (triple_symm23 a) (triple_symm23 b)
  rcases pat with ⟨t0, t3, t4, t6, t7⟩ | ⟨t0, t3, t4, t6, t7⟩
  · exact finish base hsmall t0 t3 t4 t6 t7
  · exact finish
      (base_reindexP (Equiv.swap 14 15) base (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (noSmall_reindexP (Equiv.swap 14 15) hsmall (by decide))
      (triple_reindexP (Equiv.swap 14 15) t0)
      (triple_reindexP (Equiv.swap 14 15) t3)
      (triple_reindexP (Equiv.swap 14 15) t4)
      (triple_reindexP (Equiv.swap 14 15) t6)
      (triple_reindexP (Equiv.swap 14 15) t7)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
