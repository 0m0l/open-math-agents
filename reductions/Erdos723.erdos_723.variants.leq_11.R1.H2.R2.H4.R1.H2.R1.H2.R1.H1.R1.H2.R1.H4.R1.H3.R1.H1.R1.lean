import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-! Finite incidence analysis of a weight-nineteen layout. -/

-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def heavyInside (M : Model) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inl p) = true

private def heavyOutside (M : Model) (q : Fin 92) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inr q) = true

private def mediumDegree (M : Model) (p : Points) : Nat :=
  (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, mediumDegree M (.inl p) + 2 * (heavyInside M p).card = 9) ∧
  (∀ p : Fin 92, mediumDegree M (.inr p) + 2 * (heavyOutside M p).card = 4)

private def relabel (M : Model) (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37))
    (r : Equiv.Perm (Fin 68)) (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) : Model :=
  fun l p => M (Equiv.sumCongr e (Equiv.sumCongr f r) l) (Equiv.sumCongr π ε p)

private lemma card_relabel {α : Type} [Fintype α] (e : Equiv.Perm α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  have mapped := filter_map (s := univ) (p := P) (f := e.toEmbedding)
  rw [map_univ_equiv] at mapped
  rw [mapped, card_map]
  rfl

private lemma unique_relabel {α : Type} (e : Equiv.Perm α) {P : α → Prop}
    (h : ∃! x, P x) : ∃! x, P (e x) := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨e.symm x, by simpa only [Equiv.apply_symm_apply] using hx, ?_⟩
  intro y hy
  apply e.injective
  simpa only [Equiv.apply_symm_apply] using hu (e y) hy

private theorem relabel_valid {M : Model} (h : Valid M)
    (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37)) (r : Equiv.Perm (Fin 68))
    (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) :
    Valid (relabel M e f r π ε) := by
  rcases h with ⟨rows, cols, rowPairs, colPairs, five, three, one, inside, outside⟩
  let row := Equiv.sumCongr e (Equiv.sumCongr f r)
  let col := Equiv.sumCongr π ε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; exact (card_relabel col (fun p => M (row l) p = true)).trans (rows (row l))
  · intro p; exact (card_relabel row (fun l => M l (col p) = true)).trans (cols (col p))
  · intro l m ne; exact unique_relabel col (rowPairs (row l) (row m) (row.injective.ne ne))
  · intro p q ne; exact unique_relabel row (colPairs (col p) (col q) (col.injective.ne ne))
  · intro a; exact (card_relabel π (fun p => M (.inl (e a)) (.inl p) = true)).trans (five (e a))
  · intro b; exact (card_relabel π (fun p => M (.inr (.inl (f b))) (.inl p) = true)).trans (three (f b))
  · intro c; exact (card_relabel π (fun p => M (.inr (.inr (r c))) (.inl p) = true)).trans (one (r c))
  · intro p
    have hB : mediumDegree (relabel M e f r π ε) (.inl p) = mediumDegree M (.inl (π p)) :=
      card_relabel f (fun b => M (.inr (.inl b)) (.inl (π p)) = true)
    have hA : (heavyInside (relabel M e f r π ε) p).card = (heavyInside M (π p)).card :=
      card_relabel e (fun a => M (.inl a) (.inl (π p)) = true)
    rw [hB, hA]
    exact inside (π p)
  · intro q
    have hB : mediumDegree (relabel M e f r π ε) (.inr q) = mediumDegree M (.inr (ε q)) :=
      card_relabel f (fun b => M (.inr (.inl b)) (.inr (ε q)) = true)
    have hA : (heavyOutside (relabel M e f r π ε) q).card = (heavyOutside M (ε q)).card :=
      card_relabel e (fun a => M (.inl a) (.inr (ε q)) = true)
    rw [hB, hA]
    exact outside (ε q)

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5], [1, 5], [2, 5], [3, 4, 5], [3], [4], [5], [], [], []] : List (List (Fin 6)))[p.val]!).toFinset

private def HasTriple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37,
    M (.inr (.inl b)) (.inl p) = true ∧
    M (.inr (.inl b)) (.inl q) = true ∧
    M (.inr (.inl b)) (.inl r) = true

private lemma third_point_for_disjoint (M : Model) (hv : Valid M) (hc : ∀ p, heavyInside M p = D p)
    (p q : Fin 19) (hpq : p ≠ q) (hdisj : Disjoint (D p) (D q)) :
    ∃ (b : Fin 37) (t : Fin 19),
      t ≠ p ∧ t ≠ q ∧
      M (.inr (.inl b)) (.inl p) = true ∧
      M (.inr (.inl b)) (.inl q) = true ∧
      M (.inr (.inl b)) (.inl t) = true ∧
      Disjoint (D t) (D p ∪ D q) := by
  have loc (x : Fin 19) (a : Fin 6) : a ∈ D x ↔ M (.inl a) (.inl x) = true := by
    rw [← hc x]
    simp [heavyInside]
  obtain ⟨l, hl, _⟩ := hv.2.2.2.1 (.inl p) (.inl q) (fun h => hpq (Sum.inl.inj h))
  rcases l with a | (b | c)
  · exact False.elim (Finset.disjoint_left.mp hdisj ((loc p a).mpr hl.1) ((loc q a).mpr hl.2))
  · let S := univ.filter fun x : Fin 19 => M (.inr (.inl b)) (.inl x) = true
    have hcard : S.card = 3 := hv.2.2.2.2.2.1 b
    have hne : (S \ ({p, q} : Finset (Fin 19))).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      have hle := Finset.card_le_card hsub
      have h2 : ({p, q} : Finset (Fin 19)).card ≤ 2 :=
        (Finset.card_insert_le p {q}).trans_eq (by simp)
      omega
    obtain ⟨t, ht⟩ := hne
    obtain ⟨htS, htnot⟩ := Finset.mem_sdiff.mp ht
    have htb : M (.inr (.inl b)) (.inl t) = true := (Finset.mem_filter.mp htS).2
    have htp : t ≠ p := fun h => htnot (h ▸ Finset.mem_insert_self _ _)
    have htq : t ≠ q := fun h => htnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ⟨b, t, htp, htq, hl.1, hl.2, htb, Finset.disjoint_left.mpr ?_⟩
    intro a hat hapq
    have hta := (loc t a).mp hat
    obtain ⟨_, _, huniq⟩ := hv.2.2.1 (.inl a) (.inr (.inl b)) (by simp)
    rcases Finset.mem_union.mp hapq with hap | haq
    · exact htp (Sum.inl.inj ((huniq (.inl t) ⟨hta, htb⟩).trans
        (huniq (.inl p) ⟨(loc p a).mp hap, hl.1⟩).symm))
    · exact htq (Sum.inl.inj ((huniq (.inl t) ⟨hta, htb⟩).trans
        (huniq (.inl q) ⟨(loc q a).mp haq, hl.2⟩).symm))
  · let S := univ.filter fun x : Fin 19 => M (.inr (.inr c)) (.inl x) = true
    have hcard : S.card ≤ 1 := (hv.2.2.2.2.2.2.1 c).le
    exact False.elim (hpq (Finset.card_le_one.mp hcard p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.1⟩)
      q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2⟩)))

private lemma triple_symm23 {M : Model} {p q r : Fin 19} (h : HasTriple M p q r) :
    HasTriple M p r q := by
  rcases h with ⟨b, hp, hq, hr⟩
  exact ⟨b, hp, hr, hq⟩

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : HasTriple M p q r) (h2 : HasTriple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have hb : b1 = b2 :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans
      (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm))
  subst hb
  by_contra rs
  let S := univ.filter fun t : Fin 19 => M (.inr (.inl b1)) (.inl t) = true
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
private lemma triple_symm12 {M : Model} {p q r : Fin 19} (h : HasTriple M p q r) :
    HasTriple M q p r := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hq, hp, hr⟩

private lemma clash {M : Model} (v : Valid M) {p q x y : Fin 19}
    (pq : p ≠ q) (xp : x ≠ p) (xq : x ≠ q) (yp : y ≠ p) (yq : y ≠ q) (xy : x ≠ y)
    (hx : HasTriple M p q x) (hy : HasTriple M p q y) : False :=
  xy (triple_unique v pq xp xq yp yq hx hy)


private lemma moveColumns {M : Model} (cols : ∀ p, heavyInside M p = D p)
    (e : Equiv.Perm (Fin 6)) (c : Equiv.Perm (Fin 19))
    (sym : ∀ p a, e a ∈ D (c p) ↔ a ∈ D p) (p : Fin 19) :
    heavyInside (relabel M e 1 1 c 1) p = D p := by
  ext a
  change (a ∈ univ.filter (fun x => M (.inl (e x)) (.inl (c p)) = true)) ↔ _
  have eq : e a ∈ heavyInside M (c p) ↔ a ∈ D p := by rw [cols]; exact sym p a
  simpa only [heavyInside, mem_filter, mem_univ, true_and] using eq

private lemma moveTriple {M : Model} (e : Equiv.Perm (Fin 6)) (c : Equiv.Perm (Fin 19))
    {p q r x y z : Fin 19} (hp : c p = x) (hq : c q = y) (hr : c r = z)
    (h : HasTriple M x y z) : HasTriple (relabel M e 1 1 c 1) p q r := by
  obtain ⟨b, hx, hy, hz⟩ := h
  refine ⟨b, ?_, ?_, ?_⟩
  · change M (.inr (.inl b)) (.inl (c p)) = true
    exact hp.symm ▸ hx
  · change M (.inr (.inl b)) (.inl (c q)) = true
    exact hq.symm ▸ hy
  · change M (.inr (.inl b)) (.inl (c r)) = true
    exact hr.symm ▸ hz

private def EmptyStar (M : Model) : Prop :=
  HasTriple M 12 0 16 ∧ HasTriple M 12 1 17 ∧ HasTriple M 12 2 18

private lemma choices12_0 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 12 0 16 ∨ HasTriple M 12 0 17 ∨ HasTriple M 12 0 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 12 0 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 12 → t ≠ 0 → Disjoint (D t) (D 12 ∪ D 0) →
      t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (⟨b, ha, hp, ht⟩))

private lemma choices12_1 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 12 1 16 ∨ HasTriple M 12 1 17 ∨ HasTriple M 12 1 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 12 1 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 12 → t ≠ 1 → Disjoint (D t) (D 12 ∪ D 1) →
      t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (⟨b, ha, hp, ht⟩))

private lemma choices12_2 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 12 2 16 ∨ HasTriple M 12 2 17 ∨ HasTriple M 12 2 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 12 2 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 12 → t ≠ 2 → Disjoint (D t) (D 12 ∪ D 2) →
      t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (⟨b, ha, hp, ht⟩))

private def Heavy (M : Model) : Prop :=
  HasTriple M 3 7 11 ∨
  HasTriple M 3 8 10 ∨
  HasTriple M 4 6 11 ∨
  HasTriple M 4 8 9 ∨
  HasTriple M 5 6 10 ∨
  HasTriple M 5 7 9



private lemma normalizeEmpty (M : Model) (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    ∃ c : Equiv.Perm (Fin 19), (∀ p : Fin 12, c ⟨p.val, by omega⟩ = ⟨p.val, by omega⟩) ∧
      Valid (relabel M 1 1 1 c 1) ∧ (∀ p, heavyInside (relabel M 1 1 1 c 1) p = D p) ∧
      EmptyStar (relabel M 1 1 1 c 1) := by
  have move (c : Equiv.Perm (Fin 19)) (stable : ∀ p : Fin 12, c ⟨p.val, by omega⟩ = ⟨p.val, by omega⟩)
      (sym : ∀ p a, a ∈ D (c p) ↔ a ∈ D p)
      (star : EmptyStar (relabel M 1 1 1 c 1)) :
      ∃ c : Equiv.Perm (Fin 19), (∀ p : Fin 12, c ⟨p.val, by omega⟩ = ⟨p.val, by omega⟩) ∧
        Valid (relabel M 1 1 1 c 1) ∧ (∀ p, heavyInside (relabel M 1 1 1 c 1) p = D p) ∧
        EmptyStar (relabel M 1 1 1 c 1) :=
    ⟨c, stable, relabel_valid v 1 1 1 c 1, moveColumns cols 1 c sym, star⟩
  rcases choices12_0 v cols with t0_16 | t0_17 | t0_18
  · rcases choices12_1 v cols with t1_16 | t1_17 | t1_18
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t1_16) (triple_symm23 t0_16))
    · rcases choices12_2 v cols with t2_16 | t2_17 | t2_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_16) (triple_symm23 t0_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_17) (triple_symm23 t1_17))
      · refine move 1 (by decide) (by decide) ⟨?_, ?_, ?_⟩
        · exact moveTriple 1 1 (by decide) (by decide) (by decide) t0_16
        · exact moveTriple 1 1 (by decide) (by decide) (by decide) t1_17
        · exact moveTriple 1 1 (by decide) (by decide) (by decide) t2_18
    · rcases choices12_2 v cols with t2_16 | t2_17 | t2_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_16) (triple_symm23 t0_16))
      · refine move (Equiv.swap 17 18) (by decide) (by decide) ⟨?_, ?_, ?_⟩
        · exact moveTriple 1 (Equiv.swap 17 18) (by decide) (by decide) (by decide) t0_16
        · exact moveTriple 1 (Equiv.swap 17 18) (by decide) (by decide) (by decide) t1_18
        · exact moveTriple 1 (Equiv.swap 17 18) (by decide) (by decide) (by decide) t2_17
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_18) (triple_symm23 t1_18))
  · rcases choices12_1 v cols with t1_16 | t1_17 | t1_18
    · rcases choices12_2 v cols with t2_16 | t2_17 | t2_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_16) (triple_symm23 t1_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_17) (triple_symm23 t0_17))
      · refine move (Equiv.swap 16 17) (by decide) (by decide) ⟨?_, ?_, ?_⟩
        · exact moveTriple 1 (Equiv.swap 16 17) (by decide) (by decide) (by decide) t0_17
        · exact moveTriple 1 (Equiv.swap 16 17) (by decide) (by decide) (by decide) t1_16
        · exact moveTriple 1 (Equiv.swap 16 17) (by decide) (by decide) (by decide) t2_18
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t1_17) (triple_symm23 t0_17))
    · rcases choices12_2 v cols with t2_16 | t2_17 | t2_18
      · refine move ((Equiv.swap 16 17).trans (Equiv.swap 16 18)) (by decide) (by decide) ⟨?_, ?_, ?_⟩
        · exact moveTriple 1 ((Equiv.swap 16 17).trans (Equiv.swap 16 18)) (by decide) (by decide) (by decide) t0_17
        · exact moveTriple 1 ((Equiv.swap 16 17).trans (Equiv.swap 16 18)) (by decide) (by decide) (by decide) t1_18
        · exact moveTriple 1 ((Equiv.swap 16 17).trans (Equiv.swap 16 18)) (by decide) (by decide) (by decide) t2_16
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_17) (triple_symm23 t0_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_18) (triple_symm23 t1_18))
  · rcases choices12_1 v cols with t1_16 | t1_17 | t1_18
    · rcases choices12_2 v cols with t2_16 | t2_17 | t2_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_16) (triple_symm23 t1_16))
      · refine move ((Equiv.swap 16 18).trans (Equiv.swap 16 17)) (by decide) (by decide) ⟨?_, ?_, ?_⟩
        · exact moveTriple 1 ((Equiv.swap 16 18).trans (Equiv.swap 16 17)) (by decide) (by decide) (by decide) t0_18
        · exact moveTriple 1 ((Equiv.swap 16 18).trans (Equiv.swap 16 17)) (by decide) (by decide) (by decide) t1_16
        · exact moveTriple 1 ((Equiv.swap 16 18).trans (Equiv.swap 16 17)) (by decide) (by decide) (by decide) t2_17
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_18) (triple_symm23 t0_18))
    · rcases choices12_2 v cols with t2_16 | t2_17 | t2_18
      · refine move (Equiv.swap 16 18) (by decide) (by decide) ⟨?_, ?_, ?_⟩
        · exact moveTriple 1 (Equiv.swap 16 18) (by decide) (by decide) (by decide) t0_18
        · exact moveTriple 1 (Equiv.swap 16 18) (by decide) (by decide) (by decide) t1_17
        · exact moveTriple 1 (Equiv.swap 16 18) (by decide) (by decide) (by decide) t2_16
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_17) (triple_symm23 t1_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_18) (triple_symm23 t0_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t1_18) (triple_symm23 t0_18))


private lemma normalizeHeavy (M : Model) (v : Valid M) (cols : ∀ p, heavyInside M p = D p)
    (heavy : Heavy M) :
    ∃ N : Model, Valid N ∧ (∀ p, heavyInside N p = D p) ∧ HasTriple N 3 7 11 := by
  rcases heavy with h | h | h | h | h | h
  · exact ⟨M, v, cols, h⟩
  · let e : Equiv.Perm (Fin 6) := (Equiv.swap 4 5)
    let c : Equiv.Perm (Fin 19) := ((((Equiv.swap 6 9).trans (Equiv.swap 7 10)).trans (Equiv.swap 8 11)).trans (Equiv.swap 14 15))
    exact ⟨relabel M e 1 1 c 1, relabel_valid v e 1 1 c 1, moveColumns cols e c (by decide +revert),
      moveTriple e c (by decide +revert) (by decide +revert) (by decide +revert) (triple_symm23 h)⟩
  · let e : Equiv.Perm (Fin 6) := (Equiv.swap 3 4)
    let c : Equiv.Perm (Fin 19) := ((((Equiv.swap 3 6).trans (Equiv.swap 4 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 13 14))
    exact ⟨relabel M e 1 1 c 1, relabel_valid v e 1 1 c 1, moveColumns cols e c (by decide +revert),
      moveTriple e c (by decide +revert) (by decide +revert) (by decide +revert) (triple_symm12 h)⟩
  · let e : Equiv.Perm (Fin 6) := ((Equiv.swap 3 5).trans (Equiv.swap 3 4))
    let c : Equiv.Perm (Fin 19) := ((((((((Equiv.swap 3 9).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 10)).trans (Equiv.swap 4 7)).trans (Equiv.swap 5 11)).trans (Equiv.swap 5 8)).trans (Equiv.swap 13 15)).trans (Equiv.swap 13 14))
    exact ⟨relabel M e 1 1 c 1, relabel_valid v e 1 1 c 1, moveColumns cols e c (by decide +revert),
      moveTriple e c (by decide +revert) (by decide +revert) (by decide +revert) (triple_symm12 (triple_symm23 h))⟩
  · let e : Equiv.Perm (Fin 6) := ((Equiv.swap 3 4).trans (Equiv.swap 3 5))
    let c : Equiv.Perm (Fin 19) := ((((((((Equiv.swap 3 6).trans (Equiv.swap 3 9)).trans (Equiv.swap 4 7)).trans (Equiv.swap 4 10)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 11)).trans (Equiv.swap 13 14)).trans (Equiv.swap 13 15))
    exact ⟨relabel M e 1 1 c 1, relabel_valid v e 1 1 c 1, moveColumns cols e c (by decide +revert),
      moveTriple e c (by decide +revert) (by decide +revert) (by decide +revert) (triple_symm23 (triple_symm12 h))⟩
  · let e : Equiv.Perm (Fin 6) := (Equiv.swap 3 5)
    let c : Equiv.Perm (Fin 19) := ((((Equiv.swap 3 9).trans (Equiv.swap 4 10)).trans (Equiv.swap 5 11)).trans (Equiv.swap 13 15))
    exact ⟨relabel M e 1 1 c 1, relabel_valid v e 1 1 c 1, moveColumns cols e c (by decide +revert),
      moveTriple e c (by decide +revert) (by decide +revert) (by decide +revert) (triple_symm12 (triple_symm23 (triple_symm12 h)))⟩

private lemma choices0_5 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 0 5 14 ∨ HasTriple M 0 5 15 ∨ HasTriple M 0 5 16 ∨ HasTriple M 0 5 17 ∨ HasTriple M 0 5 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 0 5 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 5 → Disjoint (D t) (D 0 ∪ D 5) →
      t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))


private lemma choices0_8 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 0 8 13 ∨ HasTriple M 0 8 15 ∨ HasTriple M 0 8 16 ∨ HasTriple M 0 8 17 ∨ HasTriple M 0 8 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 0 8 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 8 → Disjoint (D t) (D 0 ∪ D 8) →
      t = 13 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))


private lemma choices0_11 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 0 11 13 ∨ HasTriple M 0 11 14 ∨ HasTriple M 0 11 16 ∨ HasTriple M 0 11 17 ∨ HasTriple M 0 11 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 0 11 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 11 → Disjoint (D t) (D 0 ∪ D 11) →
      t = 13 ∨ t = 14 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))


private lemma choices0_13 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 0 13 8 ∨ HasTriple M 0 13 11 ∨ HasTriple M 0 13 14 ∨ HasTriple M 0 13 15 ∨ HasTriple M 0 13 16 ∨ HasTriple M 0 13 17 ∨ HasTriple M 0 13 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 0 13 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 13 → Disjoint (D t) (D 0 ∪ D 13) →
      t = 8 ∨ t = 11 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))))


private lemma choices0_14 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 0 14 5 ∨ HasTriple M 0 14 11 ∨ HasTriple M 0 14 13 ∨ HasTriple M 0 14 15 ∨ HasTriple M 0 14 16 ∨ HasTriple M 0 14 17 ∨ HasTriple M 0 14 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 0 14 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 14 → Disjoint (D t) (D 0 ∪ D 14) →
      t = 5 ∨ t = 11 ∨ t = 13 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))))


private lemma choices0_15 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 0 15 5 ∨ HasTriple M 0 15 8 ∨ HasTriple M 0 15 13 ∨ HasTriple M 0 15 14 ∨ HasTriple M 0 15 16 ∨ HasTriple M 0 15 17 ∨ HasTriple M 0 15 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 0 15 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 15 → Disjoint (D t) (D 0 ∪ D 15) →
      t = 5 ∨ t = 8 ∨ t = 13 ∨ t = 14 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))))


private lemma choices0_17 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 0 17 5 ∨ HasTriple M 0 17 8 ∨ HasTriple M 0 17 11 ∨ HasTriple M 0 17 12 ∨ HasTriple M 0 17 13 ∨ HasTriple M 0 17 14 ∨ HasTriple M 0 17 15 ∨ HasTriple M 0 17 16 ∨ HasTriple M 0 17 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 0 17 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 17 → Disjoint (D t) (D 0 ∪ D 17) →
      t = 5 ∨ t = 8 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))))))


private def Pattern1 (M : Model) : Prop :=
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 17 18) ∨
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 8 17 ∧ HasTriple M 0 15 18) ∨
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 8 18 ∧ HasTriple M 0 15 17) ∨
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 17 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 15 18) ∨
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 17 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 13 18) ∨
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 17 ∧ HasTriple M 0 8 18 ∧ HasTriple M 0 13 15) ∨
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 18 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 15 17) ∨
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 18 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 13 17) ∨
  (HasTriple M 0 5 14 ∧ HasTriple M 0 11 18 ∧ HasTriple M 0 8 17 ∧ HasTriple M 0 13 15) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 17 18) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 11 17 ∧ HasTriple M 0 14 18) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 11 18 ∧ HasTriple M 0 14 17) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 17 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 14 18) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 17 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 13 18) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 17 ∧ HasTriple M 0 11 18 ∧ HasTriple M 0 13 14) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 18 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 14 17) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 18 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 13 17) ∨
  (HasTriple M 0 5 15 ∧ HasTriple M 0 8 18 ∧ HasTriple M 0 11 17 ∧ HasTriple M 0 13 14)

private def Pattern2 (M : Model) : Prop :=
  (HasTriple M 0 5 17 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 15 18) ∨
  (HasTriple M 0 5 17 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 11 18 ∧ HasTriple M 0 14 15) ∨
  (HasTriple M 0 5 17 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 14 18) ∨
  (HasTriple M 0 5 17 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 13 18) ∨
  (HasTriple M 0 5 17 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 11 18 ∧ HasTriple M 0 13 14) ∨
  (HasTriple M 0 5 17 ∧ HasTriple M 0 8 18 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 14 15) ∨
  (HasTriple M 0 5 17 ∧ HasTriple M 0 8 18 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 13 15) ∨
  (HasTriple M 0 5 18 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 15 17) ∨
  (HasTriple M 0 5 18 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 11 17 ∧ HasTriple M 0 14 15) ∨
  (HasTriple M 0 5 18 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 14 17) ∨
  (HasTriple M 0 5 18 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 13 17) ∨
  (HasTriple M 0 5 18 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 11 17 ∧ HasTriple M 0 13 14) ∨
  (HasTriple M 0 5 18 ∧ HasTriple M 0 8 17 ∧ HasTriple M 0 11 13 ∧ HasTriple M 0 14 15) ∨
  (HasTriple M 0 5 18 ∧ HasTriple M 0 8 17 ∧ HasTriple M 0 11 14 ∧ HasTriple M 0 13 15)

def H1 : Prop :=
  ∀ M : Model, Valid M → (∀ p, heavyInside M p = D p) → (HasTriple M 3 7 11) →
    EmptyStar M → Pattern1 M → False

def H2 : Prop :=
  ∀ M : Model, Valid M → (∀ p, heavyInside M p = D p) → (HasTriple M 3 7 11) →
    EmptyStar M → Pattern2 M → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2
  rintro ⟨original, valid, columns, heavy⟩
  have facts : Heavy original := by
    rcases heavy with ⟨b, h | h | h | h | h | h⟩
    · exact Or.inl (⟨b, h.1, h.2.1, h.2.2⟩)
    · exact Or.inr (Or.inl (⟨b, h.1, h.2.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inl (⟨b, h.1, h.2.1, h.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, h.1, h.2.1, h.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, h.1, h.2.1, h.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, h.1, h.2.1, h.2.2⟩)))))
  obtain ⟨pre, pv, pc, ph⟩ := normalizeHeavy original valid columns facts
  obtain ⟨c, stable, v, cols, star⟩ := normalizeEmpty pre pv pc
  let M := relabel pre 1 1 1 c 1
  have facts : HasTriple M 3 7 11 := moveTriple 1 c (stable 3) (stable 7) (stable 11) ph
  have ⟨fixed0, fixed1, fixed2⟩ := star
  have fixed3 := facts
  rcases choices0_5 v cols with t0_5_14 | t0_5_15 | t0_5_16 | t0_5_17 | t0_5_18
  · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
    · rcases choices0_8 v cols with t0_8_13 | t0_8_15 | t0_8_16 | t0_8_17 | t0_8_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_13) (triple_symm23 t0_11_13))
      · rcases choices0_17 v cols with t0_17_5 | t0_17_8 | t0_17_11 | t0_17_12 | t0_17_13 | t0_17_14 | t0_17_15 | t0_17_16 | t0_17_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_5) t0_5_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_8) t0_8_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_11) t0_11_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_12) (triple_symm12 fixed0))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_13) (triple_symm23 t0_11_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_14) (triple_symm23 t0_5_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h1 M v cols facts star (Or.inl (⟨t0_5_14, t0_11_13, t0_8_15, t0_17_18⟩))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_16) (triple_symm23 (triple_symm12 fixed0)))
      · rcases choices0_15 v cols with t0_15_5 | t0_15_8 | t0_15_13 | t0_15_14 | t0_15_16 | t0_15_17 | t0_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_5) t0_5_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_8) t0_8_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_13) (triple_symm23 t0_11_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_14) (triple_symm23 t0_5_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_17) (triple_symm23 t0_8_17))
        · exact h1 M v cols facts star (Or.inr (Or.inl (⟨t0_5_14, t0_11_13, t0_8_17, t0_15_18⟩)))
      · rcases choices0_15 v cols with t0_15_5 | t0_15_8 | t0_15_13 | t0_15_14 | t0_15_16 | t0_15_17 | t0_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_5) t0_5_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_8) t0_8_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_13) (triple_symm23 t0_11_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_14) (triple_symm23 t0_5_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inl (⟨t0_5_14, t0_11_13, t0_8_18, t0_15_17⟩))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_18) (triple_symm23 t0_8_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_14) (triple_symm23 t0_5_14))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
    · rcases choices0_8 v cols with t0_8_13 | t0_8_15 | t0_8_16 | t0_8_17 | t0_8_18
      · rcases choices0_15 v cols with t0_15_5 | t0_15_8 | t0_15_13 | t0_15_14 | t0_15_16 | t0_15_17 | t0_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_5) t0_5_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_8) t0_8_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_13) (triple_symm23 t0_8_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_14) (triple_symm23 t0_5_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_17) (triple_symm23 t0_11_17))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_14, t0_11_17, t0_8_13, t0_15_18⟩)))))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_5_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_11_17))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_14, t0_11_17, t0_8_15, t0_13_18⟩))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_16) (triple_symm23 (triple_symm12 fixed0)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_17) (triple_symm23 t0_11_17))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_5_14))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_14, t0_11_17, t0_8_18, t0_13_15⟩)))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_11_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_8_18))
    · rcases choices0_8 v cols with t0_8_13 | t0_8_15 | t0_8_16 | t0_8_17 | t0_8_18
      · rcases choices0_15 v cols with t0_15_5 | t0_15_8 | t0_15_13 | t0_15_14 | t0_15_16 | t0_15_17 | t0_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_5) t0_5_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_8) t0_8_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_13) (triple_symm23 t0_8_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_14) (triple_symm23 t0_5_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_14, t0_11_18, t0_8_13, t0_15_17⟩))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_18) (triple_symm23 t0_11_18))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_5_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_14, t0_11_18, t0_8_15, t0_13_17⟩)))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_11_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_16) (triple_symm23 (triple_symm12 fixed0)))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_5_14))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_14, t0_11_18, t0_8_17, t0_13_15⟩))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_8_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_11_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_18) (triple_symm23 t0_11_18))
  · rcases choices0_8 v cols with t0_8_13 | t0_8_15 | t0_8_16 | t0_8_17 | t0_8_18
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_13) (triple_symm23 t0_8_13))
      · rcases choices0_17 v cols with t0_17_5 | t0_17_8 | t0_17_11 | t0_17_12 | t0_17_13 | t0_17_14 | t0_17_15 | t0_17_16 | t0_17_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_5) t0_5_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_8) t0_8_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_11) t0_11_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_12) (triple_symm12 fixed0))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_13) (triple_symm23 t0_8_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_14) (triple_symm23 t0_11_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_17_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_15, t0_8_13, t0_11_14, t0_17_18⟩)))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_8_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_17) (triple_symm23 t0_11_17))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_15, t0_8_13, t0_11_17, t0_14_18⟩))))))))))))
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_8_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_15, t0_8_13, t0_11_18, t0_14_17⟩)))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_18) (triple_symm23 t0_11_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_15) (triple_symm23 t0_5_15))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_16) (triple_symm23 (triple_symm12 fixed0)))
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_11_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_17) (triple_symm23 t0_8_17))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_15, t0_8_17, t0_11_13, t0_14_18⟩))))))))))))))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_11_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_8_17))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_15, t0_8_17, t0_11_14, t0_13_18⟩)))))))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_17) (triple_symm23 t0_8_17))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_18)
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_15, t0_8_17, t0_11_18, t0_13_14⟩))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_8_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_11_18))
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_11_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_15, t0_8_18, t0_11_13, t0_14_17⟩)))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_18) (triple_symm23 t0_8_18))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_11_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_15, t0_8_18, t0_11_14, t0_13_17⟩))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_8_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_17)
        · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t0_5_15, t0_8_18, t0_11_17, t0_13_14⟩))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_5_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_11_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_8_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_18) (triple_symm23 t0_8_18))
  · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_5_16) (triple_symm23 (triple_symm12 fixed0)))
  · rcases choices0_8 v cols with t0_8_13 | t0_8_15 | t0_8_16 | t0_8_17 | t0_8_18
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_13) (triple_symm23 t0_8_13))
      · rcases choices0_15 v cols with t0_15_5 | t0_15_8 | t0_15_13 | t0_15_14 | t0_15_16 | t0_15_17 | t0_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_5) t0_5_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_8) t0_8_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_13) (triple_symm23 t0_8_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_14) (triple_symm23 t0_11_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_17) (triple_symm23 t0_5_17))
        · exact h2 M v cols facts star (Or.inl (⟨t0_5_17, t0_8_13, t0_11_14, t0_15_18⟩))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_17) (triple_symm23 t0_5_17))
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_8_13))
        · exact h2 M v cols facts star (Or.inr (Or.inl (⟨t0_5_17, t0_8_13, t0_11_18, t0_14_15⟩)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_17) (triple_symm23 t0_5_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_18) (triple_symm23 t0_11_18))
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_11_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_17) (triple_symm23 t0_5_17))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inl (⟨t0_5_17, t0_8_15, t0_11_13, t0_14_18⟩))))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_11_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_5_17))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_17, t0_8_15, t0_11_14, t0_13_18⟩)))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_17) (triple_symm23 t0_5_17))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_18)
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_17, t0_8_15, t0_11_18, t0_13_14⟩))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_5_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_11_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_16) (triple_symm23 (triple_symm12 fixed0)))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_17) (triple_symm23 t0_5_17))
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_11_13))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_17, t0_8_18, t0_11_13, t0_14_15⟩)))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_17) (triple_symm23 t0_5_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_18) (triple_symm23 t0_8_18))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_11_14))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_17, t0_8_18, t0_11_14, t0_13_15⟩))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_5_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_8_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_17) (triple_symm23 t0_5_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_18) (triple_symm23 t0_8_18))
  · rcases choices0_8 v cols with t0_8_13 | t0_8_15 | t0_8_16 | t0_8_17 | t0_8_18
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_13) (triple_symm23 t0_8_13))
      · rcases choices0_15 v cols with t0_15_5 | t0_15_8 | t0_15_13 | t0_15_14 | t0_15_16 | t0_15_17 | t0_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_5) t0_5_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_8) t0_8_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_13) (triple_symm23 t0_8_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_14) (triple_symm23 t0_11_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_18, t0_8_13, t0_11_14, t0_15_17⟩)))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_15_18) (triple_symm23 t0_5_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_8_13))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_18, t0_8_13, t0_11_17, t0_14_15⟩))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_17) (triple_symm23 t0_11_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_18) (triple_symm23 t0_5_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_18) (triple_symm23 t0_5_18))
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_11_13))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_18, t0_8_15, t0_11_13, t0_14_17⟩)))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_18) (triple_symm23 t0_5_18))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_11_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_18, t0_8_15, t0_11_14, t0_13_17⟩))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_5_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_17)
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_18, t0_8_15, t0_11_17, t0_13_14⟩)))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_15) (triple_symm23 t0_8_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_11_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_5_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_18) (triple_symm23 t0_5_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_16) (triple_symm23 (triple_symm12 fixed0)))
    · rcases choices0_11 v cols with t0_11_13 | t0_11_14 | t0_11_16 | t0_11_17 | t0_11_18
      · rcases choices0_14 v cols with t0_14_5 | t0_14_11 | t0_14_13 | t0_14_15 | t0_14_16 | t0_14_17 | t0_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_5) t0_5_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_11) t0_11_13)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_13) (triple_symm23 t0_11_13))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t0_5_18, t0_8_17, t0_11_13, t0_14_15⟩))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_17) (triple_symm23 t0_8_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_14_18) (triple_symm23 t0_5_18))
      · rcases choices0_13 v cols with t0_13_8 | t0_13_11 | t0_13_14 | t0_13_15 | t0_13_16 | t0_13_17 | t0_13_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_8) t0_8_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_11) t0_11_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_14) (triple_symm23 t0_11_14))
        · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t0_5_18, t0_8_17, t0_11_14, t0_13_15⟩))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_16) (triple_symm23 (triple_symm12 fixed0)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_17) (triple_symm23 t0_8_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_13_18) (triple_symm23 t0_5_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_16) (triple_symm23 (triple_symm12 fixed0)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_17) (triple_symm23 t0_8_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_11_18) (triple_symm23 t0_5_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t0_8_18) (triple_symm23 t0_5_18))

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
