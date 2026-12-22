import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-! Finite incidence analysis of a weight-nineteen layout. -/

-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1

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

private def Low (M : Model) : Prop :=
  ∀ b : Fin 37,
      (univ.filter fun p : Fin 12 =>
        M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2

private theorem excludesSmall {M : Model} (h : Low M)
    {p q r : Fin 12} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ¬ HasTriple M (Fin.castLE (by decide) p) (Fin.castLE (by decide) q)
      (Fin.castLE (by decide) r) := by
  rintro ⟨b, hp, hq, hr⟩
  let S := univ.filter fun t : Fin 12 => M (.inr (.inl b)) (.inl ⟨t.val, by omega⟩) = true
  have hs : ({p, q, r} : Finset (Fin 12)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r} : Finset (Fin 12)).card = 3 := by
    rw [card_insert_of_notMem, card_pair qr]
    simp [pq, pr]
  have hle := card_le_card hs
  rw [hcard] at hle
  have hb : S.card ≤ 2 := h b
  omega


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

private lemma choices3_2 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 2 14 ∨ HasTriple M 3 2 15 ∨ HasTriple M 3 2 16 ∨ HasTriple M 3 2 17 ∨ HasTriple M 3 2 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 2 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 2 → Disjoint (D t) (D 3 ∪ D 2) →
      t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))


private lemma choices3_7 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 7 11 ∨ HasTriple M 3 7 15 ∨ HasTriple M 3 7 16 ∨ HasTriple M 3 7 17 ∨ HasTriple M 3 7 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 7 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 7 → Disjoint (D t) (D 3 ∪ D 7) →
      t = 11 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))


private lemma choices3_8 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 8 10 ∨ HasTriple M 3 8 15 ∨ HasTriple M 3 8 16 ∨ HasTriple M 3 8 17 ∨ HasTriple M 3 8 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 8 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 8 → Disjoint (D t) (D 3 ∪ D 8) →
      t = 10 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))


private lemma choices3_10 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 10 8 ∨ HasTriple M 3 10 14 ∨ HasTriple M 3 10 16 ∨ HasTriple M 3 10 17 ∨ HasTriple M 3 10 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 10 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 10 → Disjoint (D t) (D 3 ∪ D 10) →
      t = 8 ∨ t = 14 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))


private lemma choices3_11 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 11 7 ∨ HasTriple M 3 11 14 ∨ HasTriple M 3 11 16 ∨ HasTriple M 3 11 17 ∨ HasTriple M 3 11 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 11 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 11 → Disjoint (D t) (D 3 ∪ D 11) →
      t = 7 ∨ t = 14 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))


private def Pattern1 (M : Model) : Prop :=
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 17 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 18) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 17 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 15) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 18 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 17) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 18 ∧ HasTriple M 3 7 17 ∧ HasTriple M 3 8 15) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 16 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 18) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 16 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 15) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 18 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 16) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 18 ∧ HasTriple M 3 7 16 ∧ HasTriple M 3 8 15) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 16 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 17) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 16 ∧ HasTriple M 3 7 17 ∧ HasTriple M 3 8 15) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 17 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 16) ∨
  (HasTriple M 3 2 14 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 17 ∧ HasTriple M 3 7 16 ∧ HasTriple M 3 8 15) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 16 ∧ HasTriple M 3 8 17 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 18) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 16 ∧ HasTriple M 3 8 17 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 16 ∧ HasTriple M 3 8 18 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 16 ∧ HasTriple M 3 8 18 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 17 ∧ HasTriple M 3 8 16 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 18) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 17 ∧ HasTriple M 3 8 16 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 17 ∧ HasTriple M 3 8 18 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 16) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 17 ∧ HasTriple M 3 8 18 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 16 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 16 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 17 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 16) ∨
  (HasTriple M 3 2 15 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 17 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 14)

private def Pattern2 (M : Model) : Prop :=
  (HasTriple M 3 2 16 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 17 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 18) ∨
  (HasTriple M 3 2 16 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 17 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 16 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 18 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 2 16 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 18 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 16 ∧ HasTriple M 3 7 17 ∧ HasTriple M 3 8 15 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 18) ∨
  (HasTriple M 3 2 16 ∧ HasTriple M 3 7 17 ∧ HasTriple M 3 8 15 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 16 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 15 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 2 16 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 15 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 17 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 16 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 18) ∨
  (HasTriple M 3 2 17 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 16 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 17 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 18 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 16) ∨
  (HasTriple M 3 2 17 ∧ HasTriple M 3 7 15 ∧ HasTriple M 3 8 18 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 17 ∧ HasTriple M 3 7 16 ∧ HasTriple M 3 8 15 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 18) ∨
  (HasTriple M 3 2 17 ∧ HasTriple M 3 7 16 ∧ HasTriple M 3 8 15 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 2 17 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 15 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 16) ∨
  (HasTriple M 3 2 17 ∧ HasTriple M 3 7 18 ∧ HasTriple M 3 8 15 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 14)

def H1 : Prop :=
  ∀ M : Model, Valid M → (∀ p, heavyInside M p = D p) → (Low M) →
    EmptyStar M → Pattern1 M → False

def H2 : Prop :=
  ∀ M : Model, Valid M → (∀ p, heavyInside M p = D p) → (Low M) →
    EmptyStar M → Pattern2 M → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2
  rintro ⟨original, valid, columns, low⟩
  have originalLow : Low original := low
  obtain ⟨c, stable, v, cols, star⟩ := normalizeEmpty original valid columns
  let M := relabel original 1 1 1 c 1
  have facts : Low M := by
    intro b
    change (univ.filter fun p : Fin 12 =>
      original (.inr (.inl b)) (.inl (c ⟨p.val, by omega⟩)) = true).card ≤ 2
    simp only [stable]
    exact originalLow b
  have ⟨fixed0, fixed1, fixed2⟩ := star
  have no3_7_11 : ¬ HasTriple M 3 7 11 :=
    excludesSmall facts (p := 3) (q := 7) (r := 11) (by decide) (by decide) (by decide)
  have no3_8_10 : ¬ HasTriple M 3 8 10 :=
    excludesSmall facts (p := 3) (q := 8) (r := 10) (by decide) (by decide) (by decide)
  rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
  · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
    · exact no3_8_10 (triple_symm23 t3_10_8)
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_2_14))
    · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
      · exact no3_7_11 (triple_symm23 t3_11_7)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
      · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
        · exact no3_7_11 t3_7_11
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_7_15))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_10_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_11_17))
          · exact h1 M v cols facts star (Or.inl (⟨t3_2_14, t3_10_16, t3_11_17, t3_7_15, t3_8_18⟩))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_16) (triple_symm23 t3_10_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_17) (triple_symm23 t3_11_17))
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact h1 M v cols facts star (Or.inr (Or.inl (⟨t3_2_14, t3_10_16, t3_11_17, t3_7_18, t3_8_15⟩)))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_10_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_11_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_7_18))
      · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
        · exact no3_7_11 t3_7_11
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_7_15))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_10_16))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_16, t3_11_18, t3_7_15, t3_8_17⟩))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_11_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_16) (triple_symm23 t3_10_16))
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_16, t3_11_18, t3_7_17, t3_8_15⟩)))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_10_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_7_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_11_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_18) (triple_symm23 t3_11_18))
    · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
      · exact no3_7_11 (triple_symm23 t3_11_7)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
      · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
        · exact no3_7_11 t3_7_11
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_7_15))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_11_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_10_17))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_17, t3_11_16, t3_7_15, t3_8_18⟩))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_16) (triple_symm23 t3_11_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_17) (triple_symm23 t3_10_17))
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_17, t3_11_16, t3_7_18, t3_8_15⟩)))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_11_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_10_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_7_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
      · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
        · exact no3_7_11 t3_7_11
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_7_15))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_17, t3_11_18, t3_7_15, t3_8_16⟩))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_10_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_11_18))
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_17, t3_11_18, t3_7_16, t3_8_15⟩)))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_7_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_10_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_11_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_17) (triple_symm23 t3_10_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_18) (triple_symm23 t3_11_18))
    · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
      · exact no3_7_11 (triple_symm23 t3_11_7)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
      · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
        · exact no3_7_11 t3_7_11
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_7_15))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_11_16))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_18, t3_11_16, t3_7_15, t3_8_17⟩))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_10_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_16) (triple_symm23 t3_11_16))
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_18, t3_11_16, t3_7_17, t3_8_15⟩)))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_11_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_7_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_10_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_18) (triple_symm23 t3_10_18))
      · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
        · exact no3_7_11 t3_7_11
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_7_15))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_18, t3_11_17, t3_7_15, t3_8_16⟩))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_11_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_10_18))
        · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
          · exact no3_8_10 t3_8_10
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_14, t3_10_18, t3_11_17, t3_7_16, t3_8_15⟩)))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_7_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_11_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_10_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_17) (triple_symm23 t3_11_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_18) (triple_symm23 t3_10_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_10_18))
  · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
    · exact no3_7_11 t3_7_11
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_15) (triple_symm23 t3_2_15))
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_2_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_7_16))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_7_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_8_17))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_16, t3_8_17, t3_10_14, t3_11_18⟩))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_7_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_8_17))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_16, t3_8_17, t3_10_18, t3_11_14⟩)))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_7_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_8_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_10_18))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_7_16))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_16, t3_8_18, t3_10_14, t3_11_17⟩))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_7_16))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_16, t3_8_18, t3_10_17, t3_11_14⟩)))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_7_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_8_18))
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_2_15))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_8_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_7_17))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_17, t3_8_16, t3_10_14, t3_11_18⟩))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_8_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_7_17))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_17, t3_8_16, t3_10_18, t3_11_14⟩)))))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_8_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_7_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_10_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_7_17))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_17, t3_8_18, t3_10_14, t3_11_16⟩))))))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_7_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_17, t3_8_18, t3_10_16, t3_11_14⟩)))))))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_7_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_7_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_8_18))
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_2_15))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_8_16))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_18, t3_8_16, t3_10_14, t3_11_17⟩))))))))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_8_16))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_18, t3_8_16, t3_10_17, t3_11_14⟩)))))))))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_8_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_7_18))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_15, t3_7_18, t3_8_17, t3_10_14, t3_11_16⟩))))))))))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_8_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h1 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t3_2_15, t3_7_18, t3_8_17, t3_10_16, t3_11_14⟩))))))))))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_8_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_8_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_7_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_7_18))
  · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
    · exact no3_7_11 t3_7_11
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_7_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_2_16))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_8_17))
          · exact h2 M v cols facts star (Or.inl (⟨t3_2_16, t3_7_15, t3_8_17, t3_10_14, t3_11_18⟩))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_8_17))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h2 M v cols facts star (Or.inr (Or.inl (⟨t3_2_16, t3_7_15, t3_8_17, t3_10_18, t3_11_14⟩)))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_8_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_10_18))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inl (⟨t3_2_16, t3_7_15, t3_8_18, t3_10_14, t3_11_17⟩))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_16, t3_7_15, t3_8_18, t3_10_17, t3_11_14⟩)))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_8_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_16) (triple_symm23 t3_2_16))
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_7_17))
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_16, t3_7_17, t3_8_15, t3_10_14, t3_11_18⟩))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_7_17))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_16, t3_7_17, t3_8_15, t3_10_18, t3_11_14⟩)))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_7_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_10_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_2_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_7_17))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_7_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_7_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_8_18))
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_16, t3_7_18, t3_8_15, t3_10_14, t3_11_17⟩))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_16, t3_7_18, t3_8_15, t3_10_17, t3_11_14⟩)))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_7_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_2_16))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_8_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_8_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_7_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_7_18))
  · rcases choices3_7 v cols with t3_7_11 | t3_7_15 | t3_7_16 | t3_7_17 | t3_7_18
    · exact no3_7_11 t3_7_11
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_15) (triple_symm23 t3_7_15))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_8_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_17, t3_7_15, t3_8_16, t3_10_14, t3_11_18⟩))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_8_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_17, t3_7_15, t3_8_16, t3_10_18, t3_11_14⟩)))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_8_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_10_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_2_17))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_17, t3_7_15, t3_8_18, t3_10_14, t3_11_16⟩))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_17, t3_7_15, t3_8_18, t3_10_16, t3_11_14⟩)))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_8_18))
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_7_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_17, t3_7_16, t3_8_15, t3_10_14, t3_11_18⟩))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_7_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_17, t3_7_16, t3_8_15, t3_10_18, t3_11_14⟩)))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_7_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_10_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_16) (triple_symm23 t3_7_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_2_17))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_7_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_8_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_7_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_8_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_7_17) (triple_symm23 t3_2_17))
    · rcases choices3_8 v cols with t3_8_10 | t3_8_15 | t3_8_16 | t3_8_17 | t3_8_18
      · exact no3_8_10 t3_8_10
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_2_17, t3_7_18, t3_8_15, t3_10_14, t3_11_16⟩))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact h2 M v cols facts star (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t3_2_17, t3_7_18, t3_8_15, t3_10_16, t3_11_14⟩))))))))))))))))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_7_18))
      · rcases choices3_10 v cols with t3_10_8 | t3_10_14 | t3_10_16 | t3_10_17 | t3_10_18
        · exact no3_8_10 (triple_symm23 t3_10_8)
        · rcases choices3_11 v cols with t3_11_7 | t3_11_14 | t3_11_16 | t3_11_17 | t3_11_18
          · exact no3_7_11 (triple_symm23 t3_11_7)
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_8_16))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
          · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 t3_7_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_8_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_7_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_17) (triple_symm23 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_8_18) (triple_symm23 t3_7_18))
  · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_2_18)) (triple_symm23 (triple_symm12 fixed2)))

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
