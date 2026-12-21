import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-! Finite incidence analysis of a weight-nineteen layout. -/

-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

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

private def masks : List Nat := [3, 5, 6, 9, 10, 17, 20, 33, 44, 50, 2, 4, 8, 8, 16, 16, 32, 32, 0]
private def D (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => (masks.getD p.val 0).testBit a.val

private def Exterior (M : Model) : Prop :=
  let E := ([24] ++ (List.finRange 6).flatMap fun a => List.replicate ([6,6,6,5,5,6].getD a.val 0) (2^a.val))
  ∀ (a : Fin 6) (q : Fin 92), M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val

private def Single (M : Model) : Prop :=
  let g := (List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p
  ∀ (c : Fin 68) (p : Fin 19), M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)

private def Fixed (M : Model) (s : Fin 3) : Prop :=
  let T : List (Fin 19 × Fin 19) := ([[(0,14),(5,10),(15,18),(1,12),(3,11),(13,18)],[(0,14),(5,10),(15,18),(1,12),(3,18),(11,13)],[(0,14),(5,18),(10,15),(1,12),(3,18),(11,13)]]).getD s.val []
  ∀ (b : Fin 6) p, let t : Fin 19 := if b.val < 3 then 8 else 9; let u := T.getD b.val (0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t ∨ p = u.1 ∨ p = u.2)

private def ColumnBits (M : Model) : Prop :=
  ∀ (a : Fin 6) (p : Fin 19), M (.inl a) (.inl p) = (masks.getD p.val 0).testBit a.val

private lemma columns {M : Model} (h : ColumnBits M) (p : Fin 19) :
    heavyInside M p = D p := by
  ext a
  simp [heavyInside, D, h a p]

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


private def key (M : Model) (b : Fin 37) : Nat :=
  ∑ p : Fin 19, if M (.inr (.inl b)) (.inl p) then 2 ^ p.val else 0

private def tailRow (b : Fin 31) : Fin 37 := finSumFinEquiv (.inr b : Fin 6 ⊕ Fin 31)

private def Ordered (M : Model) : Prop :=
  Monotone fun b => key M (tailRow b)

private lemma orderRows (M : Model) (v : Valid M) :
    ∃ f : Equiv.Perm (Fin 37), (∀ b : Fin 6, f ⟨b.val, by omega⟩ = ⟨b.val, by omega⟩) ∧
      Valid (relabel M 1 f 1 1 1) ∧ Ordered (relabel M 1 f 1 1 1) := by
  let rank (b : Fin 31) := 31 * key M (tailRow b) + b.val
  have inj : Function.Injective rank := by
    intro x y he
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    dsimp [rank] at he
    omega
  let order : LinearOrder (Fin 31) := LinearOrder.lift' rank inj
  let iso := @Finset.orderIsoOfFin (Fin 31) order univ 31 (by simp)
  let e : Equiv.Perm (Fin 31) :=
    iso.toEquiv.trans (Equiv.subtypeUnivEquiv (fun _ => mem_univ _))
  let f : Equiv.Perm (Fin 37) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 6)) e).trans finSumFinEquiv)
  have f_tail (a : Fin 31) : f (tailRow a) = tailRow (e a) := by
    simp [f, tailRow]
  refine ⟨f, ?_, relabel_valid v 1 f 1 1 1, ?_⟩
  · intro b
    change f (finSumFinEquiv (.inl b : Fin 6 ⊕ Fin 31)) = finSumFinEquiv (.inl b : Fin 6 ⊕ Fin 31)
    simp [f]
  · intro a b le
    have hr : rank (e a) ≤ rank (e b) := (iso.map_rel_iff).2 le
    have ha := (e a).isLt
    have hb := (e b).isLt
    change key M (f (tailRow a)) ≤ key M (f (tailRow b))
    rw [f_tail, f_tail]
    dsimp [rank] at hr
    omega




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


private lemma choices3_6 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 6 10 ∨ HasTriple M 3 6 16 ∨ HasTriple M 3 6 17 ∨ HasTriple M 3 6 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 6 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 6 → Disjoint (D t) (D 3 ∪ D 6) →
      t = 10 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩)))


private lemma choices3_10 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 10 6 ∨ HasTriple M 3 10 11 ∨ HasTriple M 3 10 14 ∨ HasTriple M 3 10 15 ∨ HasTriple M 3 10 16 ∨ HasTriple M 3 10 17 ∨ HasTriple M 3 10 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 10 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 10 → Disjoint (D t) (D 3 ∪ D 10) →
      t = 6 ∨ t = 11 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))))


private lemma choices3_11 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 11 9 ∨ HasTriple M 3 11 10 ∨ HasTriple M 3 11 14 ∨ HasTriple M 3 11 15 ∨ HasTriple M 3 11 16 ∨ HasTriple M 3 11 17 ∨ HasTriple M 3 11 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 11 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 11 → Disjoint (D t) (D 3 ∪ D 11) →
      t = 9 ∨ t = 10 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))))


private lemma choices3_14 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 14 2 ∨ HasTriple M 3 14 10 ∨ HasTriple M 3 14 11 ∨ HasTriple M 3 14 16 ∨ HasTriple M 3 14 17 ∨ HasTriple M 3 14 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 14 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 14 → Disjoint (D t) (D 3 ∪ D 14) →
      t = 2 ∨ t = 10 ∨ t = 11 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩)))))


private lemma choices3_15 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 15 2 ∨ HasTriple M 3 15 10 ∨ HasTriple M 3 15 11 ∨ HasTriple M 3 15 16 ∨ HasTriple M 3 15 17 ∨ HasTriple M 3 15 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 15 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 15 → Disjoint (D t) (D 3 ∪ D 15) →
      t = 2 ∨ t = 10 ∨ t = 11 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩)))))


private lemma choices3_16 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 16 2 ∨ HasTriple M 3 16 6 ∨ HasTriple M 3 16 10 ∨ HasTriple M 3 16 11 ∨ HasTriple M 3 16 14 ∨ HasTriple M 3 16 15 ∨ HasTriple M 3 16 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 16 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 16 → Disjoint (D t) (D 3 ∪ D 16) →
      t = 2 ∨ t = 6 ∨ t = 10 ∨ t = 11 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))))


private lemma choices3_17 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p) :
    HasTriple M 3 17 2 ∨ HasTriple M 3 17 6 ∨ HasTriple M 3 17 10 ∨ HasTriple M 3 17 11 ∨ HasTriple M 3 17 14 ∨ HasTriple M 3 17 15 ∨ HasTriple M 3 17 18 := by
  obtain ⟨b, t, hta, htp, ha, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 3 17 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 17 → Disjoint (D t) (D 3 ∪ D 17) →
      t = 2 ∨ t = 6 ∨ t = 10 ∨ t = 11 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by decide
  rcases opts t hta htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨b, ha, hp, ht⟩)
  · exact Or.inr (Or.inl (⟨b, ha, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨b, ha, hp, ht⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, ha, hp, ht⟩))))))


private def Pattern0 (M : Model) : Prop :=
  (HasTriple M 3 6 10 ∧ HasTriple M 3 15 2 ∧ HasTriple M 3 16 14 ∧ HasTriple M 3 17 18) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 15 2 ∧ HasTriple M 3 16 18 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 15 16 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 17 18) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 15 16 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 18) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 15 16 ∧ HasTriple M 3 2 18 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 15 17 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 16 18) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 15 17 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 18) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 15 17 ∧ HasTriple M 3 2 18 ∧ HasTriple M 3 14 16) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 15 2 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 17 18) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 15 2 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 14 18) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 15 2 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 15 10 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 17 18) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 15 10 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 18) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 15 10 ∧ HasTriple M 3 2 18 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 15 17 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 18) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 15 17 ∧ HasTriple M 3 2 18 ∧ HasTriple M 3 10 14) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 15 2 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 16 18) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 15 2 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 14 18) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 15 2 ∧ HasTriple M 3 10 18 ∧ HasTriple M 3 14 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 15 10 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 16 18) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 15 10 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 18) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 15 10 ∧ HasTriple M 3 2 18 ∧ HasTriple M 3 14 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 15 16 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 18) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 15 16 ∧ HasTriple M 3 2 18 ∧ HasTriple M 3 10 14) ∨
  (HasTriple M 3 6 18 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 16 10 ∧ HasTriple M 3 15 17) ∨
  (HasTriple M 3 6 18 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 16 15 ∧ HasTriple M 3 10 17) ∨
  (HasTriple M 3 6 18 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 16 10 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 18 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 16 14 ∧ HasTriple M 3 10 17) ∨
  (HasTriple M 3 6 18 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 10 ∧ HasTriple M 3 15 17) ∨
  (HasTriple M 3 6 18 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 17 ∧ HasTriple M 3 10 15) ∨
  (HasTriple M 3 6 18 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 10 ∧ HasTriple M 3 15 16) ∨
  (HasTriple M 3 6 18 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 16 ∧ HasTriple M 3 10 15)

private def Pattern1 (M : Model) : Prop :=
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 16 11 ∧ HasTriple M 3 15 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 16 15 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 16 11 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 16 14 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 11 ∧ HasTriple M 3 15 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 17 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 11 ∧ HasTriple M 3 15 16) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 16 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 11 ∧ HasTriple M 3 15 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 15 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 11 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 10 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 11 ∧ HasTriple M 3 10 15) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 11 ∧ HasTriple M 3 15 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 15 ∧ HasTriple M 3 11 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 11 ∧ HasTriple M 3 14 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 10 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 11 ∧ HasTriple M 3 10 15)

private def Pattern2 (M : Model) : Prop :=
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 16 11 ∧ HasTriple M 3 15 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 16 15 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 16 11 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 16 14 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 11 ∧ HasTriple M 3 15 17) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 14 17 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 11 ∧ HasTriple M 3 15 16) ∨
  (HasTriple M 3 6 10 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 14 16 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 11 ∧ HasTriple M 3 15 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 11 ∧ HasTriple M 3 14 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 17) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 17 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 6 16 ∧ HasTriple M 3 2 17 ∧ HasTriple M 3 15 11 ∧ HasTriple M 3 10 14) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 11 ∧ HasTriple M 3 15 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 14 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 15) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 11 ∧ HasTriple M 3 14 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 14 ∧ HasTriple M 3 11 16) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 15 ∧ HasTriple M 3 10 16 ∧ HasTriple M 3 11 14) ∨
  (HasTriple M 3 6 17 ∧ HasTriple M 3 2 16 ∧ HasTriple M 3 15 11 ∧ HasTriple M 3 10 14)

set_option maxHeartbeats 0 in
private lemma classify0 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p)
    (rows : Fixed M 0) : Pattern0 M := by
  have fixed0 : HasTriple M 0 8 14 := by
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (rows 0 0).trans (by decide)
    · exact (rows 0 8).trans (by decide)
    · exact (rows 0 14).trans (by decide)
  have fixed1 : HasTriple M 5 8 10 := by
    refine ⟨1, ?_, ?_, ?_⟩
    · exact (rows 1 5).trans (by decide)
    · exact (rows 1 8).trans (by decide)
    · exact (rows 1 10).trans (by decide)
  have fixed2 : HasTriple M 8 15 18 := by
    refine ⟨2, ?_, ?_, ?_⟩
    · exact (rows 2 8).trans (by decide)
    · exact (rows 2 15).trans (by decide)
    · exact (rows 2 18).trans (by decide)
  have fixed3 : HasTriple M 1 9 12 := by
    refine ⟨3, ?_, ?_, ?_⟩
    · exact (rows 3 1).trans (by decide)
    · exact (rows 3 9).trans (by decide)
    · exact (rows 3 12).trans (by decide)
  have fixed4 : HasTriple M 3 9 11 := by
    refine ⟨4, ?_, ?_, ?_⟩
    · exact (rows 4 3).trans (by decide)
    · exact (rows 4 9).trans (by decide)
    · exact (rows 4 11).trans (by decide)
  have fixed5 : HasTriple M 9 13 18 := by
    refine ⟨5, ?_, ?_, ?_⟩
    · exact (rows 5 9).trans (by decide)
    · exact (rows 5 13).trans (by decide)
    · exact (rows 5 18).trans (by decide)
  rcases choices3_6 v cols with t3_6_10 | t3_6_16 | t3_6_17 | t3_6_18
  · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
    · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 (triple_symm23 t3_15_2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_10)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_10) (triple_symm23 t3_6_10))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_11) (triple_symm23 fixed4))
      · rcases choices3_17 v cols with t3_17_2 | t3_17_6 | t3_17_10 | t3_17_11 | t3_17_14 | t3_17_15 | t3_17_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_17_2)) (triple_symm12 (triple_symm23 t3_15_2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_6) t3_6_10)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_14) (triple_symm23 t3_16_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_15) t3_15_2)
        · exact Or.inl (⟨t3_6_10, t3_15_2, t3_16_14, t3_17_18⟩)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_15) t3_15_2)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 (triple_symm23 t3_15_2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) t3_16_18)
        · exact Or.inr (Or.inl (⟨t3_6_10, t3_15_2, t3_16_18, t3_14_17⟩))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_16_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) (triple_symm23 t3_6_10))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 fixed4))
    · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
      · rcases choices3_17 v cols with t3_17_2 | t3_17_6 | t3_17_10 | t3_17_11 | t3_17_14 | t3_17_15 | t3_17_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_17_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_6) t3_6_10)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_15) t3_15_16)
        · exact Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_15_16, t3_2_14, t3_17_18⟩)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_15) t3_15_16)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_16) (triple_symm23 t3_15_16))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_15_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_2_17))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_15_16, t3_2_17, t3_14_18⟩))))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_15_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_15_16, t3_2_18, t3_14_17⟩)))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_2_18))
    · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
      · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_10)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_15) t3_15_17)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_15_17, t3_2_14, t3_16_18⟩))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_15) t3_15_17)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_15_17))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_15_17, t3_2_16, t3_14_18⟩)))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_17) (triple_symm23 t3_15_17))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_15_17, t3_2_18, t3_14_16⟩))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_15_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_2_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
  · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
      · rcases choices3_17 v cols with t3_17_2 | t3_17_6 | t3_17_10 | t3_17_11 | t3_17_14 | t3_17_15 | t3_17_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_17_2)) (triple_symm12 (triple_symm23 t3_15_2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_6) t3_6_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_10) t3_10_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_14) (triple_symm23 t3_10_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_15) t3_15_2)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_15_2, t3_10_14, t3_17_18⟩)))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) t3_15_2)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 (triple_symm23 t3_15_2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) t3_10_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_10_17))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_15_2, t3_10_17, t3_14_18⟩))))))))))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 (triple_symm23 t3_15_2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) t3_10_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_15_2, t3_10_18, t3_14_17⟩)))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_10_18))
    · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
      · rcases choices3_17 v cols with t3_17_2 | t3_17_6 | t3_17_10 | t3_17_11 | t3_17_14 | t3_17_15 | t3_17_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_17_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_6) t3_6_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_10) (triple_symm23 t3_15_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_17_15) t3_15_10)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_15_10, t3_2_14, t3_17_18⟩))))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_15) t3_15_10)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_16) (triple_symm23 t3_6_16))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_15_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_2_17))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_15_10, t3_2_17, t3_14_18⟩)))))))))))))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_15_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_15_10, t3_2_18, t3_14_17⟩))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_2_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) (triple_symm23 t3_6_16))
    · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) t3_15_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_15_17))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_15_17, t3_2_14, t3_10_18⟩)))))))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_15) t3_15_17)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_16) (triple_symm23 t3_6_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_17) (triple_symm23 t3_15_17))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_15_17, t3_2_18, t3_10_14⟩))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) t3_15_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_15_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_2_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
  · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
      · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 (triple_symm23 t3_15_2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_10) t3_10_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_14) (triple_symm23 t3_10_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_15) t3_15_2)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_15_2, t3_10_14, t3_16_18⟩)))))))))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) t3_15_2)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 (triple_symm23 t3_15_2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) t3_10_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_10_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_6_17))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_15_2, t3_10_16, t3_14_18⟩))))))))))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 (triple_symm23 t3_15_2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) t3_10_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_15_2, t3_10_18, t3_14_16⟩)))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_10_18))
    · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
      · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_10) (triple_symm23 t3_15_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_15) t3_15_10)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_15_10, t3_2_14, t3_16_18⟩))))))))))))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_15) t3_15_10)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_15_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_6_17))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_15_10, t3_2_16, t3_14_18⟩)))))))))))))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_17) (triple_symm23 t3_6_17))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_18))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_15_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_15_10, t3_2_18, t3_14_16⟩))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_2_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 fixed4))
    · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) t3_15_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_15_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_15_16, t3_2_14, t3_10_18⟩)))))))))))))))))))))))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_15) t3_15_16)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_16) (triple_symm23 t3_15_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_17) (triple_symm23 t3_6_17))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_15_16, t3_2_18, t3_10_14⟩))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) t3_15_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_15_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_2_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_17) (triple_symm23 t3_6_17))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
  · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
    · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 t3_2_14))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_18)
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) (triple_symm23 t3_16_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) t3_16_10)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_18, t3_2_14, t3_16_10, t3_15_17⟩)))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_11) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_14) (triple_symm23 t3_2_14))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) (triple_symm23 t3_16_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) t3_16_15)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_18, t3_2_14, t3_16_15, t3_10_17⟩))))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_6_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_18) (triple_symm23 t3_6_18))
    · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 t3_2_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_18)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_16_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) t3_16_10)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_18, t3_2_15, t3_16_10, t3_14_17⟩)))))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_6_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_11) (triple_symm23 fixed4))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_16_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) t3_16_14)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_18, t3_2_15, t3_16_14, t3_10_17⟩))))))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_6_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_15) (triple_symm23 t3_2_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_18) (triple_symm23 t3_6_18))
    · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_16))
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) (triple_symm23 t3_14_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) (triple_symm23 t3_2_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_18, t3_2_16, t3_14_10, t3_15_17⟩)))))))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_2_16))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) t3_14_17)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_18, t3_2_16, t3_14_17, t3_10_15⟩))))))))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_14_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_6_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_6_18))
    · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_17))
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) (triple_symm23 t3_14_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 fixed4))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_18, t3_2_17, t3_14_10, t3_15_16⟩)))))))))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 fixed4))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_18)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 fixed4))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) t3_14_16)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t3_6_18, t3_2_17, t3_14_16, t3_10_15⟩)))))))))))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_14_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 t3_6_18))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 t3_6_18))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_18) (triple_symm23 t3_6_18))

set_option maxHeartbeats 0 in
private lemma classify1 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p)
    (rows : Fixed M 1) : Pattern1 M := by
  have fixed0 : HasTriple M 0 8 14 := by
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (rows 0 0).trans (by decide)
    · exact (rows 0 8).trans (by decide)
    · exact (rows 0 14).trans (by decide)
  have fixed1 : HasTriple M 5 8 10 := by
    refine ⟨1, ?_, ?_, ?_⟩
    · exact (rows 1 5).trans (by decide)
    · exact (rows 1 8).trans (by decide)
    · exact (rows 1 10).trans (by decide)
  have fixed2 : HasTriple M 8 15 18 := by
    refine ⟨2, ?_, ?_, ?_⟩
    · exact (rows 2 8).trans (by decide)
    · exact (rows 2 15).trans (by decide)
    · exact (rows 2 18).trans (by decide)
  have fixed3 : HasTriple M 1 9 12 := by
    refine ⟨3, ?_, ?_, ?_⟩
    · exact (rows 3 1).trans (by decide)
    · exact (rows 3 9).trans (by decide)
    · exact (rows 3 12).trans (by decide)
  have fixed4 : HasTriple M 3 9 18 := by
    refine ⟨4, ?_, ?_, ?_⟩
    · exact (rows 4 3).trans (by decide)
    · exact (rows 4 9).trans (by decide)
    · exact (rows 4 18).trans (by decide)
  have fixed5 : HasTriple M 9 11 13 := by
    refine ⟨5, ?_, ?_, ?_⟩
    · exact (rows 5 9).trans (by decide)
    · exact (rows 5 11).trans (by decide)
    · exact (rows 5 13).trans (by decide)
  rcases choices3_6 v cols with t3_6_10 | t3_6_16 | t3_6_17 | t3_6_18
  · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
    · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 t3_2_14))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_10)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_10) (triple_symm23 t3_6_10))
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_16_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) t3_16_11)
        · exact Or.inl (⟨t3_6_10, t3_2_14, t3_16_11, t3_15_17⟩)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_14) (triple_symm23 t3_2_14))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_16_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) t3_16_15)
        · exact Or.inr (Or.inl (⟨t3_6_10, t3_2_14, t3_16_15, t3_11_17⟩))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_18) (triple_symm23 fixed4))
    · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 t3_2_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_10)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_10) (triple_symm23 t3_6_10))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 t3_16_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) t3_16_11)
        · exact Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_15, t3_16_11, t3_14_17⟩)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_16_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) t3_16_14)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_15, t3_16_14, t3_11_17⟩))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_15) (triple_symm23 t3_2_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_18) (triple_symm23 fixed4))
    · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_14_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) (triple_symm23 t3_2_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_16, t3_14_11, t3_15_17⟩)))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_2_16))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) t3_14_17)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_16, t3_14_17, t3_11_15⟩))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_14_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
    · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_14_11))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_17, t3_14_11, t3_15_16⟩)))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) t3_14_16)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_17, t3_14_16, t3_11_15⟩))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_14_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_18) (triple_symm23 fixed4))
  · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) t3_10_11)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_10_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_14, t3_10_11, t3_15_17⟩)))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_2_14))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_10_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_14, t3_10_15, t3_11_17⟩))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_14, t3_10_17, t3_11_15⟩)))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) t3_10_11)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 t3_10_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_15, t3_10_11, t3_14_17⟩))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_15, t3_10_14, t3_11_17⟩)))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) (triple_symm23 t3_2_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_17)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_15, t3_10_17, t3_11_14⟩))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_16) (triple_symm23 t3_6_16))
    · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_17))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_14_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) t3_14_10)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_17, t3_14_10, t3_11_15⟩)))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 t3_14_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) t3_14_11)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_17, t3_14_11, t3_10_15⟩))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_6_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_18) (triple_symm23 fixed4))
  · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_10) t3_10_11)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_10_11))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_14, t3_10_11, t3_15_16⟩)))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_15_18)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_2_14))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_15)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_10_15))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_14, t3_10_15, t3_11_16⟩))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_14, t3_10_16, t3_11_15⟩)))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) t3_10_11)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 t3_10_11))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_15, t3_10_11, t3_14_16⟩))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_15, t3_10_14, t3_11_16⟩)))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_15) (triple_symm23 t3_2_15))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_16)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_15, t3_10_16, t3_11_14⟩))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
    · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_16))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_14_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) t3_14_10)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_16, t3_14_10, t3_11_15⟩)))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 t3_14_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) t3_14_11)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t3_6_17, t3_2_16, t3_14_11, t3_10_15⟩)))))))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_2_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_6_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_17) (triple_symm23 t3_6_17))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_18) (triple_symm23 fixed4))
  · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_6_18) (triple_symm23 fixed4))

set_option maxHeartbeats 0 in
private lemma classify2 {M : Model} (v : Valid M) (cols : ∀ p, heavyInside M p = D p)
    (rows : Fixed M 2) : Pattern2 M := by
  have fixed0 : HasTriple M 0 8 14 := by
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (rows 0 0).trans (by decide)
    · exact (rows 0 8).trans (by decide)
    · exact (rows 0 14).trans (by decide)
  have fixed1 : HasTriple M 5 8 18 := by
    refine ⟨1, ?_, ?_, ?_⟩
    · exact (rows 1 5).trans (by decide)
    · exact (rows 1 8).trans (by decide)
    · exact (rows 1 18).trans (by decide)
  have fixed2 : HasTriple M 8 10 15 := by
    refine ⟨2, ?_, ?_, ?_⟩
    · exact (rows 2 8).trans (by decide)
    · exact (rows 2 10).trans (by decide)
    · exact (rows 2 15).trans (by decide)
  have fixed3 : HasTriple M 1 9 12 := by
    refine ⟨3, ?_, ?_, ?_⟩
    · exact (rows 3 1).trans (by decide)
    · exact (rows 3 9).trans (by decide)
    · exact (rows 3 12).trans (by decide)
  have fixed4 : HasTriple M 3 9 18 := by
    refine ⟨4, ?_, ?_, ?_⟩
    · exact (rows 4 3).trans (by decide)
    · exact (rows 4 9).trans (by decide)
    · exact (rows 4 18).trans (by decide)
  have fixed5 : HasTriple M 9 11 13 := by
    refine ⟨5, ?_, ?_, ?_⟩
    · exact (rows 5 9).trans (by decide)
    · exact (rows 5 11).trans (by decide)
    · exact (rows 5 13).trans (by decide)
  rcases choices3_6 v cols with t3_6_10 | t3_6_16 | t3_6_17 | t3_6_18
  · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
    · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 t3_2_14))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_10)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_10) (triple_symm23 t3_6_10))
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 (triple_symm12 t3_15_10))) (triple_symm23 (triple_symm12 fixed2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_16_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) t3_16_11)
        · exact Or.inl (⟨t3_6_10, t3_2_14, t3_16_11, t3_15_17⟩)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_14) (triple_symm23 t3_2_14))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_16_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) t3_16_15)
        · exact Or.inr (Or.inl (⟨t3_6_10, t3_2_14, t3_16_15, t3_11_17⟩))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_18) (triple_symm23 fixed4))
    · rcases choices3_16 v cols with t3_16_2 | t3_16_6 | t3_16_10 | t3_16_11 | t3_16_14 | t3_16_15 | t3_16_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_16_2)) (triple_symm12 t3_2_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_6) t3_6_10)
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_10) (triple_symm23 t3_6_10))
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 t3_16_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) t3_16_11)
        · exact Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_15, t3_16_11, t3_14_17⟩)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_16_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) t3_16_14)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_15, t3_16_14, t3_11_17⟩))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_15) (triple_symm23 t3_2_15))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_16_18) (triple_symm23 fixed4))
    · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 (triple_symm12 t3_15_10))) (triple_symm23 (triple_symm12 fixed2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_14_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) (triple_symm23 t3_2_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_16, t3_14_11, t3_15_17⟩)))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_2_16))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) t3_14_17)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_16, t3_14_17, t3_11_15⟩))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_14_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
    · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) (triple_symm23 t3_6_10))
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 (triple_symm12 t3_15_10))) (triple_symm23 (triple_symm12 fixed2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_14_11))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_17, t3_14_11, t3_15_16⟩)))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_18) (triple_symm23 fixed4))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) (triple_symm23 t3_6_10))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) t3_14_16)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_10, t3_2_17, t3_14_16, t3_11_15⟩))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_14_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_18) (triple_symm23 fixed4))
  · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 (triple_symm12 t3_15_10))) (triple_symm23 (triple_symm12 fixed2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_10_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_14, t3_10_11, t3_15_17⟩)))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_2_14))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_10_15)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_14, t3_10_17, t3_11_15⟩))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) t3_10_11)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 t3_10_11))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_15, t3_10_11, t3_14_17⟩)))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_6_16))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_15, t3_10_14, t3_11_17⟩))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_10_15)) (triple_symm23 (triple_symm12 fixed2)))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_17)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_15, t3_10_17, t3_11_14⟩)))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_10_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_16) (triple_symm23 t3_6_16))
    · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 (triple_symm12 t3_15_10))) (triple_symm23 (triple_symm12 fixed2)))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 t3_15_11))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_16, t3_2_17, t3_15_11, t3_10_14⟩))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_10_15)) (triple_symm23 (triple_symm12 fixed2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_6_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_2_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) (triple_symm23 t3_6_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_17) (triple_symm23 t3_2_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_18) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_18) (triple_symm23 fixed4))
  · rcases choices3_2 v cols with t3_2_14 | t3_2_15 | t3_2_16 | t3_2_17 | t3_2_18
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
      · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 (triple_symm12 t3_15_10))) (triple_symm23 (triple_symm12 fixed2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_11) (triple_symm23 t3_10_11))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_14, t3_10_11, t3_15_16⟩)))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_14) (triple_symm23 t3_2_14))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_10_15)) (triple_symm23 (triple_symm12 fixed2)))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_16)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_2_14))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_14, t3_10_16, t3_11_15⟩))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
    · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
      · rcases choices3_14 v cols with t3_14_2 | t3_14_10 | t3_14_11 | t3_14_16 | t3_14_17 | t3_14_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_14_2)) (triple_symm12 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_10) t3_10_11)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_11) (triple_symm23 t3_10_11))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_15, t3_10_11, t3_14_16⟩)))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_14_18) (triple_symm23 fixed4))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_14)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_14) (triple_symm23 t3_10_14))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_15, t3_10_14, t3_11_16⟩))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_10_15)) (triple_symm23 (triple_symm12 fixed2)))
      · rcases choices3_11 v cols with t3_11_9 | t3_11_10 | t3_11_14 | t3_11_15 | t3_11_16 | t3_11_17 | t3_11_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_9) fixed4)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_10) t3_10_16)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨t3_6_17, t3_2_15, t3_10_16, t3_11_14⟩)))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_15) (triple_symm23 t3_2_15))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_16) (triple_symm23 t3_10_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_11_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
    · rcases choices3_15 v cols with t3_15_2 | t3_15_10 | t3_15_11 | t3_15_16 | t3_15_17 | t3_15_18
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 t3_15_2)) (triple_symm12 t3_2_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm12 (triple_symm23 (triple_symm12 t3_15_10))) (triple_symm23 (triple_symm12 fixed2)))
      · rcases choices3_10 v cols with t3_10_6 | t3_10_11 | t3_10_14 | t3_10_15 | t3_10_16 | t3_10_17 | t3_10_18
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_6) t3_6_17)
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_11) (triple_symm23 t3_15_11))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t3_6_17, t3_2_16, t3_15_11, t3_10_14⟩)))))))))))))))))))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 (triple_symm12 t3_10_15)) (triple_symm23 (triple_symm12 fixed2)))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_16) (triple_symm23 t3_2_16))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_17) (triple_symm23 t3_6_17))
        · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_10_18) (triple_symm23 fixed4))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_16) (triple_symm23 t3_2_16))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_17) (triple_symm23 t3_6_17))
      · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_15_18) (triple_symm23 fixed4))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_17) (triple_symm23 t3_6_17))
    · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_2_18) (triple_symm23 fixed4))
  · exact False.elim (clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t3_6_18) (triple_symm23 fixed4))

def H1 : Prop :=
  ∀ (M : Model) (s : Fin 3), Valid M → (∀ p, heavyInside M p = D p) →
    Exterior M → Single M → Fixed M s → Ordered M →
    ((s = 0 ∧ Pattern0 M)) → False

def H2 : Prop :=
  ∀ (M : Model) (s : Fin 3), Valid M → (∀ p, heavyInside M p = D p) →
    Exterior M → Single M → Fixed M s → Ordered M →
    ((s = 1 ∧ Pattern1 M)) → False

def H3 : Prop :=
  ∀ (M : Model) (s : Fin 3), Valid M → (∀ p, heavyInside M p = D p) →
    Exterior M → Single M → Fixed M s → Ordered M →
    ((s = 2 ∧ Pattern2 M)) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨M, s, h⟩
  have v : Valid M := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have originalCols : ColumnBits M := h.2.2.2.2.2.2.2.2.2.1
  have originalExt : Exterior M := h.2.2.2.2.2.2.2.2.2.2.1
  have originalSingle : Single M := h.2.2.2.2.2.2.2.2.2.2.2.1
  have originalFixed : Fixed M s := h.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨f, hf, nv, ordered⟩ := orderRows M v
  let N := relabel M 1 f 1 1 1
  have cols : ∀ p, heavyInside N p = D p := columns originalCols
  have ext : Exterior N := originalExt
  have single : Single N := originalSingle
  have fixed : Fixed N s := by
    intro b p
    have eq := originalFixed b p
    change N (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = _
    change M (.inr (.inl (f ⟨b.val, by omega⟩))) (.inl p) = _
    rw [hf b]
    exact eq
  fin_cases s
  · exact h1 _ _ nv cols ext single fixed ordered (⟨rfl, classify0 nv cols fixed⟩)
  · exact h2 _ _ nv cols ext single fixed ordered (⟨rfl, classify1 nv cols fixed⟩)
  · exact h3 _ _ nv cols ext single fixed ordered (⟨rfl, classify2 nv cols fixed⟩)


end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
