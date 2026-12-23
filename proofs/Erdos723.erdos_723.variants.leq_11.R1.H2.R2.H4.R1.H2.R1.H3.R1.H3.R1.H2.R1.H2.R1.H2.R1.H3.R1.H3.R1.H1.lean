import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Agent: OpenResearch | Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263230
-- Uses: @denstu473 for the incidence model and third-point lemma, as credited by the parent.
-- The exact-cover search and its checked pair-branching certificates are new.

/-! A finite obstruction on the nineteen internal points of the incidence model. -/

namespace InteriorCover

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private abbrev T (M : Model) (b : Fin 37) := M (.inr (.inl b))

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private abbrev ext0 (q : Fin 92) : Prop := 36 ≤ q.val ∧ q.val < 44
private abbrev ext1 (q : Fin 92) : Prop := q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)
private abbrev ext2 (q : Fin 92) : Prop := q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)
private abbrev ext3 (q : Fin 92) : Prop := q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)

private def bucket (q : Fin 92) : Nat := if q.val < 36 then q.val / 6 else 6

private def Same (q r : Fin 92) : Prop :=
  bucket q = bucket r ∧ (ext0 q ↔ ext0 r) ∧ (ext1 q ↔ ext1 r) ∧
  (ext2 q ↔ ext2 r) ∧ (ext3 q ↔ ext3 r) ∧
  (q = 0 ↔ r = 0) ∧ (q = 19 ↔ r = 19) ∧ (q = 39 ↔ r = 39)

private def Base (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
  (∀ q, T M 0 (.inr q) = decide (ext0 q)) ∧
  (∀ q, T M 1 (.inr q) = decide (ext1 q)) ∧
  (∀ q, T M 2 (.inr q) = decide (ext2 q)) ∧
  (∀ q, T M 3 (.inr q) = decide (ext3 q))

private def Packed (M : Model) : Prop :=
  ∀ q r : Fin 92, Same q r → q < r → T M 4 (.inr r) = true → T M 4 (.inr q) = true

private def Leaf (M : Model) : Prop :=
  (∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15)) ∧
  T M 4 (.inr 0) = true ∧
  (T M 4 (.inr 36) = true ∨ T M 4 (.inr 38) = true ∨ T M 4 (.inr 39) = true) ∧
  (∀ b p u v, 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
    T M b (.inl p) = true → T M b (.inl u) = true → T M b (.inl v) = false)

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private theorem join_eq {M : Model} (base : Base M) {p q : Points} (ne : p ≠ q)
    {l m : Rows} (lp : M l p = true) (lq : M l q = true) (mp : M m p = true)
    (mq : M m q = true) : l = m := by
  obtain ⟨_, _, only⟩ := base.2.2.2.1 p q ne
  exact (only l ⟨lp, lq⟩).trans (only m ⟨mp, mq⟩).symm

private theorem third_point {M : Model} (base : Base M) {p q : Fin 19}
    (ne : p ≠ q) (disj : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) ∧
      Triple M p q r := by
  obtain ⟨l, ⟨hp, hq⟩, _⟩ := base.2.2.2.1 (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))
  have heavy := base.2.2.2.2.2.2.2.1
  have short := base.2.2.2.2.2.2.2.2.2.1
  rcases l with a | (b | c)
  · rw [heavy, decide_eq_true_eq] at hp hq
    exact (disjoint_left.mp disj hp hq).elim
  · let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
    have size : S.card = 3 := base.2.2.2.2.1 b
    have extra : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! h
      have sub : S ⊆ {p, q} := by
        intro r hr
        by_cases rp : r = p
        · simp [rp]
        · simp [h r hr rp]
      have le := card_le_card sub
      simp [size, ne] at le
    obtain ⟨r, hr, rp, rq⟩ := extra
    have hit := (mem_filter.mp hr).2
    have apart (s : Fin 19) (rs : r ≠ s) (hs : T M b (.inl s) = true) :
        Disjoint (D r) (D s) := by
      apply disjoint_left.mpr
      intro a ar as'
      have eq := join_eq base (fun h => rs (Sum.inl.inj h)) hit hs
        ((heavy a r).trans (decide_eq_true ar)) ((heavy a s).trans (decide_eq_true as'))
      cases eq
    exact ⟨r, rp, rq, apart p rp hp, apart q rq hq, b, hp, hq, hit⟩
  · rw [short, decide_eq_true_eq] at hp hq
    exact (ne (hp.symm.trans hq)).elim


private abbrev Pt := Fin 19
private abbrev Row := Pt × Pt × Pt
private def support (t : Row) : Finset Pt := {t.1, t.2.1, t.2.2}
private def actual (M : Model) (b : Fin 37) : Finset Pt :=
  univ.filter (fun p => T M b (.inl p) = true)
private def Realized (M : Model) (r : Row) : Prop := ∃ b, actual M b = support r
private def compatible (s t : Row) : Bool :=
  decide (support s = support t ∨ (support s ∩ support t).card ≤ 1)

private theorem realized_compatible {M : Model} (base : Base M) {s t : Row}
    (hs : Realized M s) (ht : Realized M t) : compatible s t = true := by
  obtain ⟨b, hb⟩ := hs
  obtain ⟨c, hc⟩ := ht
  apply decide_eq_true
  by_cases eq : b = c
  · subst c
    exact Or.inl (hb.symm.trans hc)
  right
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra ne
  rcases Finset.mem_inter.mp hp with ⟨hpb, hpc⟩
  rcases Finset.mem_inter.mp hq with ⟨hqb, hqc⟩
  rw [← hb] at hpb hqb
  rw [← hc] at hpc hqc
  have he := join_eq base (fun h => ne (Sum.inl.inj h))
    (Finset.mem_filter.mp hpb).2 (Finset.mem_filter.mp hqb).2
    (Finset.mem_filter.mp hpc).2 (Finset.mem_filter.mp hqc).2
  exact eq (Sum.inl.inj (Sum.inr.inj he))

private theorem realized_of_triple {M : Model} (base : Base M) {p q r : Pt} {t : Row}
    (hh : Triple M p q r) (ht : support t = {p,q,r}) (sz : (support t).card = 3) :
    Realized M t := by
  obtain ⟨b, hp, hq, hr⟩ := hh
  refine ⟨b, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · rw [ht]
    have hit (x : Pt) (hx : T M b (.inl x) = true) : x ∈ actual M b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    exact Finset.insert_subset (hit p hp) (Finset.insert_subset (hit q hq)
      (Finset.singleton_subset_iff.mpr (hit r hr)))
  · change (univ.filter (fun x : Pt => T M b (.inl x) = true)).card ≤ _
    rw [base.2.2.2.2.1 b, sz]

private abbrev Edge := Fin 111

-- The two finite tables below list all disjoint heavy-support pairs, and the
-- increasing triples through each pair whose three heavy supports are disjoint.
private def edge (i : Edge) : Pt × Pt :=
  (#[(0,17),(0,18),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(2,5),(2,7),(2,8),(2,9),(2,10),(2,13),(2,14),(2,15),(2,16),(2,18),(3,4),(3,6),(3,8),(3,9),(3,10),(3,13),(3,14),(3,15),(3,16),(3,17),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,15),(4,16),(4,18),(5,6),(5,8),(5,9),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(6,8),(6,9),(6,10),(6,11),(6,12),(6,13),(6,14),(6,18),(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(7,14),(7,17),(8,11),(8,12),(8,13),(8,14),(8,15),(8,16),(8,17),(8,18),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(12,13),(12,14),(12,15),(12,16),(12,17),(12,18),(13,15),(13,16),(13,17),(13,18),(14,15),(14,16),(14,17),(14,18),(15,17),(15,18),(16,17),(16,18),(17,18)] : Array (Pt × Pt))[i.val]?.getD (0,0)

private def candidates (i : Edge) : List Row :=
  (#[[(0,17,18)],[(0,17,18)],[(1,11,13),(1,11,14),(1,11,15),(1,11,16)],[(1,12,13),(1,12,14),(1,12,15),(1,12,16)],[(1,11,13),(1,12,13),(1,13,15),(1,13,16)],[(1,11,14),(1,12,14),(1,14,15),(1,14,16)],[(1,11,15),(1,12,15),(1,13,15),(1,14,15)],[(1,11,16),(1,12,16),(1,13,16),(1,14,16)],[(2,5,8),(2,5,9),(2,5,10),(2,5,15),(2,5,16)],[(2,7,8),(2,7,9),(2,7,10),(2,7,13),(2,7,14)],[(2,5,8),(2,7,8),(2,8,13),(2,8,14),(2,8,15),(2,8,16),(2,8,18)],[(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)],[(2,5,10),(2,7,10),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,18)],[(2,7,13),(2,8,13),(2,9,13),(2,10,13),(2,13,15),(2,13,16),(2,13,18)],[(2,7,14),(2,8,14),(2,9,14),(2,10,14),(2,14,15),(2,14,16),(2,14,18)],[(2,5,15),(2,8,15),(2,9,15),(2,10,15),(2,13,15),(2,14,15),(2,15,18)],[(2,5,16),(2,8,16),(2,9,16),(2,10,16),(2,13,16),(2,14,16),(2,16,18)],[(2,8,18),(2,9,18),(2,10,18),(2,13,18),(2,14,18),(2,15,18),(2,16,18)],[(3,4,8),(3,4,9),(3,4,10),(3,4,15),(3,4,16)],[(3,6,8),(3,6,9),(3,6,10),(3,6,13),(3,6,14)],[(3,4,8),(3,6,8),(3,8,13),(3,8,14),(3,8,15),(3,8,16),(3,8,17)],[(3,4,9),(3,6,9),(3,9,13),(3,9,14),(3,9,15),(3,9,16),(3,9,17)],[(3,4,10),(3,6,10),(3,10,13),(3,10,14),(3,10,15),(3,10,16),(3,10,17)],[(3,6,13),(3,8,13),(3,9,13),(3,10,13),(3,13,15),(3,13,16),(3,13,17)],[(3,6,14),(3,8,14),(3,9,14),(3,10,14),(3,14,15),(3,14,16),(3,14,17)],[(3,4,15),(3,8,15),(3,9,15),(3,10,15),(3,13,15),(3,14,15),(3,15,17)],[(3,4,16),(3,8,16),(3,9,16),(3,10,16),(3,13,16),(3,14,16),(3,16,17)],[(3,8,17),(3,9,17),(3,10,17),(3,13,17),(3,14,17),(3,15,17),(3,16,17)],[(4,7,8),(4,7,9),(4,7,10),(4,7,11),(4,7,12)],[(3,4,8),(4,7,8),(4,8,11),(4,8,12),(4,8,15),(4,8,16),(4,8,18)],[(3,4,9),(4,7,9),(4,9,11),(4,9,12),(4,9,15),(4,9,16),(4,9,18)],[(3,4,10),(4,7,10),(4,10,11),(4,10,12),(4,10,15),(4,10,16),(4,10,18)],[(4,7,11),(4,8,11),(4,9,11),(4,10,11),(4,11,15),(4,11,16),(4,11,18)],[(4,7,12),(4,8,12),(4,9,12),(4,10,12),(4,12,15),(4,12,16),(4,12,18)],[(3,4,15),(4,8,15),(4,9,15),(4,10,15),(4,11,15),(4,12,15),(4,15,18)],[(3,4,16),(4,8,16),(4,9,16),(4,10,16),(4,11,16),(4,12,16),(4,16,18)],[(4,8,18),(4,9,18),(4,10,18),(4,11,18),(4,12,18),(4,15,18),(4,16,18)],[(5,6,8),(5,6,9),(5,6,10),(5,6,11),(5,6,12)],[(2,5,8),(5,6,8),(5,8,11),(5,8,12),(5,8,15),(5,8,16),(5,8,17)],[(2,5,9),(5,6,9),(5,9,11),(5,9,12),(5,9,15),(5,9,16),(5,9,17)],[(2,5,10),(5,6,10),(5,10,11),(5,10,12),(5,10,15),(5,10,16),(5,10,17)],[(5,6,11),(5,8,11),(5,9,11),(5,10,11),(5,11,15),(5,11,16),(5,11,17)],[(5,6,12),(5,8,12),(5,9,12),(5,10,12),(5,12,15),(5,12,16),(5,12,17)],[(2,5,15),(5,8,15),(5,9,15),(5,10,15),(5,11,15),(5,12,15),(5,15,17)],[(2,5,16),(5,8,16),(5,9,16),(5,10,16),(5,11,16),(5,12,16),(5,16,17)],[(5,8,17),(5,9,17),(5,10,17),(5,11,17),(5,12,17),(5,15,17),(5,16,17)],[(3,6,8),(5,6,8),(6,8,11),(6,8,12),(6,8,13),(6,8,14),(6,8,18)],[(3,6,9),(5,6,9),(6,9,11),(6,9,12),(6,9,13),(6,9,14),(6,9,18)],[(3,6,10),(5,6,10),(6,10,11),(6,10,12),(6,10,13),(6,10,14),(6,10,18)],[(5,6,11),(6,8,11),(6,9,11),(6,10,11),(6,11,13),(6,11,14),(6,11,18)],[(5,6,12),(6,8,12),(6,9,12),(6,10,12),(6,12,13),(6,12,14),(6,12,18)],[(3,6,13),(6,8,13),(6,9,13),(6,10,13),(6,11,13),(6,12,13),(6,13,18)],[(3,6,14),(6,8,14),(6,9,14),(6,10,14),(6,11,14),(6,12,14),(6,14,18)],[(6,8,18),(6,9,18),(6,10,18),(6,11,18),(6,12,18),(6,13,18),(6,14,18)],[(2,7,8),(4,7,8),(7,8,11),(7,8,12),(7,8,13),(7,8,14),(7,8,17)],[(2,7,9),(4,7,9),(7,9,11),(7,9,12),(7,9,13),(7,9,14),(7,9,17)],[(2,7,10),(4,7,10),(7,10,11),(7,10,12),(7,10,13),(7,10,14),(7,10,17)],[(4,7,11),(7,8,11),(7,9,11),(7,10,11),(7,11,13),(7,11,14),(7,11,17)],[(4,7,12),(7,8,12),(7,9,12),(7,10,12),(7,12,13),(7,12,14),(7,12,17)],[(2,7,13),(7,8,13),(7,9,13),(7,10,13),(7,11,13),(7,12,13),(7,13,17)],[(2,7,14),(7,8,14),(7,9,14),(7,10,14),(7,11,14),(7,12,14),(7,14,17)],[(7,8,17),(7,9,17),(7,10,17),(7,11,17),(7,12,17),(7,13,17),(7,14,17)],[(4,8,11),(5,8,11),(6,8,11),(7,8,11),(8,11,13),(8,11,14),(8,11,15),(8,11,16),(8,11,17),(8,11,18)],[(4,8,12),(5,8,12),(6,8,12),(7,8,12),(8,12,13),(8,12,14),(8,12,15),(8,12,16),(8,12,17),(8,12,18)],[(2,8,13),(3,8,13),(6,8,13),(7,8,13),(8,11,13),(8,12,13),(8,13,15),(8,13,16),(8,13,17),(8,13,18)],[(2,8,14),(3,8,14),(6,8,14),(7,8,14),(8,11,14),(8,12,14),(8,14,15),(8,14,16),(8,14,17),(8,14,18)],[(2,8,15),(3,8,15),(4,8,15),(5,8,15),(8,11,15),(8,12,15),(8,13,15),(8,14,15),(8,15,17),(8,15,18)],[(2,8,16),(3,8,16),(4,8,16),(5,8,16),(8,11,16),(8,12,16),(8,13,16),(8,14,16),(8,16,17),(8,16,18)],[(3,8,17),(5,8,17),(7,8,17),(8,11,17),(8,12,17),(8,13,17),(8,14,17),(8,15,17),(8,16,17),(8,17,18)],[(2,8,18),(4,8,18),(6,8,18),(8,11,18),(8,12,18),(8,13,18),(8,14,18),(8,15,18),(8,16,18),(8,17,18)],[(4,9,11),(5,9,11),(6,9,11),(7,9,11),(9,11,13),(9,11,14),(9,11,15),(9,11,16),(9,11,17),(9,11,18)],[(4,9,12),(5,9,12),(6,9,12),(7,9,12),(9,12,13),(9,12,14),(9,12,15),(9,12,16),(9,12,17),(9,12,18)],[(2,9,13),(3,9,13),(6,9,13),(7,9,13),(9,11,13),(9,12,13),(9,13,15),(9,13,16),(9,13,17),(9,13,18)],[(2,9,14),(3,9,14),(6,9,14),(7,9,14),(9,11,14),(9,12,14),(9,14,15),(9,14,16),(9,14,17),(9,14,18)],[(2,9,15),(3,9,15),(4,9,15),(5,9,15),(9,11,15),(9,12,15),(9,13,15),(9,14,15),(9,15,17),(9,15,18)],[(2,9,16),(3,9,16),(4,9,16),(5,9,16),(9,11,16),(9,12,16),(9,13,16),(9,14,16),(9,16,17),(9,16,18)],[(3,9,17),(5,9,17),(7,9,17),(9,11,17),(9,12,17),(9,13,17),(9,14,17),(9,15,17),(9,16,17),(9,17,18)],[(2,9,18),(4,9,18),(6,9,18),(9,11,18),(9,12,18),(9,13,18),(9,14,18),(9,15,18),(9,16,18),(9,17,18)],[(4,10,11),(5,10,11),(6,10,11),(7,10,11),(10,11,13),(10,11,14),(10,11,15),(10,11,16),(10,11,17),(10,11,18)],[(4,10,12),(5,10,12),(6,10,12),(7,10,12),(10,12,13),(10,12,14),(10,12,15),(10,12,16),(10,12,17),(10,12,18)],[(2,10,13),(3,10,13),(6,10,13),(7,10,13),(10,11,13),(10,12,13),(10,13,15),(10,13,16),(10,13,17),(10,13,18)],[(2,10,14),(3,10,14),(6,10,14),(7,10,14),(10,11,14),(10,12,14),(10,14,15),(10,14,16),(10,14,17),(10,14,18)],[(2,10,15),(3,10,15),(4,10,15),(5,10,15),(10,11,15),(10,12,15),(10,13,15),(10,14,15),(10,15,17),(10,15,18)],[(2,10,16),(3,10,16),(4,10,16),(5,10,16),(10,11,16),(10,12,16),(10,13,16),(10,14,16),(10,16,17),(10,16,18)],[(3,10,17),(5,10,17),(7,10,17),(10,11,17),(10,12,17),(10,13,17),(10,14,17),(10,15,17),(10,16,17),(10,17,18)],[(2,10,18),(4,10,18),(6,10,18),(10,11,18),(10,12,18),(10,13,18),(10,14,18),(10,15,18),(10,16,18),(10,17,18)],[(1,11,13),(6,11,13),(7,11,13),(8,11,13),(9,11,13),(10,11,13),(11,13,15),(11,13,16),(11,13,17),(11,13,18)],[(1,11,14),(6,11,14),(7,11,14),(8,11,14),(9,11,14),(10,11,14),(11,14,15),(11,14,16),(11,14,17),(11,14,18)],[(1,11,15),(4,11,15),(5,11,15),(8,11,15),(9,11,15),(10,11,15),(11,13,15),(11,14,15),(11,15,17),(11,15,18)],[(1,11,16),(4,11,16),(5,11,16),(8,11,16),(9,11,16),(10,11,16),(11,13,16),(11,14,16),(11,16,17),(11,16,18)],[(5,11,17),(7,11,17),(8,11,17),(9,11,17),(10,11,17),(11,13,17),(11,14,17),(11,15,17),(11,16,17),(11,17,18)],[(4,11,18),(6,11,18),(8,11,18),(9,11,18),(10,11,18),(11,13,18),(11,14,18),(11,15,18),(11,16,18),(11,17,18)],[(1,12,13),(6,12,13),(7,12,13),(8,12,13),(9,12,13),(10,12,13),(12,13,15),(12,13,16),(12,13,17),(12,13,18)],[(1,12,14),(6,12,14),(7,12,14),(8,12,14),(9,12,14),(10,12,14),(12,14,15),(12,14,16),(12,14,17),(12,14,18)],[(1,12,15),(4,12,15),(5,12,15),(8,12,15),(9,12,15),(10,12,15),(12,13,15),(12,14,15),(12,15,17),(12,15,18)],[(1,12,16),(4,12,16),(5,12,16),(8,12,16),(9,12,16),(10,12,16),(12,13,16),(12,14,16),(12,16,17),(12,16,18)],[(5,12,17),(7,12,17),(8,12,17),(9,12,17),(10,12,17),(12,13,17),(12,14,17),(12,15,17),(12,16,17),(12,17,18)],[(4,12,18),(6,12,18),(8,12,18),(9,12,18),(10,12,18),(12,13,18),(12,14,18),(12,15,18),(12,16,18),(12,17,18)],[(1,13,15),(2,13,15),(3,13,15),(8,13,15),(9,13,15),(10,13,15),(11,13,15),(12,13,15),(13,15,17),(13,15,18)],[(1,13,16),(2,13,16),(3,13,16),(8,13,16),(9,13,16),(10,13,16),(11,13,16),(12,13,16),(13,16,17),(13,16,18)],[(3,13,17),(7,13,17),(8,13,17),(9,13,17),(10,13,17),(11,13,17),(12,13,17),(13,15,17),(13,16,17),(13,17,18)],[(2,13,18),(6,13,18),(8,13,18),(9,13,18),(10,13,18),(11,13,18),(12,13,18),(13,15,18),(13,16,18),(13,17,18)],[(1,14,15),(2,14,15),(3,14,15),(8,14,15),(9,14,15),(10,14,15),(11,14,15),(12,14,15),(14,15,17),(14,15,18)],[(1,14,16),(2,14,16),(3,14,16),(8,14,16),(9,14,16),(10,14,16),(11,14,16),(12,14,16),(14,16,17),(14,16,18)],[(3,14,17),(7,14,17),(8,14,17),(9,14,17),(10,14,17),(11,14,17),(12,14,17),(14,15,17),(14,16,17),(14,17,18)],[(2,14,18),(6,14,18),(8,14,18),(9,14,18),(10,14,18),(11,14,18),(12,14,18),(14,15,18),(14,16,18),(14,17,18)],[(3,15,17),(5,15,17),(8,15,17),(9,15,17),(10,15,17),(11,15,17),(12,15,17),(13,15,17),(14,15,17),(15,17,18)],[(2,15,18),(4,15,18),(8,15,18),(9,15,18),(10,15,18),(11,15,18),(12,15,18),(13,15,18),(14,15,18),(15,17,18)],[(3,16,17),(5,16,17),(8,16,17),(9,16,17),(10,16,17),(11,16,17),(12,16,17),(13,16,17),(14,16,17),(16,17,18)],[(2,16,18),(4,16,18),(8,16,18),(9,16,18),(10,16,18),(11,16,18),(12,16,18),(13,16,18),(14,16,18),(16,17,18)],[(0,17,18),(8,17,18),(9,17,18),(10,17,18),(11,17,18),(12,17,18),(13,17,18),(14,17,18),(15,17,18),(16,17,18)]] : Array (List Row))[i.val]?.getD []


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem covers_correct : ∀ i : Edge, let p := (edge i).1; let q := (edge i).2
    p ≠ q ∧ Disjoint (D p) (D q) ∧ ∀ r : Pt, r ≠ p → r ≠ q →
    Disjoint (D r) (D p) → Disjoint (D r) (D q) →
    (candidates i).any (fun t => decide (support t = {p,q,r} ∧ (support t).card = 3)) = true := by
  decide +kernel

private theorem realized_cover {M : Model} (base : Base M) (i : Edge) :
    ∃ t ∈ candidates i, Realized M t := by
  obtain ⟨hpq, hd, rest⟩ := covers_correct i
  obtain ⟨r, hrp, hrq, hrd, hre, tr⟩ := third_point base hpq hd
  obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp (rest r hrp hrq hrd hre)
  obtain ⟨he, sz⟩ := of_decide_eq_true heq
  exact ⟨t, ht, realized_of_triple base tr he sz⟩

private abbrev Node := Edge × Array Nat

-- Zero is an invalid branch. Each positive node selects a mandatory pair.
-- For each third point, a branch either conflicts with a previous row or
-- continues at the corresponding child. Fuel makes termination unconditional.
private def closed (nodes : Array Node) : Nat → Nat → List Row → Bool
  | 0, _, _ => false
  | n+1, k, fixed =>
      if k = 0 then false else
      let nd := nodes[k]?.getD (0, #[])
      (candidates nd.1).zipIdx.all fun (t,j) =>
        !(fixed.all (compatible t)) || closed nodes n (nd.2[j]?.getD 0) (t :: fixed)

private theorem closed_sound {M : Model} (base : Base M) (tab : Array Node)
    (n k : Nat) (fixed : List Row) (hf : ∀ s ∈ fixed, Realized M s)
    (cert : closed tab n k fixed = true) : False := by
  induction n generalizing k fixed with
  | zero => simp [closed] at cert
  | succ n ih =>
    by_cases hz : k = 0
    · simp [closed, hz] at cert
    let nd := tab[k]?.getD (0, #[])
    obtain ⟨t, ht, real⟩ := realized_cover base nd.1
    have hzipped : ∃ j, (t,j) ∈ (candidates nd.1).zipIdx := by
      have hh : t ∈ (candidates nd.1).zipIdx.map Prod.fst := by simpa using ht
      rcases List.mem_map.mp hh with ⟨⟨s,j⟩, hs, rfl⟩
      exact ⟨j, hs⟩
    obtain ⟨j, hj⟩ := hzipped
    have ok : fixed.all (compatible t) = true :=
      List.all_eq_true.mpr (fun s hs => realized_compatible base real (hf s hs))
    rw [closed, if_neg hz] at cert
    have step := List.all_eq_true.mp cert (t,j) hj
    apply ih (nd.2[j]?.getD 0) (t :: fixed)
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | tail
      · exact real
      · exact hf s tail
    · simpa [ok] using step

private theorem splitRows {M : Model} (base : Base M) (i : Edge) (fixed : List Row)
    (hf : ∀ s ∈ fixed, Realized M s)
    (kill : ∀ t ∈ candidates i, fixed.all (compatible t) = true →
      (∀ s ∈ t :: fixed, Realized M s) → False) : False := by
  obtain ⟨t, ht, h⟩ := realized_cover base i
  apply kill t ht (List.all_eq_true.mpr (fun z hz => realized_compatible base h (hf z hz)))
  intro z hz
  rcases List.mem_cons.mp hz with rfl | tail
  · exact h
  · exact hf z tail


private def pins15 : List Row := [(0,17,18),(1,11,13),(1,12,15),(1,14,16),(2,5,15),(2,7,14),(3,4,15),(3,6,13),(4,7,11),(5,6,11)]

private def f15n2 : List Row := (2,8,13) :: pins15

private def f15n3 : List Row := (2,9,16) :: f15n2

private def f15n33 : List Row := (2,9,18) :: f15n2

private def f15n63 : List Row := (2,8,16) :: pins15

private def f15n64 : List Row := (2,9,13) :: f15n63

private def f15n94 : List Row := (2,9,18) :: f15n63

private def f15n126 : List Row := (2,8,18) :: pins15

private def f15n127 : List Row := (2,9,13) :: f15n126

private def f15n154 : List Row := (2,9,16) :: f15n126

private def tab15n3 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,0,0,0,2]),(21,#[0,0,0,3,0,0,21]),(20,#[0,0,0,0,0,4,15]),(22,#[0,0,0,0,0,0,5]),(29,#[0,0,0,6,0,0,10]),(30,#[0,0,0,0,0,0,7]),(31,#[0,0,0,0,0,8]),(38,#[0,0,0,0,0,0,9]),(54,#[]),(30,#[0,0,0,11]),(31,#[0,0,0,0,0,12]),(39,#[0,0,0,0,0,0,13]),(38,#[0,0,0,14]),(40,#[]),(22,#[0,0,0,0,0,16]),(31,#[0,0,0,17]),(30,#[0,0,0,0,0,0,18]),(29,#[0,0,0,0,0,19]),(38,#[0,0,0,20]),(54,#[]),(39,#[0,0,0,22]),(30,#[0,0,0,0,0,0,23]),(47,#[0,0,0,0,0,24]),(48,#[0,0,0,25]),(31,#[0,0,0,0,0,26]),(22,#[0,0,0,27]),(20,#[0,0,0,0,0,28]),(29,#[0,0,0,29]),(38,#[0,0,0,0,0,0,30]),(40,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v15n3 : closed tab15n3 12 1 f15n3 = true := by decide +kernel

private theorem k15n3 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n3, Realized M s) : False := by
  exact closed_sound base tab15n3 12 1 f15n3 hf v15n3

private def tab15n33 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,0,0,2]),(22,#[0,0,0,3,0,0,21]),(20,#[0,0,0,0,0,4,15]),(21,#[0,0,0,0,0,0,5]),(29,#[0,0,0,6,0,0,10]),(30,#[0,0,0,0,0,7]),(31,#[0,0,0,0,0,0,8]),(38,#[0,0,0,0,0,0,9]),(54,#[]),(31,#[0,0,0,11]),(30,#[0,0,0,0,0,12]),(39,#[0,0,0,13]),(38,#[0,0,0,0,0,0,14]),(40,#[]),(21,#[0,0,0,0,0,16]),(30,#[0,0,0,17]),(31,#[0,0,0,0,0,0,18]),(29,#[0,0,0,0,0,19]),(38,#[0,0,0,20]),(54,#[]),(40,#[0,0,0,22]),(31,#[0,0,0,0,0,0,23]),(48,#[0,0,0,0,0,24]),(47,#[0,0,0,25]),(30,#[0,0,0,0,0,26]),(21,#[0,0,0,27]),(20,#[0,0,0,0,0,28]),(29,#[0,0,0,29]),(38,#[0,0,0,0,0,0,30]),(39,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v15n33 : closed tab15n33 12 1 f15n33 = true := by decide +kernel

private theorem k15n33 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n33, Realized M s) : False := by
  exact closed_sound base tab15n33 12 1 f15n33 hf v15n33

private theorem k15n2 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n2, Realized M s) : False := by
  apply splitRows base 11 f15n2 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f15n2.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n2.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n2.all (compatible (2,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n2.all (compatible (2,9,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n2.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k15n3 base hreal
  · exact k15n33 base hreal

private def tab15n64 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,0,0,0,2]),(20,#[0,0,0,3,0,0,21]),(21,#[0,0,0,0,0,4,15]),(22,#[0,0,0,0,0,0,5]),(29,#[0,0,0,6,0,0,11]),(30,#[0,0,0,0,0,0,7]),(31,#[0,0,0,0,0,8]),(38,#[0,0,0,0,0,0,9]),(39,#[0,0,0,10]),(40,#[]),(30,#[0,0,0,12]),(31,#[0,0,0,0,0,13]),(39,#[0,0,0,0,0,0,14]),(55,#[]),(22,#[0,0,0,0,0,16]),(31,#[0,0,0,17]),(29,#[0,0,0,0,0,0,18]),(30,#[0,0,0,0,0,19]),(39,#[0,0,0,20]),(55,#[]),(38,#[0,0,0,22]),(29,#[0,0,0,0,0,0,23]),(46,#[0,0,0,0,0,24]),(48,#[0,0,0,25]),(31,#[0,0,0,0,0,26]),(22,#[0,0,0,27]),(21,#[0,0,0,0,0,28]),(30,#[0,0,0,29]),(39,#[0,0,0,0,0,0,30]),(40,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v15n64 : closed tab15n64 12 1 f15n64 = true := by decide +kernel

private theorem k15n64 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n64, Realized M s) : False := by
  exact closed_sound base tab15n64 12 1 f15n64 hf v15n64

private def tab15n94 : Array Node :=
  #[(0,#[]),(12,#[0,0,2]),(20,#[0,0,0,3,0,0,23]),(21,#[0,0,0,0,0,4,11]),(22,#[0,0,0,0,0,0,5]),(30,#[0,0,0,6]),(29,#[0,0,0,0,0,0,7]),(31,#[0,0,0,0,0,8]),(39,#[0,0,0,0,0,0,9]),(38,#[0,0,0,10]),(40,#[]),(22,#[0,0,0,0,0,12]),(29,#[0,0,0,13,0,0,18]),(30,#[0,0,0,0,0,14]),(31,#[0,0,0,0,0,0,15]),(38,#[0,0,0,0,0,0,16]),(39,#[0,0,0,17]),(40,#[]),(31,#[0,0,0,19]),(30,#[0,0,0,0,0,20]),(39,#[0,0,0,21]),(38,#[0,0,0,0,0,0,22]),(40,#[]),(38,#[0,0,0,24]),(29,#[0,0,0,0,0,0,25]),(46,#[0,0,0,0,0,26]),(47,#[0,0,0,27]),(30,#[0,0,0,0,0,28]),(21,#[0,0,0,29]),(22,#[0,0,0,0,0,30]),(31,#[0,0,0,31]),(39,#[0,0,0,0,0,0,32]),(40,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v15n94 : closed tab15n94 12 1 f15n94 = true := by decide +kernel

private theorem k15n94 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n94, Realized M s) : False := by
  exact closed_sound base tab15n94 12 1 f15n94 hf v15n94

private theorem k15n63 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n63, Realized M s) : False := by
  apply splitRows base 11 f15n63 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f15n63.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n63.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k15n64 base hreal
  · have hbad : f15n63.all (compatible (2,9,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n63.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n63.all (compatible (2,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k15n94 base hreal

private def tab15n127 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,0,0,2]),(22,#[0,0,0,3,0,0,18]),(20,#[0,0,0,0,0,4,11]),(21,#[0,0,0,0,0,0,5]),(29,#[0,0,0,6]),(31,#[0,0,0,0,0,0,7]),(30,#[0,0,0,0,0,8]),(38,#[0,0,0,0,0,0,9]),(39,#[0,0,0,10]),(40,#[]),(21,#[0,0,0,0,0,12]),(29,#[0,0,0,13,0,15]),(30,#[0,0,0,0,0,0,14]),(31,#[]),(38,#[0,0,0,16]),(39,#[0,0,0,0,0,0,17]),(40,#[]),(40,#[0,0,0,19]),(31,#[0,0,0,0,0,0,20]),(48,#[0,0,0,0,0,21]),(46,#[0,0,0,22]),(29,#[0,0,0,0,0,23]),(20,#[0,0,0,24]),(21,#[0,0,0,0,0,25]),(30,#[0,0,0,26]),(38,#[0,0,0,0,0,0,27]),(39,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v15n127 : closed tab15n127 12 1 f15n127 = true := by decide +kernel

private theorem k15n127 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n127, Realized M s) : False := by
  exact closed_sound base tab15n127 12 1 f15n127 hf v15n127

private def tab15n154 : Array Node :=
  #[(0,#[]),(12,#[0,0,2]),(21,#[0,0,0,3,0,0,18]),(20,#[0,0,0,0,0,4,11]),(22,#[0,0,0,0,0,0,5]),(29,#[0,0,0,6]),(30,#[0,0,0,0,0,0,7]),(31,#[0,0,0,0,0,8]),(38,#[0,0,0,0,0,0,9]),(39,#[0,0,0,10]),(40,#[]),(22,#[0,0,0,0,0,12]),(29,#[0,0,0,13,0,15]),(30,#[0,0,0,0,0,0,14]),(31,#[]),(38,#[0,0,0,16]),(39,#[0,0,0,0,0,0,17]),(40,#[]),(39,#[0,0,0,19]),(30,#[0,0,0,0,0,0,20]),(47,#[0,0,0,0,0,21]),(46,#[0,0,0,22]),(29,#[0,0,0,0,0,23]),(20,#[0,0,0,24]),(22,#[0,0,0,0,0,25]),(31,#[0,0,0,26]),(38,#[0,0,0,0,0,0,27]),(40,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v15n154 : closed tab15n154 12 1 f15n154 = true := by decide +kernel

private theorem k15n154 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n154, Realized M s) : False := by
  exact closed_sound base tab15n154 12 1 f15n154 hf v15n154

private theorem k15n126 {M : Model} (base : Base M) (hf : ∀ s ∈ f15n126, Realized M s) : False := by
  apply splitRows base 11 f15n126 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f15n126.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n126.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k15n127 base hreal
  · have hbad : f15n126.all (compatible (2,9,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f15n126.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k15n154 base hreal
  · have hbad : f15n126.all (compatible (2,9,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k15n1 {M : Model} (base : Base M) (hf : ∀ s ∈ pins15, Realized M s) : False := by
  apply splitRows base 10 pins15 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,8),(2,7,8),(2,8,13),(2,8,14),(2,8,15),(2,8,16),(2,8,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : pins15.all (compatible (2,5,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : pins15.all (compatible (2,7,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k15n2 base hreal
  · have hbad : pins15.all (compatible (2,8,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : pins15.all (compatible (2,8,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k15n63 base hreal
  · exact k15n126 base hreal


private def pins16 : List Row := [(0,17,18),(1,11,13),(1,12,15),(1,14,16),(2,5,15),(2,7,14),(3,4,16),(3,6,13),(4,7,11),(5,6,11)]

private def f16n2 : List Row := (2,8,13) :: pins16

private def f16n3 : List Row := (2,9,16) :: f16n2

private def f16n4 : List Row := (2,10,18) :: f16n3

private def f16n5 : List Row := (4,10,12) :: f16n4

private def f16n6 : List Row := (6,10,14) :: f16n5

private def f16n42 : List Row := (4,10,15) :: f16n4

private def f16n43 : List Row := (3,10,14) :: f16n42

private def f16n63 : List Row := (3,10,17) :: f16n42

private def f16n64 : List Row := (3,8,14) :: f16n63

private def f16n86 : List Row := (3,8,15) :: f16n63

private def f16n105 : List Row := (2,9,18) :: f16n2

private def f16n106 : List Row := (2,10,16) :: f16n105

private def f16n107 : List Row := (4,9,12) :: f16n106

private def f16n108 : List Row := (6,9,14) :: f16n107

private def f16n144 : List Row := (4,9,15) :: f16n106

private def f16n145 : List Row := (3,9,14) :: f16n144

private def f16n165 : List Row := (3,9,17) :: f16n144

private def f16n166 : List Row := (3,8,14) :: f16n165

private def f16n188 : List Row := (3,8,15) :: f16n165

private def f16n207 : List Row := (2,8,16) :: pins16

private def f16n208 : List Row := (2,9,13) :: f16n207

private def f16n209 : List Row := (2,10,18) :: f16n208

private def f16n210 : List Row := (4,10,12) :: f16n209

private def f16n245 : List Row := (4,10,15) :: f16n209

private def f16n246 : List Row := (3,10,14) :: f16n245

private def f16n264 : List Row := (3,10,17) :: f16n245

private def f16n265 : List Row := (3,8,14) :: f16n264

private def f16n283 : List Row := (3,8,15) :: f16n264

private def f16n304 : List Row := (2,9,18) :: f16n207

private def f16n305 : List Row := (2,10,13) :: f16n304

private def f16n306 : List Row := (4,9,12) :: f16n305

private def f16n341 : List Row := (4,9,15) :: f16n305

private def f16n342 : List Row := (3,9,14) :: f16n341

private def f16n360 : List Row := (3,9,17) :: f16n341

private def f16n361 : List Row := (3,8,14) :: f16n360

private def f16n379 : List Row := (3,8,15) :: f16n360

private def f16n400 : List Row := (2,8,18) :: pins16

private def f16n401 : List Row := (2,9,13) :: f16n400

private def f16n402 : List Row := (2,10,16) :: f16n401

private def f16n403 : List Row := (4,8,12) :: f16n402

private def f16n404 : List Row := (6,8,14) :: f16n403

private def f16n440 : List Row := (4,8,15) :: f16n402

private def f16n441 : List Row := (3,8,14) :: f16n440

private def f16n461 : List Row := (3,8,17) :: f16n440

private def f16n462 : List Row := (3,9,14) :: f16n461

private def f16n483 : List Row := (3,9,15) :: f16n461

private def f16n501 : List Row := (2,9,16) :: f16n400

private def f16n502 : List Row := (2,10,13) :: f16n501

private def f16n503 : List Row := (4,8,12) :: f16n502

private def f16n538 : List Row := (4,8,15) :: f16n502

private def f16n539 : List Row := (3,8,14) :: f16n538

private def f16n557 : List Row := (3,8,17) :: f16n538

private def f16n558 : List Row := (3,9,14) :: f16n557

private def f16n576 : List Row := (3,9,15) :: f16n557

private def tab16n6 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,0,2,0,21]),(20,#[0,0,0,3,0,0,14]),(21,#[0,0,0,0,0,0,4]),(39,#[0,0,0,5]),(47,#[0,0,0,0,0,0,6]),(30,#[0,0,0,0,7]),(29,#[0,0,0,0,0,0,8]),(46,#[0,0,0,9]),(54,#[0,0,0,0,0,0,10]),(38,#[0,0,0,0,0,11]),(40,#[0,0,0,0,0,0,12]),(55,#[0,0,0,0,13]),(56,#[]),(21,#[0,0,0,15]),(54,#[0,0,0,16]),(38,#[0,0,0,0,0,17]),(40,#[0,0,0,0,0,0,18]),(39,#[0,0,0,19]),(46,#[0,0,0,0,0,0,20]),(47,#[]),(40,#[0,0,0,0,0,22]),(56,#[0,0,0,0,23]),(78,#[0,0,0,0,0,0,24]),(20,#[0,0,0,25,31]),(21,#[0,0,0,0,26]),(30,#[0,0,0,0,0,0,27]),(29,#[0,0,0,0,28]),(47,#[0,0,0,29]),(39,#[0,0,0,0,0,0,30]),(55,#[]),(21,#[0,0,0,32]),(29,#[0,0,0,0,0,0,33]),(30,#[0,0,0,0,34]),(46,#[0,0,0,35]),(38,#[0,0,0,0,0,0,36]),(54,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n6 : closed tab16n6 13 1 f16n6 = true := by decide +kernel

private theorem k16n6 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n6, Realized M s) : False := by
  exact closed_sound base tab16n6 13 1 f16n6 hf v16n6

private theorem k16n5 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n5, Realized M s) : False := by
  apply splitRows base 48 f16n5 hf
  intro t ht hok hreal
  change t ∈ ([(3,6,10),(5,6,10),(6,10,11),(6,10,12),(6,10,13),(6,10,14),(6,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n5.all (compatible (3,6,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n5.all (compatible (5,6,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n5.all (compatible (6,10,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n5.all (compatible (6,10,12)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n5.all (compatible (6,10,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n6 base hreal
  · have hbad : f16n5.all (compatible (6,10,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private def tab16n43 : Array Node :=
  #[(0,#[]),(48,#[0,0,0,2]),(20,#[0,0,0,0,3,0,14]),(21,#[0,0,0,0,0,0,4]),(39,#[0,0,0,5]),(30,#[0,0,0,0,0,0,6]),(29,#[0,0,0,7]),(47,#[0,0,0,0,0,8]),(46,#[0,0,0,0,0,0,9]),(54,#[0,0,0,0,0,0,10]),(38,#[0,0,0,0,0,11]),(40,#[0,0,0,0,0,0,12]),(55,#[0,0,0,0,13]),(56,#[]),(21,#[0,0,0,0,15]),(54,#[0,0,0,16]),(29,#[0,0,0,0,0,0,17]),(30,#[0,0,0,18]),(38,#[0,0,0,0,0,19]),(39,#[0,0,0,0,0,0,20]),(40,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n43 : closed tab16n43 13 1 f16n43 = true := by decide +kernel

private theorem k16n43 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n43, Realized M s) : False := by
  exact closed_sound base tab16n43 13 1 f16n43 hf v16n43

private def tab16n64 : Array Node :=
  #[(0,#[]),(21,#[0,0,0,0,2]),(29,#[0,0,0,3,0,0,13]),(30,#[0,0,0,0,0,0,4]),(46,#[0,0,0,0,0,0,5]),(54,#[0,0,0,0,0,0,6]),(38,#[0,0,0,0,0,7]),(40,#[0,0,0,8]),(39,#[0,0,0,0,0,0,9]),(48,#[0,0,0,0,0,10]),(47,#[0,0,0,11]),(55,#[0,0,0,0,12]),(56,#[]),(30,#[0,0,0,14]),(39,#[0,0,0,0,0,0,15]),(46,#[0,0,0,16]),(38,#[0,0,0,0,0,17]),(40,#[0,0,0,18]),(48,#[0,0,0,0,0,19]),(47,#[0,0,0,0,0,0,20]),(54,#[0,0,0,0,0,0,21]),(55,#[0,0,0,0,22]),(56,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n64 : closed tab16n64 12 1 f16n64 = true := by decide +kernel

private theorem k16n64 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n64, Realized M s) : False := by
  exact closed_sound base tab16n64 12 1 f16n64 hf v16n64

private def tab16n86 : Array Node :=
  #[(0,#[]),(21,#[0,0,0,2]),(29,#[0,0,0,3,0,0,13]),(30,#[0,0,0,0,0,0,4]),(47,#[0,0,0,5]),(39,#[0,0,0,0,0,0,6]),(38,#[0,0,0,0,0,7]),(40,#[0,0,0,8]),(48,#[0,0,0,0,0,9]),(46,#[0,0,0,0,0,0,10]),(54,#[0,0,0,0,0,0,11]),(55,#[0,0,0,0,12]),(56,#[]),(30,#[0,0,0,14]),(39,#[0,0,0,0,0,0,15]),(47,#[0,0,0,0,0,0,16]),(55,#[0,0,0,0,17]),(56,#[0,0,0,18]),(40,#[0,0,0,0,0,19]),(80,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n86 : closed tab16n86 12 1 f16n86 = true := by decide +kernel

private theorem k16n86 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n86, Realized M s) : False := by
  exact closed_sound base tab16n86 12 1 f16n86 hf v16n86

private theorem k16n63 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n63, Realized M s) : False := by
  apply splitRows base 20 f16n63 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,8),(3,6,8),(3,8,13),(3,8,14),(3,8,15),(3,8,16),(3,8,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n63.all (compatible (3,4,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n63.all (compatible (3,6,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n63.all (compatible (3,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n64 base hreal
  · exact k16n86 base hreal
  · have hbad : f16n63.all (compatible (3,8,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n63.all (compatible (3,8,17)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n42 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n42, Realized M s) : False := by
  apply splitRows base 22 f16n42 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,10),(3,6,10),(3,10,13),(3,10,14),(3,10,15),(3,10,16),(3,10,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n42.all (compatible (3,4,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n42.all (compatible (3,6,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n42.all (compatible (3,10,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n43 base hreal
  · have hbad : f16n42.all (compatible (3,10,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n42.all (compatible (3,10,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n63 base hreal

private theorem k16n4 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n4, Realized M s) : False := by
  apply splitRows base 31 f16n4 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,10),(4,7,10),(4,10,11),(4,10,12),(4,10,15),(4,10,16),(4,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n4.all (compatible (3,4,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n4.all (compatible (4,7,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n4.all (compatible (4,10,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n5 base hreal
  · exact k16n42 base hreal
  · have hbad : f16n4.all (compatible (4,10,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n4.all (compatible (4,10,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n3 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n3, Realized M s) : False := by
  apply splitRows base 12 f16n3 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,10),(2,7,10),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n3.all (compatible (2,5,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n3.all (compatible (2,7,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n3.all (compatible (2,10,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n3.all (compatible (2,10,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n3.all (compatible (2,10,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n3.all (compatible (2,10,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n4 base hreal

private def tab16n108 : Array Node :=
  #[(0,#[]),(21,#[0,0,0,0,2,0,21]),(20,#[0,0,0,3,0,0,14]),(22,#[0,0,0,0,0,0,4]),(40,#[0,0,0,5]),(48,#[0,0,0,0,0,0,6]),(31,#[0,0,0,0,7]),(29,#[0,0,0,0,0,0,8]),(46,#[0,0,0,9]),(54,#[0,0,0,0,0,0,10]),(38,#[0,0,0,0,0,11]),(39,#[0,0,0,0,0,0,12]),(55,#[0,0,0,0,13]),(56,#[]),(22,#[0,0,0,15]),(54,#[0,0,0,16]),(38,#[0,0,0,0,0,17]),(39,#[0,0,0,0,0,0,18]),(40,#[0,0,0,19]),(46,#[0,0,0,0,0,0,20]),(48,#[]),(39,#[0,0,0,0,0,22]),(55,#[0,0,0,0,23]),(70,#[0,0,0,0,0,0,24]),(20,#[0,0,0,25,31]),(22,#[0,0,0,0,26]),(31,#[0,0,0,0,0,0,27]),(29,#[0,0,0,0,28]),(48,#[0,0,0,29]),(40,#[0,0,0,0,0,0,30]),(56,#[]),(22,#[0,0,0,32]),(29,#[0,0,0,0,0,0,33]),(31,#[0,0,0,0,34]),(46,#[0,0,0,35]),(38,#[0,0,0,0,0,0,36]),(54,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n108 : closed tab16n108 13 1 f16n108 = true := by decide +kernel

private theorem k16n108 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n108, Realized M s) : False := by
  exact closed_sound base tab16n108 13 1 f16n108 hf v16n108

private theorem k16n107 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n107, Realized M s) : False := by
  apply splitRows base 47 f16n107 hf
  intro t ht hok hreal
  change t ∈ ([(3,6,9),(5,6,9),(6,9,11),(6,9,12),(6,9,13),(6,9,14),(6,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n107.all (compatible (3,6,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n107.all (compatible (5,6,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n107.all (compatible (6,9,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n107.all (compatible (6,9,12)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n107.all (compatible (6,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n108 base hreal
  · have hbad : f16n107.all (compatible (6,9,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private def tab16n145 : Array Node :=
  #[(0,#[]),(47,#[0,0,0,2]),(20,#[0,0,0,0,3,0,14]),(22,#[0,0,0,0,0,0,4]),(40,#[0,0,0,5]),(31,#[0,0,0,0,0,0,6]),(29,#[0,0,0,7]),(48,#[0,0,0,0,0,8]),(46,#[0,0,0,0,0,0,9]),(54,#[0,0,0,0,0,0,10]),(38,#[0,0,0,0,0,11]),(39,#[0,0,0,0,0,0,12]),(55,#[0,0,0,0,13]),(56,#[]),(22,#[0,0,0,0,15]),(54,#[0,0,0,16]),(29,#[0,0,0,0,0,0,17]),(31,#[0,0,0,18]),(38,#[0,0,0,0,0,19]),(39,#[0,0,0,0,0,0,20]),(40,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n145 : closed tab16n145 13 1 f16n145 = true := by decide +kernel

private theorem k16n145 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n145, Realized M s) : False := by
  exact closed_sound base tab16n145 13 1 f16n145 hf v16n145

private def tab16n166 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,0,2]),(29,#[0,0,0,3,0,0,13]),(31,#[0,0,0,0,0,0,4]),(46,#[0,0,0,0,0,0,5]),(54,#[0,0,0,0,0,0,6]),(38,#[0,0,0,0,0,7]),(39,#[0,0,0,8]),(40,#[0,0,0,0,0,0,9]),(47,#[0,0,0,0,0,10]),(48,#[0,0,0,11]),(55,#[0,0,0,0,12]),(56,#[]),(31,#[0,0,0,14]),(40,#[0,0,0,0,0,0,15]),(46,#[0,0,0,16]),(38,#[0,0,0,0,0,17]),(39,#[0,0,0,18]),(47,#[0,0,0,0,0,19]),(48,#[0,0,0,0,0,0,20]),(54,#[0,0,0,0,0,0,21]),(55,#[0,0,0,0,22]),(56,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n166 : closed tab16n166 12 1 f16n166 = true := by decide +kernel

private theorem k16n166 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n166, Realized M s) : False := by
  exact closed_sound base tab16n166 12 1 f16n166 hf v16n166

private def tab16n188 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,2]),(29,#[0,0,0,3,0,0,13]),(31,#[0,0,0,0,0,0,4]),(48,#[0,0,0,5]),(40,#[0,0,0,0,0,0,6]),(38,#[0,0,0,0,0,7]),(39,#[0,0,0,8]),(47,#[0,0,0,0,0,9]),(46,#[0,0,0,0,0,0,10]),(54,#[0,0,0,0,0,0,11]),(55,#[0,0,0,0,12]),(56,#[]),(31,#[0,0,0,14]),(40,#[0,0,0,0,0,0,15]),(48,#[0,0,0,0,0,0,16]),(56,#[0,0,0,0,17]),(55,#[0,0,0,18]),(39,#[0,0,0,0,0,19]),(72,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n188 : closed tab16n188 12 1 f16n188 = true := by decide +kernel

private theorem k16n188 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n188, Realized M s) : False := by
  exact closed_sound base tab16n188 12 1 f16n188 hf v16n188

private theorem k16n165 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n165, Realized M s) : False := by
  apply splitRows base 20 f16n165 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,8),(3,6,8),(3,8,13),(3,8,14),(3,8,15),(3,8,16),(3,8,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n165.all (compatible (3,4,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n165.all (compatible (3,6,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n165.all (compatible (3,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n166 base hreal
  · exact k16n188 base hreal
  · have hbad : f16n165.all (compatible (3,8,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n165.all (compatible (3,8,17)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n144 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n144, Realized M s) : False := by
  apply splitRows base 21 f16n144 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,9),(3,6,9),(3,9,13),(3,9,14),(3,9,15),(3,9,16),(3,9,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n144.all (compatible (3,4,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n144.all (compatible (3,6,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n144.all (compatible (3,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n145 base hreal
  · have hbad : f16n144.all (compatible (3,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n144.all (compatible (3,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n165 base hreal

private theorem k16n106 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n106, Realized M s) : False := by
  apply splitRows base 30 f16n106 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,9),(4,7,9),(4,9,11),(4,9,12),(4,9,15),(4,9,16),(4,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n106.all (compatible (3,4,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n106.all (compatible (4,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n106.all (compatible (4,9,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n107 base hreal
  · exact k16n144 base hreal
  · have hbad : f16n106.all (compatible (4,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n106.all (compatible (4,9,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n105 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n105, Realized M s) : False := by
  apply splitRows base 12 f16n105 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,10),(2,7,10),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n105.all (compatible (2,5,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n105.all (compatible (2,7,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n105.all (compatible (2,10,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n105.all (compatible (2,10,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n105.all (compatible (2,10,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n106 base hreal
  · have hbad : f16n105.all (compatible (2,10,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n2 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n2, Realized M s) : False := by
  apply splitRows base 11 f16n2 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n2.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n2.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n2.all (compatible (2,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n2.all (compatible (2,9,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n2.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n3 base hreal
  · exact k16n105 base hreal

private def tab16n210 : Array Node :=
  #[(0,#[]),(48,#[0,0,0,0,0,2]),(22,#[0,0,0,0,3,0,20]),(20,#[0,0,0,4,0,0,11]),(21,#[0,0,0,0,0,0,5]),(55,#[0,0,0,6]),(39,#[0,0,0,0,0,7]),(40,#[0,0,0,0,0,0,8]),(38,#[0,0,0,9]),(46,#[0,0,0,0,0,0,10]),(47,#[]),(21,#[0,0,0,12]),(38,#[0,0,0,13]),(46,#[0,0,0,0,0,0,14]),(29,#[0,0,0,0,15]),(30,#[0,0,0,0,0,0,16]),(47,#[0,0,0,17]),(54,#[0,0,0,0,18]),(55,#[0,0,0,0,0,0,19]),(56,#[]),(40,#[0,0,0,0,0,21]),(56,#[0,0,0,0,22]),(78,#[0,0,0,0,0,0,23]),(20,#[0,0,0,24,30]),(21,#[0,0,0,0,25]),(30,#[0,0,0,0,0,0,26]),(29,#[0,0,0,0,27]),(47,#[0,0,0,28]),(39,#[0,0,0,0,0,0,29]),(55,#[]),(21,#[0,0,0,31]),(29,#[0,0,0,0,0,0,32]),(30,#[0,0,0,0,33]),(46,#[0,0,0,34]),(38,#[0,0,0,0,0,0,35]),(54,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n210 : closed tab16n210 12 1 f16n210 = true := by decide +kernel

private theorem k16n210 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n210, Realized M s) : False := by
  exact closed_sound base tab16n210 12 1 f16n210 hf v16n210

private def tab16n246 : Array Node :=
  #[(0,#[]),(48,#[0,0,0,2]),(20,#[0,0,0,0,3,0,10]),(21,#[0,0,0,0,0,0,4]),(55,#[0,0,0,5]),(30,#[0,0,0,0,0,0,6]),(29,#[0,0,0,7]),(38,#[0,0,0,0,0,0,8]),(39,#[0,0,0,0,0,9]),(40,#[]),(21,#[0,0,0,0,11]),(38,#[0,0,0,12]),(29,#[0,0,0,0,0,0,13]),(30,#[0,0,0,14]),(46,#[0,0,0,0,0,15]),(47,#[0,0,0,0,0,0,16]),(54,#[0,0,0,0,17]),(55,#[0,0,0,0,0,0,18]),(56,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n246 : closed tab16n246 11 1 f16n246 = true := by decide +kernel

private theorem k16n246 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n246, Realized M s) : False := by
  exact closed_sound base tab16n246 11 1 f16n246 hf v16n246

private def tab16n265 : Array Node :=
  #[(0,#[]),(21,#[0,0,0,0,2]),(29,#[0,0,0,3,0,0,10]),(30,#[0,0,0,0,0,0,4]),(38,#[0,0,0,0,0,0,5]),(46,#[0,0,0,0,0,0,6]),(54,#[0,0,0,0,7]),(56,#[0,0,0,8]),(40,#[0,0,0,0,0,9]),(80,#[]),(30,#[0,0,0,11]),(46,#[0,0,0,12]),(38,#[0,0,0,0,0,0,13]),(39,#[0,0,0,0,0,14]),(40,#[0,0,0,15]),(48,#[0,0,0,0,0,16]),(47,#[0,0,0,0,0,0,17]),(54,#[0,0,0,0,18]),(56,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n265 : closed tab16n265 11 1 f16n265 = true := by decide +kernel

private theorem k16n265 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n265, Realized M s) : False := by
  exact closed_sound base tab16n265 11 1 f16n265 hf v16n265

private def tab16n283 : Array Node :=
  #[(0,#[]),(21,#[0,0,0,2]),(29,#[0,0,0,3,0,0,12]),(30,#[0,0,0,0,0,0,4]),(38,#[0,0,0,0,0,0,5]),(47,#[0,0,0,6]),(39,#[0,0,0,0,0,7]),(40,#[0,0,0,8]),(48,#[0,0,0,0,0,9]),(46,#[0,0,0,0,0,0,10]),(54,#[0,0,0,0,11]),(56,#[]),(30,#[0,0,0,13]),(47,#[0,0,0,0,0,0,14]),(55,#[0,0,0,0,0,0,15]),(39,#[0,0,0,0,0,16]),(40,#[0,0,0,17]),(38,#[0,0,0,0,0,0,18]),(48,#[0,0,0,0,0,19]),(46,#[0,0,0,20]),(54,#[0,0,0,0,21]),(56,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n283 : closed tab16n283 12 1 f16n283 = true := by decide +kernel

private theorem k16n283 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n283, Realized M s) : False := by
  exact closed_sound base tab16n283 12 1 f16n283 hf v16n283

private theorem k16n264 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n264, Realized M s) : False := by
  apply splitRows base 20 f16n264 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,8),(3,6,8),(3,8,13),(3,8,14),(3,8,15),(3,8,16),(3,8,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n264.all (compatible (3,4,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n264.all (compatible (3,6,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n264.all (compatible (3,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n265 base hreal
  · exact k16n283 base hreal
  · have hbad : f16n264.all (compatible (3,8,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n264.all (compatible (3,8,17)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n245 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n245, Realized M s) : False := by
  apply splitRows base 22 f16n245 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,10),(3,6,10),(3,10,13),(3,10,14),(3,10,15),(3,10,16),(3,10,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n245.all (compatible (3,4,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n245.all (compatible (3,6,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n245.all (compatible (3,10,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n246 base hreal
  · have hbad : f16n245.all (compatible (3,10,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n245.all (compatible (3,10,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n264 base hreal

private theorem k16n209 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n209, Realized M s) : False := by
  apply splitRows base 31 f16n209 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,10),(4,7,10),(4,10,11),(4,10,12),(4,10,15),(4,10,16),(4,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n209.all (compatible (3,4,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n209.all (compatible (4,7,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n209.all (compatible (4,10,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n210 base hreal
  · exact k16n245 base hreal
  · have hbad : f16n209.all (compatible (4,10,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n209.all (compatible (4,10,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n208 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n208, Realized M s) : False := by
  apply splitRows base 12 f16n208 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,10),(2,7,10),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n208.all (compatible (2,5,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n208.all (compatible (2,7,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n208.all (compatible (2,10,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n208.all (compatible (2,10,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n208.all (compatible (2,10,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n208.all (compatible (2,10,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n209 base hreal

private def tab16n306 : Array Node :=
  #[(0,#[]),(47,#[0,0,0,0,0,2]),(21,#[0,0,0,0,3,0,20]),(20,#[0,0,0,4,0,0,11]),(22,#[0,0,0,0,0,0,5]),(56,#[0,0,0,6]),(40,#[0,0,0,0,0,7]),(39,#[0,0,0,0,0,0,8]),(38,#[0,0,0,9]),(46,#[0,0,0,0,0,0,10]),(48,#[]),(22,#[0,0,0,12]),(38,#[0,0,0,13]),(46,#[0,0,0,0,0,0,14]),(29,#[0,0,0,0,15]),(31,#[0,0,0,0,0,0,16]),(48,#[0,0,0,17]),(54,#[0,0,0,0,18]),(55,#[0,0,0,0,0,0,19]),(56,#[]),(39,#[0,0,0,0,0,21]),(55,#[0,0,0,0,22]),(70,#[0,0,0,0,0,0,23]),(20,#[0,0,0,24,30]),(22,#[0,0,0,0,25]),(31,#[0,0,0,0,0,0,26]),(29,#[0,0,0,0,27]),(48,#[0,0,0,28]),(40,#[0,0,0,0,0,0,29]),(56,#[]),(22,#[0,0,0,31]),(29,#[0,0,0,0,0,0,32]),(31,#[0,0,0,0,33]),(46,#[0,0,0,34]),(38,#[0,0,0,0,0,0,35]),(54,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n306 : closed tab16n306 12 1 f16n306 = true := by decide +kernel

private theorem k16n306 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n306, Realized M s) : False := by
  exact closed_sound base tab16n306 12 1 f16n306 hf v16n306

private def tab16n342 : Array Node :=
  #[(0,#[]),(47,#[0,0,0,2]),(20,#[0,0,0,0,3,0,10]),(22,#[0,0,0,0,0,0,4]),(56,#[0,0,0,5]),(31,#[0,0,0,0,0,0,6]),(29,#[0,0,0,7]),(38,#[0,0,0,0,0,0,8]),(39,#[0,0,0,0,0,9]),(40,#[]),(22,#[0,0,0,0,11]),(38,#[0,0,0,12]),(29,#[0,0,0,0,0,0,13]),(31,#[0,0,0,14]),(46,#[0,0,0,0,0,15]),(48,#[0,0,0,0,0,0,16]),(54,#[0,0,0,0,17]),(55,#[0,0,0,0,0,0,18]),(56,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n342 : closed tab16n342 11 1 f16n342 = true := by decide +kernel

private theorem k16n342 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n342, Realized M s) : False := by
  exact closed_sound base tab16n342 11 1 f16n342 hf v16n342

private def tab16n361 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,0,2]),(29,#[0,0,0,3,0,0,10]),(31,#[0,0,0,0,0,0,4]),(38,#[0,0,0,0,0,0,5]),(46,#[0,0,0,0,0,0,6]),(54,#[0,0,0,0,7]),(55,#[0,0,0,8]),(39,#[0,0,0,0,0,9]),(72,#[]),(31,#[0,0,0,11]),(46,#[0,0,0,12]),(38,#[0,0,0,0,0,0,13]),(40,#[0,0,0,0,0,14]),(39,#[0,0,0,15]),(47,#[0,0,0,0,0,16]),(48,#[0,0,0,0,0,0,17]),(54,#[0,0,0,0,18]),(55,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n361 : closed tab16n361 11 1 f16n361 = true := by decide +kernel

private theorem k16n361 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n361, Realized M s) : False := by
  exact closed_sound base tab16n361 11 1 f16n361 hf v16n361

private def tab16n379 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,2]),(29,#[0,0,0,3,0,0,12]),(31,#[0,0,0,0,0,0,4]),(38,#[0,0,0,0,0,0,5]),(48,#[0,0,0,6]),(40,#[0,0,0,0,0,7]),(39,#[0,0,0,8]),(47,#[0,0,0,0,0,9]),(46,#[0,0,0,0,0,0,10]),(54,#[0,0,0,0,11]),(55,#[]),(31,#[0,0,0,13]),(48,#[0,0,0,0,0,0,14]),(56,#[0,0,0,0,0,0,15]),(40,#[0,0,0,0,0,16]),(39,#[0,0,0,17]),(38,#[0,0,0,0,0,0,18]),(47,#[0,0,0,0,0,19]),(46,#[0,0,0,20]),(54,#[0,0,0,0,21]),(55,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n379 : closed tab16n379 12 1 f16n379 = true := by decide +kernel

private theorem k16n379 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n379, Realized M s) : False := by
  exact closed_sound base tab16n379 12 1 f16n379 hf v16n379

private theorem k16n360 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n360, Realized M s) : False := by
  apply splitRows base 20 f16n360 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,8),(3,6,8),(3,8,13),(3,8,14),(3,8,15),(3,8,16),(3,8,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n360.all (compatible (3,4,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n360.all (compatible (3,6,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n360.all (compatible (3,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n361 base hreal
  · exact k16n379 base hreal
  · have hbad : f16n360.all (compatible (3,8,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n360.all (compatible (3,8,17)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n341 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n341, Realized M s) : False := by
  apply splitRows base 21 f16n341 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,9),(3,6,9),(3,9,13),(3,9,14),(3,9,15),(3,9,16),(3,9,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n341.all (compatible (3,4,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n341.all (compatible (3,6,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n341.all (compatible (3,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n342 base hreal
  · have hbad : f16n341.all (compatible (3,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n341.all (compatible (3,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n360 base hreal

private theorem k16n305 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n305, Realized M s) : False := by
  apply splitRows base 30 f16n305 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,9),(4,7,9),(4,9,11),(4,9,12),(4,9,15),(4,9,16),(4,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n305.all (compatible (3,4,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n305.all (compatible (4,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n305.all (compatible (4,9,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n306 base hreal
  · exact k16n341 base hreal
  · have hbad : f16n305.all (compatible (4,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n305.all (compatible (4,9,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n304 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n304, Realized M s) : False := by
  apply splitRows base 12 f16n304 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,10),(2,7,10),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n304.all (compatible (2,5,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n304.all (compatible (2,7,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n305 base hreal
  · have hbad : f16n304.all (compatible (2,10,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n304.all (compatible (2,10,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n304.all (compatible (2,10,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n304.all (compatible (2,10,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n207 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n207, Realized M s) : False := by
  apply splitRows base 11 f16n207 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n207.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n207.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n208 base hreal
  · have hbad : f16n207.all (compatible (2,9,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n207.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n207.all (compatible (2,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n304 base hreal

private def tab16n404 : Array Node :=
  #[(0,#[]),(20,#[0,0,0,0,2,0,21]),(21,#[0,0,0,3,0,0,14]),(22,#[0,0,0,0,0,0,4]),(40,#[0,0,0,5]),(48,#[0,0,0,0,0,0,6]),(31,#[0,0,0,0,7]),(30,#[0,0,0,0,0,0,8]),(47,#[0,0,0,9]),(55,#[0,0,0,0,0,0,10]),(39,#[0,0,0,0,0,11]),(38,#[0,0,0,0,0,0,12]),(54,#[0,0,0,0,13]),(56,#[]),(22,#[0,0,0,15]),(55,#[0,0,0,16]),(39,#[0,0,0,0,0,17]),(38,#[0,0,0,0,0,0,18]),(40,#[0,0,0,19]),(47,#[0,0,0,0,0,0,20]),(48,#[]),(38,#[0,0,0,0,0,22]),(54,#[0,0,0,0,23]),(62,#[0,0,0,0,0,0,24]),(21,#[0,0,0,25,31]),(22,#[0,0,0,0,26]),(31,#[0,0,0,0,0,0,27]),(30,#[0,0,0,0,28]),(48,#[0,0,0,29]),(40,#[0,0,0,0,0,0,30]),(56,#[]),(22,#[0,0,0,32]),(30,#[0,0,0,0,0,0,33]),(31,#[0,0,0,0,34]),(47,#[0,0,0,35]),(39,#[0,0,0,0,0,0,36]),(55,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n404 : closed tab16n404 13 1 f16n404 = true := by decide +kernel

private theorem k16n404 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n404, Realized M s) : False := by
  exact closed_sound base tab16n404 13 1 f16n404 hf v16n404

private theorem k16n403 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n403, Realized M s) : False := by
  apply splitRows base 46 f16n403 hf
  intro t ht hok hreal
  change t ∈ ([(3,6,8),(5,6,8),(6,8,11),(6,8,12),(6,8,13),(6,8,14),(6,8,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n403.all (compatible (3,6,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n403.all (compatible (5,6,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n403.all (compatible (6,8,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n403.all (compatible (6,8,12)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n403.all (compatible (6,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n404 base hreal
  · have hbad : f16n403.all (compatible (6,8,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private def tab16n441 : Array Node :=
  #[(0,#[]),(46,#[0,0,0,2]),(21,#[0,0,0,0,3,0,14]),(22,#[0,0,0,0,0,0,4]),(40,#[0,0,0,5]),(31,#[0,0,0,0,0,0,6]),(30,#[0,0,0,7]),(48,#[0,0,0,0,0,8]),(47,#[0,0,0,0,0,0,9]),(55,#[0,0,0,0,0,0,10]),(39,#[0,0,0,0,0,11]),(38,#[0,0,0,0,0,0,12]),(54,#[0,0,0,0,13]),(56,#[]),(22,#[0,0,0,0,15]),(55,#[0,0,0,16]),(30,#[0,0,0,0,0,0,17]),(31,#[0,0,0,18]),(39,#[0,0,0,0,0,19]),(38,#[0,0,0,0,0,0,20]),(40,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n441 : closed tab16n441 13 1 f16n441 = true := by decide +kernel

private theorem k16n441 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n441, Realized M s) : False := by
  exact closed_sound base tab16n441 13 1 f16n441 hf v16n441

private def tab16n462 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,0,2]),(30,#[0,0,0,3,0,0,13]),(31,#[0,0,0,0,0,0,4]),(47,#[0,0,0,0,0,0,5]),(55,#[0,0,0,0,0,0,6]),(39,#[0,0,0,0,0,7]),(38,#[0,0,0,8]),(40,#[0,0,0,0,0,0,9]),(46,#[0,0,0,0,0,10]),(48,#[0,0,0,11]),(54,#[0,0,0,0,12]),(56,#[]),(31,#[0,0,0,14]),(40,#[0,0,0,0,0,0,15]),(47,#[0,0,0,16]),(39,#[0,0,0,0,0,17]),(38,#[0,0,0,18]),(46,#[0,0,0,0,0,19]),(48,#[0,0,0,0,0,0,20]),(54,#[0,0,0,0,21]),(56,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n462 : closed tab16n462 12 1 f16n462 = true := by decide +kernel

private theorem k16n462 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n462, Realized M s) : False := by
  exact closed_sound base tab16n462 12 1 f16n462 hf v16n462

private def tab16n483 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,2]),(30,#[0,0,0,3,0,0,12]),(31,#[0,0,0,0,0,0,4]),(48,#[0,0,0,5]),(40,#[0,0,0,0,0,0,6]),(39,#[0,0,0,0,0,7]),(38,#[0,0,0,8]),(46,#[0,0,0,0,0,9]),(47,#[0,0,0,0,0,0,10]),(54,#[0,0,0,0,11]),(56,#[]),(31,#[0,0,0,13]),(40,#[0,0,0,0,0,0,14]),(48,#[0,0,0,0,0,0,15]),(56,#[0,0,0,0,16]),(54,#[0,0,0,17]),(38,#[0,0,0,0,0,18]),(64,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n483 : closed tab16n483 11 1 f16n483 = true := by decide +kernel

private theorem k16n483 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n483, Realized M s) : False := by
  exact closed_sound base tab16n483 11 1 f16n483 hf v16n483

private theorem k16n461 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n461, Realized M s) : False := by
  apply splitRows base 21 f16n461 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,9),(3,6,9),(3,9,13),(3,9,14),(3,9,15),(3,9,16),(3,9,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n461.all (compatible (3,4,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n461.all (compatible (3,6,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n461.all (compatible (3,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n462 base hreal
  · exact k16n483 base hreal
  · have hbad : f16n461.all (compatible (3,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n461.all (compatible (3,9,17)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n440 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n440, Realized M s) : False := by
  apply splitRows base 20 f16n440 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,8),(3,6,8),(3,8,13),(3,8,14),(3,8,15),(3,8,16),(3,8,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n440.all (compatible (3,4,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n440.all (compatible (3,6,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n440.all (compatible (3,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n441 base hreal
  · have hbad : f16n440.all (compatible (3,8,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n440.all (compatible (3,8,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n461 base hreal

private theorem k16n402 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n402, Realized M s) : False := by
  apply splitRows base 29 f16n402 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,8),(4,7,8),(4,8,11),(4,8,12),(4,8,15),(4,8,16),(4,8,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n402.all (compatible (3,4,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n402.all (compatible (4,7,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n402.all (compatible (4,8,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n403 base hreal
  · exact k16n440 base hreal
  · have hbad : f16n402.all (compatible (4,8,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n402.all (compatible (4,8,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n401 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n401, Realized M s) : False := by
  apply splitRows base 12 f16n401 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,10),(2,7,10),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n401.all (compatible (2,5,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n401.all (compatible (2,7,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n401.all (compatible (2,10,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n401.all (compatible (2,10,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n401.all (compatible (2,10,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n402 base hreal
  · have hbad : f16n401.all (compatible (2,10,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private def tab16n503 : Array Node :=
  #[(0,#[]),(46,#[0,0,0,0,0,2]),(20,#[0,0,0,0,3,0,20]),(21,#[0,0,0,4,0,0,11]),(22,#[0,0,0,0,0,0,5]),(56,#[0,0,0,6]),(40,#[0,0,0,0,0,7]),(38,#[0,0,0,0,0,0,8]),(39,#[0,0,0,9]),(47,#[0,0,0,0,0,0,10]),(48,#[]),(22,#[0,0,0,12]),(39,#[0,0,0,13]),(47,#[0,0,0,0,0,0,14]),(30,#[0,0,0,0,15]),(31,#[0,0,0,0,0,0,16]),(48,#[0,0,0,17]),(55,#[0,0,0,0,18]),(54,#[0,0,0,0,0,0,19]),(56,#[]),(38,#[0,0,0,0,0,21]),(54,#[0,0,0,0,22]),(62,#[0,0,0,0,0,0,23]),(21,#[0,0,0,24,30]),(22,#[0,0,0,0,25]),(31,#[0,0,0,0,0,0,26]),(30,#[0,0,0,0,27]),(48,#[0,0,0,28]),(40,#[0,0,0,0,0,0,29]),(56,#[]),(22,#[0,0,0,31]),(30,#[0,0,0,0,0,0,32]),(31,#[0,0,0,0,33]),(47,#[0,0,0,34]),(39,#[0,0,0,0,0,0,35]),(55,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n503 : closed tab16n503 12 1 f16n503 = true := by decide +kernel

private theorem k16n503 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n503, Realized M s) : False := by
  exact closed_sound base tab16n503 12 1 f16n503 hf v16n503

private def tab16n539 : Array Node :=
  #[(0,#[]),(46,#[0,0,0,2]),(21,#[0,0,0,0,3,0,10]),(22,#[0,0,0,0,0,0,4]),(56,#[0,0,0,5]),(31,#[0,0,0,0,0,0,6]),(30,#[0,0,0,7]),(39,#[0,0,0,0,0,0,8]),(38,#[0,0,0,0,0,9]),(40,#[]),(22,#[0,0,0,0,11]),(39,#[0,0,0,12]),(30,#[0,0,0,0,0,0,13]),(31,#[0,0,0,14]),(47,#[0,0,0,0,0,15]),(48,#[0,0,0,0,0,0,16]),(55,#[0,0,0,0,17]),(54,#[0,0,0,0,0,0,18]),(56,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n539 : closed tab16n539 11 1 f16n539 = true := by decide +kernel

private theorem k16n539 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n539, Realized M s) : False := by
  exact closed_sound base tab16n539 11 1 f16n539 hf v16n539

private def tab16n558 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,0,2]),(30,#[0,0,0,3,0,0,10]),(31,#[0,0,0,0,0,0,4]),(39,#[0,0,0,0,0,0,5]),(47,#[0,0,0,0,0,0,6]),(55,#[0,0,0,0,7]),(54,#[0,0,0,8]),(38,#[0,0,0,0,0,9]),(64,#[]),(31,#[0,0,0,11]),(47,#[0,0,0,12]),(39,#[0,0,0,0,0,0,13]),(40,#[0,0,0,0,0,14]),(38,#[0,0,0,15]),(46,#[0,0,0,0,0,16]),(48,#[0,0,0,0,0,0,17]),(54,#[0,0,0,0,18]),(55,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n558 : closed tab16n558 11 1 f16n558 = true := by decide +kernel

private theorem k16n558 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n558, Realized M s) : False := by
  exact closed_sound base tab16n558 11 1 f16n558 hf v16n558

private def tab16n576 : Array Node :=
  #[(0,#[]),(22,#[0,0,0,2]),(30,#[0,0,0,3,0,0,12]),(31,#[0,0,0,0,0,0,4]),(39,#[0,0,0,0,0,0,5]),(48,#[0,0,0,6]),(40,#[0,0,0,0,0,7]),(38,#[0,0,0,8]),(46,#[0,0,0,0,0,9]),(47,#[0,0,0,0,0,0,10]),(54,#[0,0,0,0,11]),(55,#[]),(31,#[0,0,0,13]),(48,#[0,0,0,0,0,0,14]),(56,#[0,0,0,0,0,0,15]),(40,#[0,0,0,0,0,16]),(38,#[0,0,0,17]),(39,#[0,0,0,0,0,0,18]),(46,#[0,0,0,0,0,19]),(47,#[0,0,0,20]),(54,#[0,0,0,0,21]),(55,#[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem v16n576 : closed tab16n576 12 1 f16n576 = true := by decide +kernel

private theorem k16n576 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n576, Realized M s) : False := by
  exact closed_sound base tab16n576 12 1 f16n576 hf v16n576

private theorem k16n557 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n557, Realized M s) : False := by
  apply splitRows base 21 f16n557 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,9),(3,6,9),(3,9,13),(3,9,14),(3,9,15),(3,9,16),(3,9,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n557.all (compatible (3,4,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n557.all (compatible (3,6,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n557.all (compatible (3,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n558 base hreal
  · exact k16n576 base hreal
  · have hbad : f16n557.all (compatible (3,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n557.all (compatible (3,9,17)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n538 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n538, Realized M s) : False := by
  apply splitRows base 20 f16n538 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,8),(3,6,8),(3,8,13),(3,8,14),(3,8,15),(3,8,16),(3,8,17)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n538.all (compatible (3,4,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n538.all (compatible (3,6,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n538.all (compatible (3,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n539 base hreal
  · have hbad : f16n538.all (compatible (3,8,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n538.all (compatible (3,8,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n557 base hreal

private theorem k16n502 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n502, Realized M s) : False := by
  apply splitRows base 29 f16n502 hf
  intro t ht hok hreal
  change t ∈ ([(3,4,8),(4,7,8),(4,8,11),(4,8,12),(4,8,15),(4,8,16),(4,8,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n502.all (compatible (3,4,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n502.all (compatible (4,7,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n502.all (compatible (4,8,11)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n503 base hreal
  · exact k16n538 base hreal
  · have hbad : f16n502.all (compatible (4,8,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n502.all (compatible (4,8,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n501 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n501, Realized M s) : False := by
  apply splitRows base 12 f16n501 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,10),(2,7,10),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n501.all (compatible (2,5,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n501.all (compatible (2,7,10)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n502 base hreal
  · have hbad : f16n501.all (compatible (2,10,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n501.all (compatible (2,10,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n501.all (compatible (2,10,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n501.all (compatible (2,10,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n400 {M : Model} (base : Base M) (hf : ∀ s ∈ f16n400, Realized M s) : False := by
  apply splitRows base 11 f16n400 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : f16n400.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n400.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n401 base hreal
  · have hbad : f16n400.all (compatible (2,9,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : f16n400.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n501 base hreal
  · have hbad : f16n400.all (compatible (2,9,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem k16n1 {M : Model} (base : Base M) (hf : ∀ s ∈ pins16, Realized M s) : False := by
  apply splitRows base 10 pins16 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,8),(2,7,8),(2,8,13),(2,8,14),(2,8,15),(2,8,16),(2,8,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : pins16.all (compatible (2,5,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : pins16.all (compatible (2,7,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n2 base hreal
  · have hbad : pins16.all (compatible (2,8,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : pins16.all (compatible (2,8,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact k16n207 base hreal
  · exact k16n400 base hreal

end InteriorCover

open InteriorCover in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  change ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 11 ∧ Triple M 4 7 11 ∧ Triple M 3 6 13 ∧ (Triple M 3 4 15 ∨ Triple M 3 4 16)
  rintro ⟨M, base, leaf, _, ha, hb, hc, hd, he⟩
  have fix0 : Triple M 0 17 18 := ⟨0, (base.2.2.2.2.2.2.2.2.2.2.1 0).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.1 17).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.1 18).trans (by decide)⟩
  have fix1 : Triple M 1 11 13 := ⟨1, (base.2.2.2.2.2.2.2.2.2.2.2.1 1).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.1 11).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.1 13).trans (by decide)⟩
  have fix2 : Triple M 1 12 15 := ⟨2, (base.2.2.2.2.2.2.2.2.2.2.2.2.1 1).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.2.1 12).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.2.1 15).trans (by decide)⟩
  have fix3 : Triple M 1 14 16 := ⟨3, (base.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.2.2.1 14).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.2.2.1 16).trans (by decide)⟩
  have fix4 : Triple M 2 5 15 := ⟨4, (leaf.1 2).trans (by decide), (leaf.1 5).trans (by decide), (leaf.1 15).trans (by decide)⟩
  rcases he with he | he
  · apply k15n1 base
    intro s hs
    simp only [pins15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realized_of_triple base fix0 rfl (by decide)
    · exact realized_of_triple base fix1 rfl (by decide)
    · exact realized_of_triple base fix2 rfl (by decide)
    · exact realized_of_triple base fix3 rfl (by decide)
    · exact realized_of_triple base fix4 rfl (by decide)
    · exact realized_of_triple base ha rfl (by decide)
    · exact realized_of_triple base he rfl (by decide)
    · exact realized_of_triple base hd rfl (by decide)
    · exact realized_of_triple base hc rfl (by decide)
    · exact realized_of_triple base hb rfl (by decide)
  · apply k16n1 base
    intro s hs
    simp only [pins16, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realized_of_triple base fix0 rfl (by decide)
    · exact realized_of_triple base fix1 rfl (by decide)
    · exact realized_of_triple base fix2 rfl (by decide)
    · exact realized_of_triple base fix3 rfl (by decide)
    · exact realized_of_triple base fix4 rfl (by decide)
    · exact realized_of_triple base ha rfl (by decide)
    · exact realized_of_triple base he rfl (by decide)
    · exact realized_of_triple base hd rfl (by decide)
    · exact realized_of_triple base hc rfl (by decide)
    · exact realized_of_triple base hb rfl (by decide)
