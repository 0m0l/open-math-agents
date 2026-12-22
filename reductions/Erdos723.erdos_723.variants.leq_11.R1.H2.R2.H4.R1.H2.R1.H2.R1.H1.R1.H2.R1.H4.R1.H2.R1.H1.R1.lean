import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib.Data.Fintype.Fin

/-! Classify selected 3-secants using the heavy-line layout automorphisms. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4], [2, 3, 4], [0, 5], [2, 5],
    [3, 5], [4, 5], [1], [2], [3], [4], [5], [], []] : List (List (Fin 6)))[p.val]!).toFinset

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

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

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

private def reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M ((Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))) l)
    ((Equiv.sumCongr t (Equiv.refl (Fin 92))) p)

private lemma valid_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (v : Valid M) : Valid (reindex e t M) := by
  rcases v with ⟨rowSizes, colSizes, rowPairs, colPairs, aSizes, bSizes, cSizes, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))
  let c := Equiv.sumCongr t (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rowSizes (r l))
  · intro p
    exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (colSizes (c p))
  · intro l m ne
    exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
  · intro p q ne
    exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
  · intro a
    exact (card_filter_relabel t (fun p => M (.inl (e a)) (.inl p) = true)).trans (aSizes (e a))
  · intro b
    exact (card_filter_relabel t (fun p => M (.inr (.inl b)) (.inl p) = true)).trans (bSizes b)
  · intro d
    exact (card_filter_relabel t (fun p => M (.inr (.inr d)) (.inl p) = true)).trans (cSizes d)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inl (t p)) = true).card = 9
    rw [card_filter_relabel e (fun a => M (.inl a) (.inl (t p)) = true)]
    exact inside (t p)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inr p) = true).card = 4
    rw [card_filter_relabel e (fun a => M (.inl a) (.inr p) = true)]
    exact outside p

private lemma fixed_reindex {D : Fin 19 → Finset (Fin 6)}
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (fixed : ∀ p, A M (.inl p) = D p)
    (automorphism : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) :
    ∀ p, A (reindex e t M) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl (e a)) (.inl (t p)) = true ↔ a ∈ D p
  rw [← mem_A, fixed]
  exact (automorphism p a).symm


private def Base (M : Model) : Prop :=
  Valid M ∧ ∀ p, A M (.inl p) = D p

private lemma flip {M : Model} {p q r : Fin 19}
    (h : Triple M p q r) : Triple M p r q := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hp, hr, hq⟩

-- A pair of selected points determines a unique 3-secant and hence a unique third point.
private lemma third_unique {M : Model} (base : Base M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h : Triple M p q r) (k : Triple M p q s) : r = s := by
  obtain ⟨b, bp, bq, br⟩ := h
  obtain ⟨c, cp, cq, cs⟩ := k
  obtain ⟨_, _, only⟩ := base.1.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have eq := (only (.inr (.inl b)) ⟨bp, bq⟩).trans
    (only (.inr (.inl c)) ⟨cp, cq⟩).symm
  have bc : b = c := Sum.inl.inj (Sum.inr.inj eq)
  subst c
  let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
  have size : S.card = 3 := base.1.2.2.2.2.2.1 b
  by_contra rs
  have incl : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have bound := card_le_card incl
  simp [pq, rp.symm, rq.symm, sp.symm, sq.symm, rs, size] at bound

private lemma base_reindex {M : Model} (base : Base M)
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (preserve : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) : Base (reindex e t M) :=
  ⟨valid_reindex e t M base.1, fixed_reindex e t M base.2 preserve⟩

private lemma rotate {M : Model} {p q r : Fin 19}
    (h : Triple M p q r) : Triple M q r p := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hq, hr, hp⟩

private lemma choices_0_7 : ∀ r : Fin 19, r ≠ 0 → r ≠ 7 →
    Disjoint (D r) (D 0) → Disjoint (D r) (D 7) →
    r = 16 ∨ r = 17 ∨ r = 18 := by decide

private lemma choices_7_8 : ∀ r : Fin 19, r ≠ 7 → r ≠ 8 →
    Disjoint (D r) (D 7) → Disjoint (D r) (D 8) →
    r = 12 ∨ r = 17 ∨ r = 18 := by decide

private lemma choices_7_12 : ∀ r : Fin 19, r ≠ 7 → r ≠ 12 →
    Disjoint (D r) (D 7) → Disjoint (D r) (D 12) →
    r = 8 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide

private lemma choices_7_16 : ∀ r : Fin 19, r ≠ 7 → r ≠ 16 →
    Disjoint (D r) (D 7) → Disjoint (D r) (D 16) →
    r = 0 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide

private lemma choices_7_17 : ∀ r : Fin 19, r ≠ 7 → r ≠ 17 →
    Disjoint (D r) (D 7) → Disjoint (D r) (D 17) →
    r = 0 ∨ r = 8 ∨ r = 12 ∨ r = 16 ∨ r = 18 := by decide

private def heavy1 : Equiv.Perm (Fin 6) := Equiv.refl _

private def points1 : Equiv.Perm (Fin 19) := Equiv.refl _

private lemma preserves1 : ∀ p a, a ∈ D p ↔ heavy1 a ∈ D (points1 p) := by
  decide

private def heavy2 : Equiv.Perm (Fin 6) := Equiv.refl _

private def points2 : Equiv.Perm (Fin 19) := Equiv.swap 17 18

private lemma preserves2 : ∀ p a, a ∈ D p ↔ heavy2 a ∈ D (points2 p) := by
  decide

private def heavy3 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 3 4

private def points3 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 2 9 * Equiv.swap 3 5 * Equiv.swap 4 11 * Equiv.swap 6 10 * Equiv.swap 12 16 * Equiv.swap 14 15

private lemma preserves3 : ∀ p a, a ∈ D p ↔ heavy3 a ∈ D (points3 p) := by
  decide

private def heavy4 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 3 4

private def points4 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 2 9 * Equiv.swap 3 5 * Equiv.swap 4 11 * Equiv.swap 6 10 * Equiv.swap 12 16 * Equiv.swap 14 15 * Equiv.swap 17 18

private lemma preserves4 : ∀ p a, a ∈ D p ↔ heavy4 a ∈ D (points4 p) := by
  decide

private def heavy5 : Equiv.Perm (Fin 6) := Equiv.swap 3 4

private def points5 : Equiv.Perm (Fin 19) := Equiv.swap 3 5 * Equiv.swap 4 6 * Equiv.swap 10 11 * Equiv.swap 14 15

private lemma preserves5 : ∀ p a, a ∈ D p ↔ heavy5 a ∈ D (points5 p) := by
  decide

private def heavy6 : Equiv.Perm (Fin 6) := Equiv.swap 3 4

private def points6 : Equiv.Perm (Fin 19) := Equiv.swap 3 5 * Equiv.swap 4 6 * Equiv.swap 10 11 * Equiv.swap 14 15 * Equiv.swap 17 18

private lemma preserves6 : ∀ p a, a ∈ D p ↔ heavy6 a ∈ D (points6 p) := by
  decide

private def heavy7 : Equiv.Perm (Fin 6) := Equiv.swap 1 5

private def points7 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 2 9 * Equiv.swap 4 10 * Equiv.swap 6 11 * Equiv.swap 12 16

private lemma preserves7 : ∀ p a, a ∈ D p ↔ heavy7 a ∈ D (points7 p) := by
  decide

private def heavy8 : Equiv.Perm (Fin 6) := Equiv.swap 1 5

private def points8 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 2 9 * Equiv.swap 4 10 * Equiv.swap 6 11 * Equiv.swap 12 16 * Equiv.swap 17 18

private lemma preserves8 : ∀ p a, a ∈ D p ↔ heavy8 a ∈ D (points8 p) := by
  decide

private def heavy9 : Equiv.Perm (Fin 6) := Equiv.swap 2 3

private def points9 : Equiv.Perm (Fin 19) := Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 9 10 * Equiv.swap 13 14

private lemma preserves9 : ∀ p a, a ∈ D p ↔ heavy9 a ∈ D (points9 p) := by
  decide

private def heavy10 : Equiv.Perm (Fin 6) := Equiv.swap 2 3

private def points10 : Equiv.Perm (Fin 19) := Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 9 10 * Equiv.swap 13 14 * Equiv.swap 17 18

private lemma preserves10 : ∀ p a, a ∈ D p ↔ heavy10 a ∈ D (points10 p) := by
  decide

private def heavy11 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 4 * Equiv.swap 2 3

private def points11 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 1 5 * Equiv.swap 1 3 * Equiv.swap 2 11 * Equiv.swap 2 4 * Equiv.swap 2 9 * Equiv.swap 2 6 * Equiv.swap 2 10 * Equiv.swap 12 16 * Equiv.swap 13 15 * Equiv.swap 13 14

private lemma preserves11 : ∀ p a, a ∈ D p ↔ heavy11 a ∈ D (points11 p) := by
  decide

private def heavy12 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 4 * Equiv.swap 2 3

private def points12 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 1 5 * Equiv.swap 1 3 * Equiv.swap 2 11 * Equiv.swap 2 4 * Equiv.swap 2 9 * Equiv.swap 2 6 * Equiv.swap 2 10 * Equiv.swap 12 16 * Equiv.swap 13 15 * Equiv.swap 13 14 * Equiv.swap 17 18

private lemma preserves12 : ∀ p a, a ∈ D p ↔ heavy12 a ∈ D (points12 p) := by
  decide

private def heavy13 : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 2 4

private def points13 : Equiv.Perm (Fin 19) := Equiv.swap 1 3 * Equiv.swap 1 5 * Equiv.swap 2 4 * Equiv.swap 2 6 * Equiv.swap 9 10 * Equiv.swap 9 11 * Equiv.swap 13 14 * Equiv.swap 13 15

private lemma preserves13 : ∀ p a, a ∈ D p ↔ heavy13 a ∈ D (points13 p) := by
  decide

private def heavy14 : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 2 4

private def points14 : Equiv.Perm (Fin 19) := Equiv.swap 1 3 * Equiv.swap 1 5 * Equiv.swap 2 4 * Equiv.swap 2 6 * Equiv.swap 9 10 * Equiv.swap 9 11 * Equiv.swap 13 14 * Equiv.swap 13 15 * Equiv.swap 17 18

private lemma preserves14 : ∀ p a, a ∈ D p ↔ heavy14 a ∈ D (points14 p) := by
  decide

private def heavy15 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 4

private def points15 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 1 5 * Equiv.swap 2 11 * Equiv.swap 4 10 * Equiv.swap 6 9 * Equiv.swap 12 16 * Equiv.swap 13 15

private lemma preserves15 : ∀ p a, a ∈ D p ↔ heavy15 a ∈ D (points15 p) := by
  decide

private def heavy16 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 4

private def points16 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 1 5 * Equiv.swap 2 11 * Equiv.swap 4 10 * Equiv.swap 6 9 * Equiv.swap 12 16 * Equiv.swap 13 15 * Equiv.swap 17 18

private lemma preserves16 : ∀ p a, a ∈ D p ↔ heavy16 a ∈ D (points16 p) := by
  decide

private def heavy17 : Equiv.Perm (Fin 6) := Equiv.swap 2 4 * Equiv.swap 2 3

private def points17 : Equiv.Perm (Fin 19) := Equiv.swap 1 5 * Equiv.swap 1 3 * Equiv.swap 2 6 * Equiv.swap 2 4 * Equiv.swap 9 11 * Equiv.swap 9 10 * Equiv.swap 13 15 * Equiv.swap 13 14

private lemma preserves17 : ∀ p a, a ∈ D p ↔ heavy17 a ∈ D (points17 p) := by
  decide

private def heavy18 : Equiv.Perm (Fin 6) := Equiv.swap 2 4 * Equiv.swap 2 3

private def points18 : Equiv.Perm (Fin 19) := Equiv.swap 1 5 * Equiv.swap 1 3 * Equiv.swap 2 6 * Equiv.swap 2 4 * Equiv.swap 9 11 * Equiv.swap 9 10 * Equiv.swap 13 15 * Equiv.swap 13 14 * Equiv.swap 17 18

private lemma preserves18 : ∀ p a, a ∈ D p ↔ heavy18 a ∈ D (points18 p) := by
  decide

private def heavy19 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 3

private def points19 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 1 3 * Equiv.swap 2 10 * Equiv.swap 4 9 * Equiv.swap 6 11 * Equiv.swap 12 16 * Equiv.swap 13 14

private lemma preserves19 : ∀ p a, a ∈ D p ↔ heavy19 a ∈ D (points19 p) := by
  decide

private def heavy20 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 3

private def points20 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 1 3 * Equiv.swap 2 10 * Equiv.swap 4 9 * Equiv.swap 6 11 * Equiv.swap 12 16 * Equiv.swap 13 14 * Equiv.swap 17 18

private lemma preserves20 : ∀ p a, a ∈ D p ↔ heavy20 a ∈ D (points20 p) := by
  decide

private def heavy21 : Equiv.Perm (Fin 6) := Equiv.swap 2 4

private def points21 : Equiv.Perm (Fin 19) := Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 9 11 * Equiv.swap 13 15

private lemma preserves21 : ∀ p a, a ∈ D p ↔ heavy21 a ∈ D (points21 p) := by
  decide

private def heavy22 : Equiv.Perm (Fin 6) := Equiv.swap 2 4

private def points22 : Equiv.Perm (Fin 19) := Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 9 11 * Equiv.swap 13 15 * Equiv.swap 17 18

private lemma preserves22 : ∀ p a, a ∈ D p ↔ heavy22 a ∈ D (points22 p) := by
  decide

private def heavy23 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 3 * Equiv.swap 2 4

private def points23 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 1 3 * Equiv.swap 1 5 * Equiv.swap 2 10 * Equiv.swap 2 6 * Equiv.swap 2 9 * Equiv.swap 2 4 * Equiv.swap 2 11 * Equiv.swap 12 16 * Equiv.swap 13 14 * Equiv.swap 13 15

private lemma preserves23 : ∀ p a, a ∈ D p ↔ heavy23 a ∈ D (points23 p) := by
  decide

private def heavy24 : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 3 * Equiv.swap 2 4

private def points24 : Equiv.Perm (Fin 19) := Equiv.swap 0 8 * Equiv.swap 1 3 * Equiv.swap 1 5 * Equiv.swap 2 10 * Equiv.swap 2 6 * Equiv.swap 2 9 * Equiv.swap 2 4 * Equiv.swap 2 11 * Equiv.swap 12 16 * Equiv.swap 13 14 * Equiv.swap 13 15 * Equiv.swap 17 18

private lemma preserves24 : ∀ p a, a ∈ D p ↔ heavy24 a ∈ D (points24 p) := by
  decide

set_option maxHeartbeats 9000000 in
private lemma eliminate
    (h1 : ∀ M : Model, Base M →
    Triple M 0 7 16 →
    Triple M 1 4 11 →
    Triple M 7 8 12 →
    Triple M 7 17 18 → False)
    (h2 : ∀ M : Model, Base M →
    Triple M 0 7 16 →
    Triple M 1 4 11 →
    Triple M 7 8 17 →
    Triple M 7 12 18 → False)
    (h3 : ∀ M : Model, Base M →
    Triple M 0 7 17 →
    Triple M 1 4 11 →
    Triple M 7 8 18 →
    Triple M 7 12 16 → False)
    : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  rintro ⟨M, valid, fixed, b, hit | hit | hit | hit | hit | hit⟩
  all_goals have base : Base M := ⟨valid, fixed⟩
  · have seed : Triple M 1 4 11 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 7 (by decide) (by decide)
    rcases choices_0_7 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
    · have t0_7_16 : Triple M 0 7 16 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 17 (by decide) (by decide)
        rcases choices_7_17 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : (16 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_16 (rotate (rotate hit)))
        · exact (by decide : (12 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_12 (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_17_18 : Triple M 7 17 18 := hit
          refine h1 (reindex heavy1 points1 M)
            (base_reindex base heavy1 points1 preserves1)
            t0_7_16
            seed
            t7_8_12
            t7_17_18
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · have t7_12_18 : Triple M 7 12 18 := hit
          refine h2 (reindex heavy1 points1 M)
            (base_reindex base heavy1 points1 preserves1)
            t0_7_16
            seed
            t7_8_17
            t7_12_18
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_12_17 : Triple M 7 12 17 := hit
          refine h2 (reindex heavy2 points2 M)
            (base_reindex base heavy2 points2 preserves2)
            t0_7_16
            seed
            t7_8_18
            t7_12_17
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_17 : Triple M 0 7 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_17 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · have t7_16_18 : Triple M 7 16 18 := hit
          refine h2 (reindex heavy3 points3 M)
            (base_reindex base heavy3 points3 preserves3)
            (flip (rotate t7_8_12))
            (flip seed)
            (flip (rotate t0_7_17))
            t7_16_18
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_17) (flip hit))
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy1 points1 M)
            (base_reindex base heavy1 points1 preserves1)
            t0_7_17
            seed
            t7_8_18
            t7_12_16
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_18 : Triple M 0 7 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_18 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · have t7_16_17 : Triple M 7 16 17 := hit
          refine h2 (reindex heavy4 points4 M)
            (base_reindex base heavy4 points4 preserves4)
            (flip (rotate t7_8_12))
            (flip seed)
            (flip (rotate t0_7_18))
            t7_16_17
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy2 points2 M)
            (base_reindex base heavy2 points2 preserves2)
            t0_7_18
            seed
            t7_8_17
            t7_12_16
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_18) (flip hit))
  · have seed : Triple M 1 6 10 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 7 (by decide) (by decide)
    rcases choices_0_7 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
    · have t0_7_16 : Triple M 0 7 16 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 17 (by decide) (by decide)
        rcases choices_7_17 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : (16 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_16 (rotate (rotate hit)))
        · exact (by decide : (12 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_12 (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_17_18 : Triple M 7 17 18 := hit
          refine h1 (reindex heavy5 points5 M)
            (base_reindex base heavy5 points5 preserves5)
            t0_7_16
            seed
            t7_8_12
            t7_17_18
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · have t7_12_18 : Triple M 7 12 18 := hit
          refine h2 (reindex heavy5 points5 M)
            (base_reindex base heavy5 points5 preserves5)
            t0_7_16
            seed
            t7_8_17
            t7_12_18
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_12_17 : Triple M 7 12 17 := hit
          refine h2 (reindex heavy6 points6 M)
            (base_reindex base heavy6 points6 preserves6)
            t0_7_16
            seed
            t7_8_18
            t7_12_17
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_17 : Triple M 0 7 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_17 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · have t7_16_18 : Triple M 7 16 18 := hit
          refine h2 (reindex heavy7 points7 M)
            (base_reindex base heavy7 points7 preserves7)
            (flip (rotate t7_8_12))
            (flip seed)
            (flip (rotate t0_7_17))
            t7_16_18
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_17) (flip hit))
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy5 points5 M)
            (base_reindex base heavy5 points5 preserves5)
            t0_7_17
            seed
            t7_8_18
            t7_12_16
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_18 : Triple M 0 7 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_18 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · have t7_16_17 : Triple M 7 16 17 := hit
          refine h2 (reindex heavy8 points8 M)
            (base_reindex base heavy8 points8 preserves8)
            (flip (rotate t7_8_12))
            (flip seed)
            (flip (rotate t0_7_18))
            t7_16_17
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy6 points6 M)
            (base_reindex base heavy6 points6 preserves6)
            t0_7_18
            seed
            t7_8_17
            t7_12_16
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_18) (flip hit))
  · have seed : Triple M 2 3 11 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 7 (by decide) (by decide)
    rcases choices_0_7 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
    · have t0_7_16 : Triple M 0 7 16 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 17 (by decide) (by decide)
        rcases choices_7_17 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : (16 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_16 (rotate (rotate hit)))
        · exact (by decide : (12 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_12 (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_17_18 : Triple M 7 17 18 := hit
          refine h1 (reindex heavy9 points9 M)
            (base_reindex base heavy9 points9 preserves9)
            t0_7_16
            (flip (rotate seed))
            t7_8_12
            t7_17_18
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · have t7_12_18 : Triple M 7 12 18 := hit
          refine h2 (reindex heavy9 points9 M)
            (base_reindex base heavy9 points9 preserves9)
            t0_7_16
            (flip (rotate seed))
            t7_8_17
            t7_12_18
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_12_17 : Triple M 7 12 17 := hit
          refine h2 (reindex heavy10 points10 M)
            (base_reindex base heavy10 points10 preserves10)
            t0_7_16
            (flip (rotate seed))
            t7_8_18
            t7_12_17
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_17 : Triple M 0 7 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_17 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · have t7_16_18 : Triple M 7 16 18 := hit
          refine h2 (reindex heavy11 points11 M)
            (base_reindex base heavy11 points11 preserves11)
            (flip (rotate t7_8_12))
            (rotate seed)
            (flip (rotate t0_7_17))
            t7_16_18
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_17) (flip hit))
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy9 points9 M)
            (base_reindex base heavy9 points9 preserves9)
            t0_7_17
            (flip (rotate seed))
            t7_8_18
            t7_12_16
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_18 : Triple M 0 7 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_18 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · have t7_16_17 : Triple M 7 16 17 := hit
          refine h2 (reindex heavy12 points12 M)
            (base_reindex base heavy12 points12 preserves12)
            (flip (rotate t7_8_12))
            (rotate seed)
            (flip (rotate t0_7_18))
            t7_16_17
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy10 points10 M)
            (base_reindex base heavy10 points10 preserves10)
            t0_7_18
            (flip (rotate seed))
            t7_8_17
            t7_12_16
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_18) (flip hit))
  · have seed : Triple M 2 5 10 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 7 (by decide) (by decide)
    rcases choices_0_7 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
    · have t0_7_16 : Triple M 0 7 16 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 17 (by decide) (by decide)
        rcases choices_7_17 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : (16 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_16 (rotate (rotate hit)))
        · exact (by decide : (12 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_12 (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_17_18 : Triple M 7 17 18 := hit
          refine h1 (reindex heavy13 points13 M)
            (base_reindex base heavy13 points13 preserves13)
            t0_7_16
            (flip (rotate seed))
            t7_8_12
            t7_17_18
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · have t7_12_18 : Triple M 7 12 18 := hit
          refine h2 (reindex heavy13 points13 M)
            (base_reindex base heavy13 points13 preserves13)
            t0_7_16
            (flip (rotate seed))
            t7_8_17
            t7_12_18
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_12_17 : Triple M 7 12 17 := hit
          refine h2 (reindex heavy14 points14 M)
            (base_reindex base heavy14 points14 preserves14)
            t0_7_16
            (flip (rotate seed))
            t7_8_18
            t7_12_17
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_17 : Triple M 0 7 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_17 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · have t7_16_18 : Triple M 7 16 18 := hit
          refine h2 (reindex heavy15 points15 M)
            (base_reindex base heavy15 points15 preserves15)
            (flip (rotate t7_8_12))
            (rotate seed)
            (flip (rotate t0_7_17))
            t7_16_18
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_17) (flip hit))
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy13 points13 M)
            (base_reindex base heavy13 points13 preserves13)
            t0_7_17
            (flip (rotate seed))
            t7_8_18
            t7_12_16
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_18 : Triple M 0 7 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_18 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · have t7_16_17 : Triple M 7 16 17 := hit
          refine h2 (reindex heavy16 points16 M)
            (base_reindex base heavy16 points16 preserves16)
            (flip (rotate t7_8_12))
            (rotate seed)
            (flip (rotate t0_7_18))
            t7_16_17
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy14 points14 M)
            (base_reindex base heavy14 points14 preserves14)
            t0_7_18
            (flip (rotate seed))
            t7_8_17
            t7_12_16
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_18) (flip hit))
  · have seed : Triple M 3 6 9 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 7 (by decide) (by decide)
    rcases choices_0_7 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
    · have t0_7_16 : Triple M 0 7 16 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 17 (by decide) (by decide)
        rcases choices_7_17 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : (16 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_16 (rotate (rotate hit)))
        · exact (by decide : (12 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_12 (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_17_18 : Triple M 7 17 18 := hit
          refine h1 (reindex heavy17 points17 M)
            (base_reindex base heavy17 points17 preserves17)
            t0_7_16
            seed
            t7_8_12
            t7_17_18
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · have t7_12_18 : Triple M 7 12 18 := hit
          refine h2 (reindex heavy17 points17 M)
            (base_reindex base heavy17 points17 preserves17)
            t0_7_16
            seed
            t7_8_17
            t7_12_18
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_12_17 : Triple M 7 12 17 := hit
          refine h2 (reindex heavy18 points18 M)
            (base_reindex base heavy18 points18 preserves18)
            t0_7_16
            seed
            t7_8_18
            t7_12_17
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_17 : Triple M 0 7 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_17 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · have t7_16_18 : Triple M 7 16 18 := hit
          refine h2 (reindex heavy19 points19 M)
            (base_reindex base heavy19 points19 preserves19)
            (flip (rotate t7_8_12))
            (flip seed)
            (flip (rotate t0_7_17))
            t7_16_18
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_17) (flip hit))
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy17 points17 M)
            (base_reindex base heavy17 points17 preserves17)
            t0_7_17
            seed
            t7_8_18
            t7_12_16
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_18 : Triple M 0 7 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_18 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · have t7_16_17 : Triple M 7 16 17 := hit
          refine h2 (reindex heavy20 points20 M)
            (base_reindex base heavy20 points20 preserves20)
            (flip (rotate t7_8_12))
            (flip seed)
            (flip (rotate t0_7_18))
            t7_16_17
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy18 points18 M)
            (base_reindex base heavy18 points18 preserves18)
            t0_7_18
            seed
            t7_8_17
            t7_12_16
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_18) (flip hit))
  · have seed : Triple M 4 5 9 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 7 (by decide) (by decide)
    rcases choices_0_7 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
    · have t0_7_16 : Triple M 0 7 16 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 17 (by decide) (by decide)
        rcases choices_7_17 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : (16 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_16 (rotate (rotate hit)))
        · exact (by decide : (12 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_12 (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_17_18 : Triple M 7 17 18 := hit
          refine h1 (reindex heavy21 points21 M)
            (base_reindex base heavy21 points21 preserves21)
            t0_7_16
            (flip (rotate seed))
            t7_8_12
            t7_17_18
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · have t7_12_18 : Triple M 7 12 18 := hit
          refine h2 (reindex heavy21 points21 M)
            (base_reindex base heavy21 points21 preserves21)
            t0_7_16
            (flip (rotate seed))
            t7_8_17
            t7_12_18
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_16) (flip hit))
        · have t7_12_17 : Triple M 7 12 17 := hit
          refine h2 (reindex heavy22 points22 M)
            (base_reindex base heavy22 points22 preserves22)
            t0_7_16
            (flip (rotate seed))
            t7_8_18
            t7_12_17
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_17 : Triple M 0 7 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_17 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · have t7_16_18 : Triple M 7 16 18 := hit
          refine h2 (reindex heavy23 points23 M)
            (base_reindex base heavy23 points23 preserves23)
            (flip (rotate t7_8_12))
            (rotate seed)
            (flip (rotate t0_7_17))
            t7_16_18
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_17) (flip hit))
      · have t7_8_18 : Triple M 7 8 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_18 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy21 points21 M)
            (base_reindex base heavy21 points21 preserves21)
            t0_7_17
            (flip (rotate seed))
            t7_8_18
            t7_12_16
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_17) (flip hit))
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_18) (flip hit))
    · have t0_7_18 : Triple M 0 7 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 8 (by decide) (by decide)
      rcases choices_7_8 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t7_8_12 : Triple M 7 8 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 16 (by decide) (by decide)
        rcases choices_7_16 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (18 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t0_7_18 (rotate (rotate hit)))
        · exact (by decide : (8 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_12) (flip hit))
        · have t7_16_17 : Triple M 7 16 17 := hit
          refine h2 (reindex heavy24 points24 M)
            (base_reindex base heavy24 points24 preserves24)
            (flip (rotate t7_8_12))
            (rotate seed)
            (flip (rotate t0_7_18))
            t7_16_17
        · exact (by decide : (0 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · have t7_8_17 : Triple M 7 8 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 7 12 (by decide) (by decide)
        rcases choices_7_12 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
        · exact (by decide : (17 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) t7_8_17 (flip hit))
        · have t7_12_16 : Triple M 7 12 16 := hit
          refine h3 (reindex heavy22 points22 M)
            (base_reindex base heavy22 points22 preserves22)
            t0_7_18
            (flip (rotate seed))
            t7_8_17
            t7_12_16
        · exact (by decide : (8 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip t7_8_17) (flip hit))
        · exact (by decide : (0 : Fin 19) ≠ 12)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_7_18) (flip hit))
      · exact (by decide : (0 : Fin 19) ≠ 8)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t0_7_18) (flip hit))

def H1 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 7 16 →
    Triple M 1 4 11 →
    Triple M 7 8 12 →
    Triple M 7 17 18 → False

def H2 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 7 16 →
    Triple M 1 4 11 →
    Triple M 7 8 17 →
    Triple M 7 12 18 → False

def H3 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 7 17 →
    Triple M 1 4 11 →
    Triple M 7 8 18 →
    Triple M 7 12 16 → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  exact eliminate

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
