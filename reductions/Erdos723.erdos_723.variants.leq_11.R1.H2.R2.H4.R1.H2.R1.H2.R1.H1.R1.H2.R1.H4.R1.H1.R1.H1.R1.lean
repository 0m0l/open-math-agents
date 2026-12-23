import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Fintype.Fin

/-! Classify selected 3-secants using the heavy-line layout automorphisms. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5],
    [1, 5], [3, 4, 5], [2], [3], [4], [5], [5], [], []] : List (List (Fin 6)))[p.val]!).toFinset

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

private lemma choices_0_11 : ∀ r : Fin 19, r ≠ 0 → r ≠ 11 →
    Disjoint (D r) (D 0) → Disjoint (D r) (D 11) →
    r = 12 ∨ r = 17 ∨ r = 18 := by decide

private lemma choices_1_11 : ∀ r : Fin 19, r ≠ 1 → r ≠ 11 →
    Disjoint (D r) (D 1) → Disjoint (D r) (D 11) →
    r = 17 ∨ r = 18 := by decide

private lemma choices_2_11 : ∀ r : Fin 19, r ≠ 2 → r ≠ 11 →
    Disjoint (D r) (D 2) → Disjoint (D r) (D 11) →
    r = 17 ∨ r = 18 := by decide

private def heavy1 : Equiv.Perm (Fin 6) := Equiv.refl _

private def points1 : Equiv.Perm (Fin 19) := Equiv.refl _

private lemma preserves1 : ∀ p a, a ∈ D p ↔ heavy1 a ∈ D (points1 p) := by
  decide

private def heavy2 : Equiv.Perm (Fin 6) := Equiv.refl _

private def points2 : Equiv.Perm (Fin 19) := Equiv.swap 17 18

private lemma preserves2 : ∀ p a, a ∈ D p ↔ heavy2 a ∈ D (points2 p) := by
  decide

private def heavy3 : Equiv.Perm (Fin 6) := Equiv.swap 3 4

private def points3 : Equiv.Perm (Fin 19) := Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14

private lemma preserves3 : ∀ p a, a ∈ D p ↔ heavy3 a ∈ D (points3 p) := by
  decide

private def heavy4 : Equiv.Perm (Fin 6) := Equiv.swap 3 4

private def points4 : Equiv.Perm (Fin 19) := Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14 * Equiv.swap 17 18

private lemma preserves4 : ∀ p a, a ∈ D p ↔ heavy4 a ∈ D (points4 p) := by
  decide

set_option maxHeartbeats 9000000 in
private lemma eliminate
    (h1 : ∀ M : Model, Base M →
    Triple M 0 11 12 →
    Triple M 1 11 17 →
    Triple M 3 8 10 → False)
    (h2 : ∀ M : Model, Base M →
    Triple M 0 11 12 →
    Triple M 1 11 17 →
    Triple M 4 8 9 → False)
    : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  rintro ⟨M, valid, fixed, b, hit | hit | hit | hit⟩
  all_goals have base : Base M := ⟨valid, fixed⟩
  · have seed : Triple M 3 8 10 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 1 11 (by decide) (by decide)
    rcases choices_1_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
    · have t1_11_17 : Triple M 1 11 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 11 (by decide) (by decide)
      rcases choices_0_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t0_11_12 : Triple M 0 11 12 := hit
        refine h1 (reindex heavy1 points1 M)
          (base_reindex base heavy1 points1 preserves1)
          t0_11_12
          t1_11_17
          seed
      · exact (by decide : (1 : Fin 19) ≠ 0)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t1_11_17) (rotate hit))
      · have t0_11_18 : Triple M 0 11 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 11 (by decide) (by decide)
        rcases choices_2_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
        · exact (by decide : (1 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t1_11_17) (rotate hit))
        · exact (by decide : (0 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_11_18) (rotate hit))
    · have t1_11_18 : Triple M 1 11 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 11 (by decide) (by decide)
      rcases choices_0_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t0_11_12 : Triple M 0 11 12 := hit
        refine h1 (reindex heavy2 points2 M)
          (base_reindex base heavy2 points2 preserves2)
          t0_11_12
          t1_11_18
          seed
      · have t0_11_17 : Triple M 0 11 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 11 (by decide) (by decide)
        rcases choices_2_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
        · exact (by decide : (0 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_11_17) (rotate hit))
        · exact (by decide : (1 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t1_11_18) (rotate hit))
      · exact (by decide : (1 : Fin 19) ≠ 0)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t1_11_18) (rotate hit))
  · have seed : Triple M 4 8 9 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 1 11 (by decide) (by decide)
    rcases choices_1_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
    · have t1_11_17 : Triple M 1 11 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 11 (by decide) (by decide)
      rcases choices_0_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t0_11_12 : Triple M 0 11 12 := hit
        refine h2 (reindex heavy1 points1 M)
          (base_reindex base heavy1 points1 preserves1)
          t0_11_12
          t1_11_17
          seed
      · exact (by decide : (1 : Fin 19) ≠ 0)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t1_11_17) (rotate hit))
      · have t0_11_18 : Triple M 0 11 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 11 (by decide) (by decide)
        rcases choices_2_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
        · exact (by decide : (1 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t1_11_17) (rotate hit))
        · exact (by decide : (0 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_11_18) (rotate hit))
    · have t1_11_18 : Triple M 1 11 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 11 (by decide) (by decide)
      rcases choices_0_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t0_11_12 : Triple M 0 11 12 := hit
        refine h2 (reindex heavy2 points2 M)
          (base_reindex base heavy2 points2 preserves2)
          t0_11_12
          t1_11_18
          seed
      · have t0_11_17 : Triple M 0 11 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 11 (by decide) (by decide)
        rcases choices_2_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
        · exact (by decide : (0 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_11_17) (rotate hit))
        · exact (by decide : (1 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t1_11_18) (rotate hit))
      · exact (by decide : (1 : Fin 19) ≠ 0)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t1_11_18) (rotate hit))
  · have seed : Triple M 5 6 10 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 1 11 (by decide) (by decide)
    rcases choices_1_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
    · have t1_11_17 : Triple M 1 11 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 11 (by decide) (by decide)
      rcases choices_0_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t0_11_12 : Triple M 0 11 12 := hit
        refine h1 (reindex heavy3 points3 M)
          (base_reindex base heavy3 points3 preserves3)
          t0_11_12
          t1_11_17
          (flip (rotate seed))
      · exact (by decide : (1 : Fin 19) ≠ 0)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t1_11_17) (rotate hit))
      · have t0_11_18 : Triple M 0 11 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 11 (by decide) (by decide)
        rcases choices_2_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
        · exact (by decide : (1 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t1_11_17) (rotate hit))
        · exact (by decide : (0 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_11_18) (rotate hit))
    · have t1_11_18 : Triple M 1 11 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 11 (by decide) (by decide)
      rcases choices_0_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t0_11_12 : Triple M 0 11 12 := hit
        refine h1 (reindex heavy4 points4 M)
          (base_reindex base heavy4 points4 preserves4)
          t0_11_12
          t1_11_18
          (flip (rotate seed))
      · have t0_11_17 : Triple M 0 11 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 11 (by decide) (by decide)
        rcases choices_2_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
        · exact (by decide : (0 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_11_17) (rotate hit))
        · exact (by decide : (1 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t1_11_18) (rotate hit))
      · exact (by decide : (1 : Fin 19) ≠ 0)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t1_11_18) (rotate hit))
  · have seed : Triple M 5 7 9 := ⟨b, hit⟩
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 1 11 (by decide) (by decide)
    rcases choices_1_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
    · have t1_11_17 : Triple M 1 11 17 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 11 (by decide) (by decide)
      rcases choices_0_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t0_11_12 : Triple M 0 11 12 := hit
        refine h2 (reindex heavy3 points3 M)
          (base_reindex base heavy3 points3 preserves3)
          t0_11_12
          t1_11_17
          (flip (rotate seed))
      · exact (by decide : (1 : Fin 19) ≠ 0)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t1_11_17) (rotate hit))
      · have t0_11_18 : Triple M 0 11 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 11 (by decide) (by decide)
        rcases choices_2_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
        · exact (by decide : (1 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t1_11_17) (rotate hit))
        · exact (by decide : (0 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_11_18) (rotate hit))
    · have t1_11_18 : Triple M 1 11 18 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 11 (by decide) (by decide)
      rcases choices_0_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      · have t0_11_12 : Triple M 0 11 12 := hit
        refine h2 (reindex heavy4 points4 M)
          (base_reindex base heavy4 points4 preserves4)
          t0_11_12
          t1_11_18
          (flip (rotate seed))
      · have t0_11_17 : Triple M 0 11 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 11 (by decide) (by decide)
        rcases choices_2_11 r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
        · exact (by decide : (0 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t0_11_17) (rotate hit))
        · exact (by decide : (1 : Fin 19) ≠ 2)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t1_11_18) (rotate hit))
      · exact (by decide : (1 : Fin 19) ≠ 0)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (rotate t1_11_18) (rotate hit))

def H1 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 11 12 →
    Triple M 1 11 17 →
    Triple M 3 8 10 → False

def H2 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 11 12 →
    Triple M 1 11 17 →
    Triple M 4 8 9 → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  exact eliminate

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
