import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Fin

/-! Normalize (1, 8, 15) and (3, 6, 17) via the {15, 16} and {17, 18} symmetries, then classify (4, 6) and the remaining 3-secants through point 8. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5],
    [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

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

private def Join (M : Model) (x y : Fin 92) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, L M c (.inr x) = true ∧ L M c (.inr y) = true ∧ L M c (.inl p) = true

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private def Base (M : Model) : Prop :=
  Valid M ∧ ∀ p, A M (.inl p) = D p

private def Seed (M : Model) : Prop :=
  Triple M 2 5 8

private def Canonical (M : Model) : Prop :=
  Triple M 9 1 13 ∧ Triple M 9 3 11 ∧ Triple M 9 12 14

private def Exterior (M : Model) (x y : Fin 92) : Prop :=
  A M (.inr x) = {2, 5} ∧ A M (.inr y) = {3, 4}

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triangle (M : Model) (valid : Valid M)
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

private lemma triple_conflict (M : Model) (valid : Valid M) {p q r s : Fin 19}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (h1 : Triple M p q r) (h2 : Triple M p q s) : False := by
  obtain ⟨b1, b1p, b1q, b1r⟩ := h1
  obtain ⟨b2, b2p, b2q, b2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => hpq (Sum.inl.inj eq))
  have same := (only (.inr (.inl b1)) ⟨b1p, b1q⟩).trans (only (.inr (.inl b2)) ⟨b2p, b2q⟩).symm
  have eq : b1 = b2 := Sum.inl.inj (Sum.inr.inj same)
  subst b2
  let S := univ.filter fun t : Fin 19 => T M b1 (.inl t) = true
  have sub : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have h4 : ({p, q, r, s} : Finset (Fin 19)).card = 4 := by
    simp [hpq, hpr, hps, hqr, hqs, hrs]
  have hle := card_le_card sub
  have h3 : S.card = 3 := valid.2.2.2.2.2.1 b1
  omega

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

private def reindex (t : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M l ((Equiv.sumCongr t (Equiv.refl (Fin 92))) p)

private lemma valid_reindex (t : Equiv.Perm (Fin 19)) (M : Model) (v : Valid M) :
    Valid (reindex t M) := by
  rcases v with ⟨rowSizes, colSizes, rowPairs, colPairs, aSizes, bSizes, cSizes, inside, outside⟩
  let c := Equiv.sumCongr t (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M l p = true)).trans (rowSizes l)
  · intro p
    exact colSizes (c p)
  · intro l m ne
    exact unique_relabel c _ (rowPairs l m ne)
  · intro p q ne
    exact colPairs (c p) (c q) (fun eq => ne (c.injective eq))
  · intro a
    exact (card_filter_relabel t (fun p => M (.inl a) (.inl p) = true)).trans (aSizes a)
  · intro b
    exact (card_filter_relabel t (fun p => M (.inr (.inl b)) (.inl p) = true)).trans (bSizes b)
  · intro d
    exact (card_filter_relabel t (fun p => M (.inr (.inr d)) (.inl p) = true)).trans (cSizes d)
  · intro p
    exact inside (t p)
  · intro p
    exact outside p

private lemma fixed_reindex (t : Equiv.Perm (Fin 19)) (M : Model)
    (fixed : ∀ p, A M (.inl p) = D p)
    (automorphism : ∀ p a, a ∈ D p ↔ a ∈ D (t p)) :
    ∀ p, A (reindex t M) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl a) (.inl (t p)) = true ↔ a ∈ D p
  rw [← mem_A, fixed]
  exact (automorphism p a).symm

private lemma normalize (M : Model) (x y : Fin 92) (base : Base M) (seed : Seed M)
    (canon : Canonical M) (outside : Exterior M x y) (join : Join M x y 0)
    (anc : Triple M 6 8 10) :
    ∃ N : Model, Base N ∧ Seed N ∧ Canonical N ∧ Exterior N x y ∧ Join N x y 0 ∧
      Triple N 6 8 10 ∧ Triple N 1 8 15 ∧ Triple N 3 6 17 := by
  obtain ⟨u, un, up, ud, ue, hu⟩ := triangle M base.1 base.2 1 8 (by decide) (by decide)
  obtain ⟨v, vn, vp, vd, ve, hv⟩ := triangle M base.1 base.2 3 6 (by decide) (by decide)
  have us : ∀ u : Fin 19, u ≠ 1 → u ≠ 8 → Disjoint (D u) (D 1) →
      Disjoint (D u) (D 8) → u = 10 ∨ u = 15 ∨ u = 16 := by decide
  have vs : ∀ v : Fin 19, v ≠ 3 → v ≠ 6 → Disjoint (D v) (D 3) →
      Disjoint (D v) (D 6) → v = 10 ∨ v = 17 ∨ v = 18 := by decide
  have hu10 : u ≠ 10 := by
    rintro rfl
    obtain ⟨b1, h6, h8, h10⟩ := anc
    obtain ⟨b2, h1, h8', h10'⟩ := hu
    exact triple_conflict M base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨b1, h8, h10, h6⟩ ⟨b2, h8', h10', h1⟩
  have hv10 : v ≠ 10 := by
    rintro rfl
    obtain ⟨b1, h6, h8, h10⟩ := anc
    obtain ⟨b2, h3, h6', h10'⟩ := hv
    exact triple_conflict M base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨b1, h6, h10, h8⟩ ⟨b2, h6', h10', h3⟩
  have finish (t : Equiv.Perm (Fin 19))
      (aut : ∀ p a, a ∈ D p ↔ a ∈ D (t p))
      (fix15 : ∀ p : Fin 15, t (Fin.castLE (by decide : 15 ≤ 19) p) = Fin.castLE (by decide) p)
      (h15 : t 15 = u) (h17 : t 17 = v) :
      ∃ N : Model, Base N ∧ Seed N ∧ Canonical N ∧ Exterior N x y ∧ Join N x y 0 ∧
        Triple N 6 8 10 ∧ Triple N 1 8 15 ∧ Triple N 3 6 17 := by
    have h0 : t 0 = 0 := fix15 0
    have h1 : t 1 = 1 := fix15 1
    have h2 : t 2 = 2 := fix15 2
    have h3 : t 3 = 3 := fix15 3
    have h5 : t 5 = 5 := fix15 5
    have h6 : t 6 = 6 := fix15 6
    have h8 : t 8 = 8 := fix15 8
    have h9 : t 9 = 9 := fix15 9
    have h10 : t 10 = 10 := fix15 10
    have h11 : t 11 = 11 := fix15 11
    have h12 : t 12 = 12 := fix15 12
    have h13 : t 13 = 13 := fix15 13
    have h14 : t 14 = 14 := fix15 14
    refine ⟨reindex t M, ⟨valid_reindex t M base.1, fixed_reindex t M base.2 aut⟩, ?_, ?_, outside, ?_, ?_, ?_, ?_⟩
    · change Triple M (t 2) (t 5) (t 8)
      simpa only [Seed, h2, h5, h8] using seed
    · refine ⟨?_, ?_, ?_⟩
      · change Triple M (t 9) (t 1) (t 13)
        simpa only [h9, h1, h13] using canon.1
      · change Triple M (t 9) (t 3) (t 11)
        simpa only [h9, h3, h11] using canon.2.1
      · change Triple M (t 9) (t 12) (t 14)
        simpa only [h9, h12, h14] using canon.2.2
    · change Join M x y (t 0)
      simpa only [h0] using join
    · change Triple M (t 6) (t 8) (t 10)
      simpa only [h6, h8, h10] using anc
    · change Triple M (t 1) (t 8) (t 15)
      rwa [h1, h8, h15]
    · change Triple M (t 3) (t 6) (t 17)
      rwa [h3, h6, h17]
  rcases us u un up ud ue with rfl | rfl | rfl
  · exact (hu10 rfl).elim
  · rcases vs v vn vp vd ve with rfl | rfl | rfl
    · exact (hv10 rfl).elim
    · exact finish (.refl _) (by decide) (by decide) rfl rfl
    · exact finish (Equiv.swap 17 18) (by decide) (by decide) (by decide) (by decide)
  · rcases vs v vn vp vd ve with rfl | rfl | rfl
    · exact (hv10 rfl).elim
    · exact finish (Equiv.swap 15 16) (by decide) (by decide) (by decide) (by decide)
    · exact finish (Equiv.swap 15 16 * Equiv.swap 17 18) (by decide) (by decide) (by decide) (by decide)

private lemma split_46 (M : Model) (base : Base M) (t36 : Triple M 3 6 17) :
    Triple M 4 6 7 ∨ Triple M 4 6 18 := by
  obtain ⟨r, hn, hp, ds, dt, hr⟩ := triangle M base.1 base.2 4 6 (by decide) (by decide)
  have opts : ∀ r : Fin 19, r ≠ 4 → r ≠ 6 → Disjoint (D r) (D 4) →
      Disjoint (D r) (D 6) → r = 7 ∨ r = 17 ∨ r = 18 := by decide
  rcases opts r hn hp ds dt with rfl | rfl | rfl
  · exact Or.inl hr
  · obtain ⟨b1, h3, h6, h17⟩ := t36
    obtain ⟨b2, h4, h6', h17'⟩ := hr
    exact (triple_conflict M base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨b1, h6, h17, h3⟩ ⟨b2, h6', h17', h4⟩).elim
  · exact Or.inr hr

private lemma pair_8_11_12 (M : Model) (base : Base M) (seed : Seed M)
    (anc : Triple M 6 8 10) (t18 : Triple M 1 8 15) :
    (Triple M 8 11 0 ∧ Triple M 8 12 16) ∨ (Triple M 8 11 16 ∧ Triple M 8 12 0) := by
  have step (q : Fin 19) (hq : q = 11 ∨ q = 12) : Triple M 8 q 0 ∨ Triple M 8 q 16 := by
    have hneq : (8 : Fin 19) ≠ q := by rcases hq with rfl | rfl <;> decide
    have hdisj : Disjoint (D 8) (D q) := by rcases hq with rfl | rfl <;> decide
    obtain ⟨r, hn, hp, ds, dt, hr⟩ := triangle M base.1 base.2 8 q hneq hdisj
    have opts : ∀ r : Fin 19, r ≠ 8 → r ≠ q → Disjoint (D r) (D 8) →
        Disjoint (D r) (D q) → r = 0 ∨ r = 5 ∨ r = 10 ∨ r = 15 ∨ r = 16 := by
      rcases hq with rfl | rfl <;> decide
    rcases opts r hn hp ds dt with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hr
    · obtain ⟨b1, h2, h5, h8⟩ := seed
      obtain ⟨b2, h8', hq', h5'⟩ := hr
      have h2q : (2 : Fin 19) ≠ q := by rcases hq with rfl | rfl <;> decide
      have h5q : (5 : Fin 19) ≠ q := by rcases hq with rfl | rfl <;> decide
      exact (triple_conflict M base.1 (by decide) (by decide) hneq (by decide) h5q h2q
        ⟨b1, h8, h5, h2⟩ ⟨b2, h8', h5', hq'⟩).elim
    · obtain ⟨b1, h6, h8, h10⟩ := anc
      obtain ⟨b2, h8', hq', h10'⟩ := hr
      have h6q : (6 : Fin 19) ≠ q := by rcases hq with rfl | rfl <;> decide
      have h10q : (10 : Fin 19) ≠ q := by rcases hq with rfl | rfl <;> decide
      exact (triple_conflict M base.1 (by decide) (by decide) hneq (by decide) h10q h6q
        ⟨b1, h8, h10, h6⟩ ⟨b2, h8', h10', hq'⟩).elim
    · obtain ⟨b1, h1, h8, h15⟩ := t18
      obtain ⟨b2, h8', hq', h15'⟩ := hr
      have h1q : (1 : Fin 19) ≠ q := by rcases hq with rfl | rfl <;> decide
      have h15q : (15 : Fin 19) ≠ q := by rcases hq with rfl | rfl <;> decide
      exact (triple_conflict M base.1 (by decide) (by decide) hneq (by decide) h15q h1q
        ⟨b1, h8, h15, h1⟩ ⟨b2, h8', h15', hq'⟩).elim
    · exact Or.inr hr
  rcases step 11 (Or.inl rfl) with h11 | h11 <;> rcases step 12 (Or.inr rfl) with h12 | h12
  · obtain ⟨b1, h8, h11', h0⟩ := h11
    obtain ⟨b2, h8', h12', h0'⟩ := h12
    exact (triple_conflict M base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨b1, h8, h0, h11'⟩ ⟨b2, h8', h0', h12'⟩).elim
  · exact Or.inl ⟨h11, h12⟩
  · exact Or.inr ⟨h11, h12⟩
  · obtain ⟨b1, h8, h11', h16⟩ := h11
    obtain ⟨b2, h8', h12', h16'⟩ := h12
    exact (triple_conflict M base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨b1, h8, h16, h11'⟩ ⟨b2, h8', h16', h12'⟩).elim

def H1 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 0 → Triple M 6 8 10 →
    Triple M 1 8 15 → Triple M 3 6 17 → Triple M 4 6 7 →
    Triple M 8 11 0 → Triple M 8 12 16 → False

def H2 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 0 → Triple M 6 8 10 →
    Triple M 1 8 15 → Triple M 3 6 17 → Triple M 4 6 7 →
    Triple M 8 11 16 → Triple M 8 12 0 → False

def H3 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 0 → Triple M 6 8 10 →
    Triple M 1 8 15 → Triple M 3 6 17 → Triple M 4 6 18 →
    Triple M 8 11 0 → Triple M 8 12 16 → False

def H4 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 0 → Triple M 6 8 10 →
    Triple M 1 8 15 → Triple M 3 6 17 → Triple M 4 6 18 →
    Triple M 8 11 16 → Triple M 8 12 0 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 M x y base seed canon outside join anc
  obtain ⟨N, nb, ns, nc, no, nj, na, t18, t36⟩ :=
    normalize M x y base seed canon outside join anc
  rcases split_46 N nb t36 with t46 | t46 <;>
    rcases pair_8_11_12 N nb ns na t18 with ⟨t8a, t8b⟩ | ⟨t8a, t8b⟩
  · exact h1 N x y nb ns nc no nj na t18 t36 t46 t8a t8b
  · exact h2 N x y nb ns nc no nj na t18 t36 t46 t8a t8b
  · exact h3 N x y nb ns nc no nj na t18 t36 t46 t8a t8b
  · exact h4 N x y nb ns nc no nj na t18 t36 t46 t8a t8b

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
