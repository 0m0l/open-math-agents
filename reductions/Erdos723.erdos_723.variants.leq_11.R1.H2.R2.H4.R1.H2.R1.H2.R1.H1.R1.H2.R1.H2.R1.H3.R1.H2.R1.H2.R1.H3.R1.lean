import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Fin

/-! Normalize the 3-secants on pairs (1, 8) and (3, 6) using the {15, 16} and {17, 18} symmetries. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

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

private lemma preserve_state (t : Equiv.Perm (Fin 19)) (M : Model) (x y : Fin 92)
    (aut : ∀ p a, a ∈ D p ↔ a ∈ D (t p))
    (fix15 : ∀ p : Fin 15, t (Fin.castLE (by decide : 15 ≤ 19) p) = Fin.castLE (by decide) p)
    (base : Base M) (seed : Seed M) (canon : Canonical M)
    (outside : Exterior M x y) (join : Join M x y 10) (anc : Triple M 6 8 0) :
    Base (reindex t M) ∧ Seed (reindex t M) ∧ Canonical (reindex t M) ∧
      Exterior (reindex t M) x y ∧ Join (reindex t M) x y 10 ∧ Triple (reindex t M) 6 8 0 := by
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
  refine ⟨⟨valid_reindex t M base.1, fixed_reindex t M base.2 aut⟩, ?_, ?_, outside, ?_, ?_⟩
  · change Triple M (t 2) (t 5) (t 8)
    simpa only [Seed, h2, h5, h8] using seed
  · refine ⟨?_, ?_, ?_⟩
    · change Triple M (t 9) (t 1) (t 13)
      simpa only [h9, h1, h13] using canon.1
    · change Triple M (t 9) (t 3) (t 11)
      simpa only [h9, h3, h11] using canon.2.1
    · change Triple M (t 9) (t 12) (t 14)
      simpa only [h9, h12, h14] using canon.2.2
  · change Join M x y (t 10)
    simpa only [h10] using join
  · change Triple M (t 6) (t 8) (t 0)
    simpa only [h6, h8, h0] using anc

def H1 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 10 → Triple M 6 8 0 →
    Triple M 1 8 10 → Triple M 3 6 10 → False

def H2 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 10 → Triple M 6 8 0 →
    Triple M 1 8 10 → Triple M 3 6 17 → False

def H3 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 10 → Triple M 6 8 0 →
    Triple M 1 8 15 → Triple M 3 6 10 → False

def H4 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 10 → Triple M 6 8 0 →
    Triple M 1 8 15 → Triple M 3 6 17 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 M x y base seed canon outside join anc
  obtain ⟨u, un, up, ud, ue, hu⟩ := triangle M base.1 base.2 1 8 (by decide) (by decide)
  obtain ⟨v, vn, vp, vd, ve, hv⟩ := triangle M base.1 base.2 3 6 (by decide) (by decide)
  have us : ∀ u : Fin 19, u ≠ 1 → u ≠ 8 → Disjoint (D u) (D 1) →
      Disjoint (D u) (D 8) → u = 10 ∨ u = 15 ∨ u = 16 := by decide
  have vs : ∀ v : Fin 19, v ≠ 3 → v ≠ 6 → Disjoint (D v) (D 3) →
      Disjoint (D v) (D 6) → v = 10 ∨ v = 17 ∨ v = 18 := by decide
  have apply_perm (t : Equiv.Perm (Fin 19))
      (aut : ∀ p a, a ∈ D p ↔ a ∈ D (t p))
      (fix15 : ∀ p : Fin 15, t (Fin.castLE (by decide : 15 ≤ 19) p) = Fin.castLE (by decide) p)
      (u' v' : Fin 19) (hu' : t u' = u) (hv' : t v' = v) :
      Base (reindex t M) ∧ Seed (reindex t M) ∧ Canonical (reindex t M) ∧
        Exterior (reindex t M) x y ∧ Join (reindex t M) x y 10 ∧ Triple (reindex t M) 6 8 0 ∧
        Triple (reindex t M) 1 8 u' ∧ Triple (reindex t M) 3 6 v' := by
    obtain ⟨nb, ns, nc, no, nj, na⟩ := preserve_state t M x y aut fix15 base seed canon outside join anc
    have h1' : t 1 = 1 := fix15 1
    have h8' : t 8 = 8 := fix15 8
    have h3' : t 3 = 3 := fix15 3
    have h6' : t 6 = 6 := fix15 6
    refine ⟨nb, ns, nc, no, nj, na, ?_, ?_⟩
    · change Triple M (t 1) (t 8) (t u')
      rwa [h1', h8', hu']
    · change Triple M (t 3) (t 6) (t v')
      rwa [h3', h6', hv']
  rcases us u un up ud ue with rfl | rfl | rfl <;> rcases vs v vn vp vd ve with rfl | rfl | rfl
  · exact h1 M x y base seed canon outside join anc hu hv
  · exact h2 M x y base seed canon outside join anc hu hv
  · obtain ⟨nb, ns, nc, no, nj, na, t1, t2⟩ :=
      apply_perm (Equiv.swap 17 18) (by decide) (by decide) 10 17 (by decide) (by decide)
    exact h2 _ x y nb ns nc no nj na t1 t2
  · exact h3 M x y base seed canon outside join anc hu hv
  · exact h4 M x y base seed canon outside join anc hu hv
  · obtain ⟨nb, ns, nc, no, nj, na, t1, t2⟩ :=
      apply_perm (Equiv.swap 17 18) (by decide) (by decide) 15 17 (by decide) (by decide)
    exact h4 _ x y nb ns nc no nj na t1 t2
  · obtain ⟨nb, ns, nc, no, nj, na, t1, t2⟩ :=
      apply_perm (Equiv.swap 15 16) (by decide) (by decide) 15 10 (by decide) (by decide)
    exact h3 _ x y nb ns nc no nj na t1 t2
  · obtain ⟨nb, ns, nc, no, nj, na, t1, t2⟩ :=
      apply_perm (Equiv.swap 15 16) (by decide) (by decide) 15 17 (by decide) (by decide)
    exact h4 _ x y nb ns nc no nj na t1 t2
  · obtain ⟨nb, ns, nc, no, nj, na, t1, t2⟩ :=
      apply_perm (Equiv.swap 15 16 * Equiv.swap 17 18) (by decide) (by decide) 15 17 (by decide) (by decide)
    exact h4 _ x y nb ns nc no nj na t1 t2

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
