import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Fin

/-! Classify the 3-secant through (4, 6), quotienting the singleton pair (17 18) on 5-secant 5
by the gauge involution swap 17 18 into 2 canonical orbits. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5],
    [3, 4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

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

private def Canonical (M : Model) : Prop :=
  Triple M 0 9 12 ∧ Triple M 1 9 11 ∧ Triple M 2 9 10

private def Exterior (M : Model) (x y z : Fin 92) : Prop :=
  A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 4} ∧ A M (.inr z) = {2, 3}

private def Anchored (M : Model) (x y z : Fin 92) : Prop :=
  Join M x y 13 ∧ Join M y z 10 ∧ Join M z x 15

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

private lemma classify46 (M : Model) (base : Base M) :
    Triple M 4 6 10 ∨ Triple M 4 6 17 ∨ Triple M 4 6 18 := by
  obtain ⟨r, hn, hp, disjP, disjQ, triple⟩ :=
    triangle M base.1 base.2 4 6 (by decide) (by decide)
  have candidates : ∀ r : Fin 19, r ≠ 4 → r ≠ 6 →
      Disjoint (D r) (D 4) → Disjoint (D r) (D 6) →
      r = 10 ∨ r = 17 ∨ r = 18 := by decide
  rcases candidates r hn hp disjP disjQ with rfl | rfl | rfl
  · exact Or.inl triple
  · exact Or.inr (Or.inl triple)
  · exact Or.inr (Or.inr triple)

private lemma count_equiv {α : Type} [Fintype α] (e : α ≃ α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun a => P (e a)).card = (univ.filter P).card := by
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (e.subtypeEquivOfSubtype (p := P))

private def reindex (c : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M l ((Equiv.sumCongr c (Equiv.refl _)) p)

private lemma valid_reindex (c : Equiv.Perm (Fin 19))
    (M : Model) (hv : Valid M) : Valid (reindex c M) := by
  let ec : Points ≃ Points := Equiv.sumCongr c (Equiv.refl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    change (univ.filter fun p => M l (ec p) = true).card = 11
    rw [count_equiv ec (fun p => M l p = true)]
    exact hv.1 l
  · intro p
    exact hv.2.1 (ec p)
  · intro l m hlm
    obtain ⟨p, hp, hu⟩ := hv.2.2.1 l m hlm
    refine ⟨ec.symm p, ?_, ?_⟩
    · change M l (ec (ec.symm p)) = true ∧ M m (ec (ec.symm p)) = true
      simpa only [Equiv.apply_symm_apply] using hp
    · intro q hq
      apply ec.injective
      rw [Equiv.apply_symm_apply]
      exact hu (ec q) hq
  · intro p q hpq
    exact hv.2.2.2.1 (ec p) (ec q) (fun h => hpq (ec.injective h))
  · intro a
    change (univ.filter fun p : Fin 19 => M (.inl a) (.inl (c p)) = true).card = 5
    rw [count_equiv c (fun p => M (.inl a) (.inl p) = true)]
    exact hv.2.2.2.2.1 a
  · intro b
    change (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl (c p)) = true).card = 3
    rw [count_equiv c (fun p => M (.inr (.inl b)) (.inl p) = true)]
    exact hv.2.2.2.2.2.1 b
  · intro k
    change (univ.filter fun p : Fin 19 => M (.inr (.inr k)) (.inl (c p)) = true).card = 1
    rw [count_equiv c (fun p => M (.inr (.inr k)) (.inl p) = true)]
    exact hv.2.2.2.2.2.2.1 k
  · intro p
    exact hv.2.2.2.2.2.2.2.1 (c p)
  · intro p
    exact hv.2.2.2.2.2.2.2.2 p

private lemma swap1718_preserves {M : Model} {x y z : Fin 92}
    (base : Base M) (canon : Canonical M) (ext : Exterior M x y z)
    (anc : Anchored M x y z) (t38 : Triple M 3 8 11) :
    let N := reindex (Equiv.swap (17 : Fin 19) 18) M
    Base N ∧ Canonical N ∧ Exterior N x y z ∧ Anchored N x y z ∧ Triple N 3 8 11 := by
  have hcD : ∀ p : Fin 19, D (Equiv.swap (17 : Fin 19) 18 p) = D p := by decide
  refine ⟨⟨valid_reindex _ M base.1, fun p => (base.2 _).trans (hcD p)⟩, ?_, ext, ?_, ?_⟩
  · rcases canon with ⟨⟨b0, h0⟩, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
    exact ⟨⟨b0, h0⟩, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
  · rcases anc with ⟨⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩⟩
    exact ⟨⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩⟩
  · rcases t38 with ⟨b, hb⟩
    exact ⟨b, hb⟩

def H1 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Base M → Canonical M →
    Exterior M x y z → Anchored M x y z → Triple M 3 8 11 → Triple M 4 6 10 → False

def H2 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Base M → Canonical M →
    Exterior M x y z → Anchored M x y z → Triple M 3 8 11 → Triple M 4 6 17 → False

theorem main : H1 → H2 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 M x y z base canon ext anc t38
  rcases classify46 M base with t46_10 | t46_17 | t46_18
  · exact h1 M x y z base canon ext anc t38 t46_10
  · exact h2 M x y z base canon ext anc t38 t46_17
  · obtain ⟨bN, cN, eN, aN, tN⟩ := swap1718_preserves base canon ext anc t38
    rcases t46_18 with ⟨b46, h46⟩
    exact h2 _ x y z bN cN eN aN tN ⟨b46, h46⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
