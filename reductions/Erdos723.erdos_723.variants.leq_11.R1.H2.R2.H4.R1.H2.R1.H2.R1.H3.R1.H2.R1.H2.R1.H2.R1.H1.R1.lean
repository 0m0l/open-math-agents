import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! The three-secant through points 2 and 7 has third point 11, 12, 15, 16. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 =>
    (([7, 25, 42, 52, 33, 18, 12, 1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32] : List Nat)[p.val]!).testBit a.val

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

private def E (q : Fin 92) : Finset (Fin 6) :=
  (((List.finRange 6).flatMap fun a => List.replicate 6 [a])[q.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private def Layout (M : Model) : Prop :=
  (∀ p, A M (.inl p) = D p) ∧
  (∀ q, A M (.inr q) = E q) ∧
  (∀ c p, L M c (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 13 ∨ p = 15)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 0 ∨ p = 14 ∨ p = 17)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 0 ∨ p = 16 ∨ p = 18)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 9 ∨ p = 11))

private def Pattern1 (M : Model) : Prop :=
  (Triple M 1 10 17 ∧ Triple M 1 12 18)
private def Pattern2 (M : Model) : Prop :=
  (Triple M 1 12 17 ∧ Triple M 1 10 18)

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model)
    (pairs : ∀ p q : Points, p ≠ q → ∃! l : Rows, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 => L M c (.inl p) = true).card = 1)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := pairs (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := three b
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
      obtain ⟨_, _, only⟩ := pairs (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp ((fixed s).symm ▸ hds), mem_A.mp ((fixed t).symm ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := one c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim



def H1 : Prop :=
  ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern1 M ∧
    Triple M 2 7 11

def H2 : Prop :=
  ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern1 M ∧
    Triple M 2 7 12

def H3 : Prop :=
  ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern1 M ∧
    Triple M 2 7 15

def H4 : Prop :=
  ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern1 M ∧
    Triple M 2 7 16

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1
  rintro ⟨M, valid, layout, pattern⟩
  have pairs := valid.2.2.2.1
  have three := valid.2.2.2.2.2.1
  have one := valid.2.2.2.2.2.2.1
  have support := layout.1
  obtain ⟨r, hrp, hrq, hdp, hdq, hit⟩ :=
    triangle M pairs three one support 2 7 (by decide) (by decide)
  have hcase : r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 :=
    (by decide : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 → Disjoint (D r) (D 2) →
      Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16) r hrp hrq hdp hdq
  rcases hcase with rfl | rfl | rfl | rfl
  · exact h1 ⟨M, valid, layout, pattern, hit⟩
  · exact h2 ⟨M, valid, layout, pattern, hit⟩
  · exact h3 ⟨M, valid, layout, pattern, hit⟩
  · exact h4 ⟨M, valid, layout, pattern, hit⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
