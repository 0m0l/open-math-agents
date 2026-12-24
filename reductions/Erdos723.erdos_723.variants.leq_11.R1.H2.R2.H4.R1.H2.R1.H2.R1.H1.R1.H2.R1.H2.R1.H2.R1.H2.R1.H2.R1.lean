import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! When every medium line has at most two of the first nine marked points, the 3-secant through five and eight has third marked point eleven or thirteen. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4], [2, 3, 4], [2, 5], [3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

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
      have eq := (only (.inl d) ⟨mem_A.mp ((fixed s).symm ▸ hds), mem_A.mp ((fixed t).symm ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim


private def FewHigh (M : Model) : Prop :=
  ∀ b : Fin 37, (univ.filter fun p : Fin 9 =>
    T M b (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2

private lemma not_all_high {M : Model} (low : FewHigh M) {p q r : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q)
    (hp : p.val < 9) (hq : q.val < 9) (h : Triple M p q r) :
    9 ≤ r.val := by
  by_contra! hr
  obtain ⟨b, bp, bq, br⟩ := h
  let pn : Fin 9 := ⟨p.val, hp⟩
  let qn : Fin 9 := ⟨q.val, hq⟩
  let rn : Fin 9 := ⟨r.val, hr⟩
  have pqn : pn ≠ qn := fun eq => pq (Fin.ext (congrArg (fun z : Fin 9 => z.val) eq))
  have rpn : rn ≠ pn := fun eq => rp (Fin.ext (congrArg (fun z : Fin 9 => z.val) eq))
  have rqn : rn ≠ qn := fun eq => rq (Fin.ext (congrArg (fun z : Fin 9 => z.val) eq))
  let S := univ.filter fun z : Fin 9 =>
    T M b (.inl (⟨z.val, by omega⟩ : Fin 19)) = true
  have sub : {pn, qn, rn} ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, bp⟩
    · exact mem_filter.mpr ⟨mem_univ _, bq⟩
    · exact mem_filter.mpr ⟨mem_univ _, br⟩
  have bound := card_le_card sub
  have size : ({pn, qn, rn} : Finset (Fin 9)).card = 3 := by
    simp [pqn, rpn.symm, rqn.symm]
  rw [size] at bound
  have upper : S.card ≤ 2 := low b
  omega

def H1 : Prop := ¬ ∃ M : Model, Valid M ∧ (∀ p, A M (.inl p) = D p) ∧ FewHigh M ∧ 
  Triple M 5 8 11

def H2 : Prop := ¬ ∃ M : Model, Valid M ∧ (∀ p, A M (.inl p) = D p) ∧ FewHigh M ∧ 
  Triple M 5 8 13

private lemma candidates : ∀ r : Fin 19, r ≠ 5 → r ≠ 8 → Disjoint (D r) (D 5) → Disjoint (D r) (D 8) → 9 ≤ r.val → r = 11 ∨ r = 13 := by decide

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro h1 h2 ⟨M, valid, cols, branch⟩
  have pattern : FewHigh M := branch
  have fixed : ∀ p, A M (.inl p) = D p := cols
  obtain ⟨r, rp, rq, dp, dq, hit⟩ := triangle M valid fixed 5 8 (by decide) (by decide)
  have hr := not_all_high pattern (by decide : (5 : Fin 19) ≠ 8) rp rq (by decide) (by decide) hit
  rcases candidates r rp rq dp dq hr with rfl | rfl
  · exact h1 ⟨M, valid, fixed, pattern, hit⟩
  · exact h2 ⟨M, valid, fixed, pattern, hit⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
