import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1

/-! With the second pattern through point eight fixed, the 3-secant through points four and nine has third marked point ten or twelve. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

open Finset
open scoped Classical

open private Rows Points Model D Valid Layout Triple triangle T Pattern2 from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1


private def FewHigh (M : Model) : Prop :=
  ∀ b : Fin 37, (univ.filter fun p : Fin 10 =>
    T M b (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2

private lemma not_all_high {M : Model} (low : FewHigh M) {p q r : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q)
    (hp : p.val < 10) (hq : q.val < 10) (h : Triple M p q r) :
    10 ≤ r.val := by
  by_contra! hr
  obtain ⟨b, bp, bq, br⟩ := h
  let pn : Fin 10 := ⟨p.val, hp⟩
  let qn : Fin 10 := ⟨q.val, hq⟩
  let rn : Fin 10 := ⟨r.val, hr⟩
  have pqn : pn ≠ qn := fun eq => pq (Fin.ext (congrArg (fun z : Fin 10 => z.val) eq))
  have rpn : rn ≠ pn := fun eq => rp (Fin.ext (congrArg (fun z : Fin 10 => z.val) eq))
  have rqn : rn ≠ qn := fun eq => rq (Fin.ext (congrArg (fun z : Fin 10 => z.val) eq))
  let S := univ.filter fun z : Fin 10 =>
    T M b (.inl (⟨z.val, by omega⟩ : Fin 19)) = true
  have sub : {pn, qn, rn} ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, bp⟩
    · exact mem_filter.mpr ⟨mem_univ _, bq⟩
    · exact mem_filter.mpr ⟨mem_univ _, br⟩
  have bound := card_le_card sub
  have size : ({pn, qn, rn} : Finset (Fin 10)).card = 3 := by
    simp [pqn, rpn.symm, rqn.symm]
  rw [size] at bound
  have upper : S.card ≤ 2 := low b
  omega

def H1 : Prop := ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern2 M ∧ Triple M 4 9 10

def H2 : Prop := ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern2 M ∧ Triple M 4 9 12

private lemma candidates : ∀ r : Fin 19, r ≠ 4 → r ≠ 9 →
    Disjoint (D r) (D 4) → Disjoint (D r) (D 9) → 10 ≤ r.val →
    r = 10 ∨ r = 12 := by decide

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  rintro h1 h2 ⟨M, valid, lay, pattern⟩
  obtain ⟨r, rp, rq, dp, dq, hit⟩ := triangle M valid lay.1 4 9 (by decide) (by decide)
  have hr := not_all_high lay.2 (by decide : (4 : Fin 19) ≠ 9) rp rq
    (by decide) (by decide) hit
  rcases candidates r rp rq dp dq hr with rfl | rfl
  · exact h1 ⟨M, valid, lay, pattern, hit⟩
  · exact h2 ⟨M, valid, lay, pattern, hit⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
