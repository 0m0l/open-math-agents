import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Nine-element elimination, high-minimum-rank and small-universe four/five-uniform elimination,
and local quadruple-trace selective-extension sub-reduction for the union-closed core
mo-514705.R1.H2.R1.H1.R1.H4:

* H1 proves the complete nine-element case m = 9 (Gao-Yu), advancing the universe lower bound
  to m >= 10 and the Roberts-Simpson family cardinality bound to 2 * r + 1 >= 39.
* H2 proves the general half-universe minimum-size threshold 2 * A.card >= m for all m >= 10,
  together with the 3-set-free ten-element case (m = 10, A.card >= 4) and the {3,4}-set-free
  eleven-element case (m = 11, A.card >= 5).
* H3 establishes the local quadruple-trace selective-extension obstruction for every
  four-element member S in F: if no element of S is abundant, there exist at least two
  selective disjoint one-point extension pairs (B, a) in F x S.
* H4 is the remaining open core for m >= 10 and r >= 2 * m - 1 >= 19 under both the triple
  and quadruple local trace obstructions and forced small generators.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ (F : Finset (Finset (Fin 9))),
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    ∃ k : Fin 9, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    10 ≤ m → ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ((∀ A ∈ F, A.Nonempty → m ≤ 2 * A.card) ∨
     (m = 10 ∧ ∀ A ∈ F, A.Nonempty → 4 ≤ A.card) ∨
     (m = 11 ∧ ∀ A ∈ F, A.Nonempty → 5 ≤ A.card)) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (S : Finset (Fin m)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    S ∈ F → S.card = 4 →
    (∀ i ∈ S, 2 * (F.filter (i ∈ ·)).card < F.card) →
    2 ≤ ((F ×ˢ S).filter (fun p =>
      Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card

def H4 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
    10 ≤ m → 2 * m - 1 ≤ r →
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
    (m = 10 → ∃ S ∈ F, S.card = 3) →
    (m = 11 → ∃ S ∈ F, S.card = 3 ∨ S.card = 4) →
    Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
    F.card = 2 * r + 1 →
    (∀ S ∈ F, S.card = 3 →
      3 ≤ (F.filter (fun B =>
        Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card) →
    (∀ S ∈ F, S.card = 4 →
      2 ≤ ((F ×ˢ S).filter (fun p =>
        Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R1_H1_R1.H4 := by
  classical
  intro h1 h2 h3 h4 m r
  by_cases hm_eq9 : m = 9
  · subst hm_eq9
    intro F _ _ hempty huniv huc hmin3 _ _ _
    exact h1 F hempty huniv huc hmin3
  · intro F hm9 hr hempty huniv huc hmin3 hsep hodd htriples
    have hm10 : 10 ≤ m := by omega
    by_cases hhalf : ∀ A ∈ F, A.Nonempty → m ≤ 2 * A.card
    · exact h2 m F hm10 hempty huniv huc (Or.inl hhalf)
    have hsubhalf : ∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m := by
      push_neg at hhalf
      exact hhalf
    by_cases hm10_no3 : m = 10 ∧ ¬ ∃ S ∈ F, S.card = 3
    · refine h2 m F hm10 hempty huniv huc (Or.inr (Or.inl ⟨hm10_no3.1, ?_⟩))
      intro A hAF hAne
      have h3le := hmin3 A hAF hAne
      have hne3 : A.card ≠ 3 := fun hc => hm10_no3.2 ⟨A, hAF, hc⟩
      omega
    have hm10_3 : m = 10 → ∃ S ∈ F, S.card = 3 := by
      intro hm_is_10
      by_contra hno
      exact hm10_no3 ⟨hm_is_10, hno⟩
    by_cases hm11_no34 : m = 11 ∧ ¬ ∃ S ∈ F, S.card = 3 ∨ S.card = 4
    · refine h2 m F hm10 hempty huniv huc (Or.inr (Or.inr ⟨hm11_no34.1, ?_⟩))
      intro A hAF hAne
      have h3le := hmin3 A hAF hAne
      have hne3 : A.card ≠ 3 := fun hc => hm11_no34.2 ⟨A, hAF, Or.inl hc⟩
      have hne4 : A.card ≠ 4 := fun hc => hm11_no34.2 ⟨A, hAF, Or.inr hc⟩
      omega
    have hm11_34 : m = 11 → ∃ S ∈ F, S.card = 3 ∨ S.card = 4 := by
      intro hm_is_11
      by_contra hno
      exact hm11_no34 ⟨hm_is_11, hno⟩
    by_contra hcounter
    have hstrict : ∀ i : Fin m, 2 * (F.filter (i ∈ ·)).card < F.card :=
      fun i => lt_of_not_ge (fun hle => hcounter ⟨i, hle⟩)
    have hquads : ∀ S ∈ F, S.card = 4 →
        2 ≤ ((F ×ˢ S).filter (fun p =>
          Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card :=
      fun S hSF hS4 => h3 m F S huc hSF hS4 (fun i _ => hstrict i)
    exact hcounter (h4 m r F hm10 hr hempty huniv huc hmin3 hsubhalf hm10_3 hm11_34
      hsep hodd htriples hquads)

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1
