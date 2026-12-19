import OMAStatements.S_mo_480978
import Mathlib

namespace OMA.P480978

open OMA.S_mo_480978 MeasureTheory Set

theorem play_eq_iff {n : ℕ} : ∀ (h : Hist n) (d : Deal n), play d h.length = h ↔ d ∈ candidates h := by
  intro h
  induction h with
  | nil => intro d; simp [play, candidates]
  | cons r h ih =>
    intro d
    simp only [List.length_cons, play, List.cons.injEq]
    show _ ↔ d ∈ candidates h ∧ record h d (fun i => vote (candidates h) h i (d i)) = r
    constructor
    · rintro ⟨hr, hh⟩
      rw [hh] at hr
      exact ⟨(ih d).1 hh, hr⟩
    · rintro ⟨hc, hr⟩
      have hh := (ih d).2 hc
      rw [hh]
      exact ⟨hr, rfl⟩

end OMA.P480978

open OMA.S_mo_480978 OMA.P480978 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_480978.main := by
  intro n hn h i x hi hcard hx b
  have hset : {d | play d h.length = h} = candidates h := Set.ext fun d => play_eq_iff h d
  have hset2 : ∀ b' : Bool, {d | play d h.length = h ∧ win h d i b'} =
      candidates h ∩ {d | win h d i b'} := by
    intro b'
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, play_eq_iff]
  unfold survival
  rw [hset2, hset2, hset]
  apply ENNReal.div_le_div_right
  unfold strategy vote
  by_cases hAB : mass i x (candidates h ∩ {d | win h d i false}) ≤
      mass i x (candidates h ∩ {d | win h d i true})
  · rw [decide_eq_true hAB]
    cases b
    · exact hAB
    · exact le_refl _
  · rw [decide_eq_false hAB]
    cases b
    · exact le_refl _
    · exact (not_le.mp hAB).le
