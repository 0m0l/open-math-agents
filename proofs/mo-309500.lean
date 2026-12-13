import OMAStatements.S_mo_309500
import Mathlib
open OMA.S_mo_309500 in
def OMA.chk309 (a b c d e f : ℕ) : Bool :=
  !(decide (Adm a b c ∧ Adm a e f ∧ Adm d b f ∧ Adm d e c)) ||
  (decide (Adm a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) ∧
      Adm a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) ∧
      Adm d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) ∧
      Adm d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c)) &&
    decide (triSq a b c * triSq a e f * triSq d b f * triSq d e c =
      triSq a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) *
        triSq a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) *
        triSq d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) *
        triSq d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c)) &&
    decide (racahSum a b c d e f = racahSum a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
      ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f)))

theorem OMA.mo309500_key : ∀ a b c d e f : Fin 5,
    OMA.chk309 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

open OMA.S_mo_309500 in
theorem OMA.solution : type_of% @OMA.S_mo_309500.main := by
  intro a b c d e f ha hb hc hd he hf h1 h2 h3 h4
  have key := OMA.mo309500_key ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩
    ⟨e, by omega⟩ ⟨f, by omega⟩
  simp only [OMA.chk309, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, decide_eq_true_eq] at key
  rcases key with h | ⟨⟨hA, hP⟩, hR⟩
  · exact absurd ⟨h1, h2, h3, h4⟩ h
  · unfold sixj
    rw [if_pos ⟨h1, h2, h3, h4⟩, if_pos hA, hP, hR]
