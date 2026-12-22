import OMAStatements.S_oeis_a319798

open Nat OMA.S_oeis_a319798

theorem OMA.solution : type_of% @OMA.S_oeis_a319798.main := by
  intro
  | j+2, _ =>
  show IsLeast _ (_*(3*j+4))
  have K r q m (e : r + (3*j+5)*q = m) (h : r < 3*j+5) (i : q < 3*j+5) (p : 0 < m) : kaprekar (3*j+5) m = m ↔ q < r ∧ r*(j+1) = q*(2*j+3) := by
    cases q <;> simp (disch := omega) [← e, kaprekar, add_mul_div_left, div_eq_of_lt, mod_eq_of_lt, List.insertionSort] <;> (try split_ifs <;> simp [ofDigits] <;> ring_nf) <;> omega
  refine ⟨⟨by simp, (K (2*j+3) (j+1) _ (by ring) (by omega) (by omega) (by simp)).2 ⟨by omega, by ring⟩⟩, fun m ⟨h, i⟩ => ?_⟩
  by_contra
  obtain ⟨r, q, l, e⟩ : ∃ r q, r < 3*j+5 ∧ r + (3*j+5)*q = m := ⟨_, _, m.mod_lt (by omega), m.mod_add_div _⟩
  have := (K r q m e l (by nlinarith) h).1 i
  obtain _ | _ | _ := lt_trichotomy r (2*q+1) <;> nlinarith
