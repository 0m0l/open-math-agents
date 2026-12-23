import OMAStatements.S_mo_415382
import Mathlib

-- Problem: mo-415382
-- Upstream: https://mathoverflow.net/questions/415382
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_415382

namespace OMA.Aux_mo_415382

lemma bound {n : ℕ} {T : Fin n → Bool} (h : IsProperSubset T) :
    subsetCard T < n := by
  obtain ⟨i, hi⟩ := h
  have ht : (List.finRange n).countP T < (List.finRange n).length :=
    List.countP_lt_length_iff.mpr ⟨i, List.mem_finRange i, hi⟩
  simpa [subsetCard] using ht

lemma step (a b c : ℤ) (ha : 0 < a) (hc : 0 ≤ c) :
    a * b ^ 2 + c ≤ 0 ↔ b = 0 ∧ c ≤ 0 := by
  constructor
  · intro h
    have hb : b = 0 := by
      by_contra hn
      have := mul_pos ha (sq_pos_of_ne_zero hn)
      omega
    simp [hb] at h
    exact ⟨hb, h⟩
  · rintro ⟨rfl, h⟩
    simpa using h

lemma energy7 (x : Fin 7 → ℤ) :
    6 * cartanE6Aff x =
      1 * (2 * x 0 - 3 * x 1) ^ 2 + (
      3 * (1 * x 1 - 2 * x 2) ^ 2 + (
      1 * (2 * x 0 - 3 * x 3) ^ 2 + (
      3 * (1 * x 3 - 2 * x 4) ^ 2 + (
      1 * (2 * x 0 - 3 * x 5) ^ 2 + (
      3 * (1 * x 5 - 2 * x 6) ^ 2 + (
      0)))))) := by
  unfold cartanE6Aff
  ring

lemma spherical7 (T : Fin 7 → Bool) : IsSpherical cartanE6Aff T ↔ IsProperSubset T := by
  constructor
  · intro h
    by_contra hn
    have hp := h ![3, 2, 1, 2, 1, 2, 1] (fun i hi => (hn ⟨i, hi⟩).elim)
      ⟨0, by decide⟩
    revert hp
    decide
  · rintro ⟨i, hi⟩ x hx ⟨j, hj⟩
    have hz := hx i hi
    by_contra! h
    have he : 6 * cartanE6Aff x ≤ 0 := by omega
    rw [energy7] at he
    simp (disch := positivity) only [step] at he
    have hall : ∀ l, x l = 0 := by
      have hc : x 0 = 0 := by
        fin_cases i <;> simp at hz <;> omega
      intro l
      fin_cases l <;> simp <;> omega
    exact hj (hall j)

lemma energy8 (x : Fin 8 → ℤ) :
    24 * cartanE7Aff x =
      2 * (3 * x 0 - 4 * x 1) ^ 2 + (
      4 * (2 * x 1 - 3 * x 2) ^ 2 + (
      12 * (1 * x 2 - 2 * x 3) ^ 2 + (
      2 * (3 * x 0 - 4 * x 4) ^ 2 + (
      4 * (2 * x 4 - 3 * x 5) ^ 2 + (
      12 * (1 * x 5 - 2 * x 6) ^ 2 + (
      3 * (2 * x 0 - 4 * x 7) ^ 2 + (
      0))))))) := by
  unfold cartanE7Aff
  ring

lemma spherical8 (T : Fin 8 → Bool) : IsSpherical cartanE7Aff T ↔ IsProperSubset T := by
  constructor
  · intro h
    by_contra hn
    have hp := h ![4, 3, 2, 1, 3, 2, 1, 2] (fun i hi => (hn ⟨i, hi⟩).elim)
      ⟨0, by decide⟩
    revert hp
    decide
  · rintro ⟨i, hi⟩ x hx ⟨j, hj⟩
    have hz := hx i hi
    by_contra! h
    have he : 24 * cartanE7Aff x ≤ 0 := by omega
    rw [energy8] at he
    simp (disch := positivity) only [step] at he
    have hall : ∀ l, x l = 0 := by
      have hc : x 0 = 0 := by
        fin_cases i <;> simp at hz <;> omega
      intro l
      fin_cases l <;> simp <;> omega
    exact hj (hall j)


end OMA.Aux_mo_415382

open OMA.Aux_mo_415382

theorem OMA.solution : type_of% @OMA.S_mo_415382.main := by
  constructor
  · refine ⟨spherical7, fun T h => Nat.le_of_lt_succ (bound ((spherical7 T).mp h)), ?_, by decide, by decide, by decide⟩
    exact ⟨fun i => i != 0, (spherical7 _).mpr ⟨0, by decide⟩, by decide⟩
  · refine ⟨spherical8, fun T h => Nat.le_of_lt_succ (bound ((spherical8 T).mp h)), ?_, by decide, by decide, by decide⟩
    exact ⟨fun i => i != 0, (spherical8 _).mpr ⟨0, by decide⟩, by decide⟩
