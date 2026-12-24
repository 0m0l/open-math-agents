import OMAStatements.S_mo_446227
import Mathlib.Tactic

open OMA.S_mo_446227

namespace OMA.P_mo_446227

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma fin_zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
lemma fin_zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
lemma fin_one_ne_two : (1 : Fin 3) ≠ 2 := by decide

lemma frob_decomp (A : Fin 3 → Fin 3 → F) (h3 : (3 : F) ≠ 0) :
    frobSq3 A = frobSq3 (weylPart3 A) + trace3 A ^ 2 / 3 := by
  simp [frobSq3, weylPart3, trace3, fin_zero_ne_one, fin_zero_ne_two, fin_one_ne_two,
    Ne.symm fin_zero_ne_one, Ne.symm fin_zero_ne_two, Ne.symm fin_one_ne_two]
  field_simp [h3] <;> ring

lemma decomp (Ap Am B : Fin 3 → Fin 3 → F) (h3 : (3 : F) ≠ 0)
    (ht : trace3 Ap = trace3 Am) :
    gb4 Ap Am B =
      frobSq3 (weylPart3 Ap) + frobSq3 (weylPart3 Am) -
        2 * frobSq3 B + 2 * trace3 Ap ^ 2 / 3 := by
  unfold gb4
  rw [frob_decomp Ap h3, frob_decomp Am h3, ← ht]
  ring

lemma frob_nonneg (A : Fin 3 → Fin 3 → F) : 0 ≤ frobSq3 A := by
  unfold frobSq3
  positivity

lemma frob_entries_zero (A : Fin 3 → Fin 3 → F) (hz : frobSq3 A = 0) :
    ∀ i j, A i j = 0 := by
  unfold frobSq3 at hz
  have h00 := sq_nonneg (A 0 0)
  have h01 := sq_nonneg (A 0 1)
  have h02 := sq_nonneg (A 0 2)
  have h10 := sq_nonneg (A 1 0)
  have h11 := sq_nonneg (A 1 1)
  have h12 := sq_nonneg (A 1 2)
  have h20 := sq_nonneg (A 2 0)
  have h21 := sq_nonneg (A 2 1)
  have h22 := sq_nonneg (A 2 2)
  intro i j
  fin_cases i <;> fin_cases j <;>
    (first
      | change A 0 0 = 0 | change A 0 1 = 0 | change A 0 2 = 0
      | change A 1 0 = 0 | change A 1 1 = 0 | change A 1 2 = 0
      | change A 2 0 = 0 | change A 2 1 = 0 | change A 2 2 = 0) <;>
    by_contra h <;> have hp := sq_pos_of_ne_zero h <;>
    linarith only [hz, hp, h00, h01, h02, h10, h11, h12, h20, h21, h22]

lemma sectional_nonneg (x y z : F)
    (h : (0 ≤ x + y + 2 * z ∧ 0 ≤ x + y - 2 * z) ∨
         (x + y + 2 * z ≤ 0 ∧ x + y - 2 * z ≤ 0)) :
    0 ≤ x ^ 2 + y ^ 2 - 2 * z ^ 2 := by
  have hp : 0 ≤ (x + y + 2 * z) * (x + y - 2 * z) := by
    rcases h with h | h
    · exact mul_nonneg h.1 h.2
    · exact mul_nonneg_of_nonpos_of_nonpos h.1 h.2
  nlinarith only [hp, sq_nonneg (x - y)]

lemma sectional_pos (x y z : F)
    (h : (0 < x + y + 2 * z ∧ 0 < x + y - 2 * z) ∨
         (x + y + 2 * z < 0 ∧ x + y - 2 * z < 0)) :
    0 < x ^ 2 + y ^ 2 - 2 * z ^ 2 := by
  have hp : 0 < (x + y + 2 * z) * (x + y - 2 * z) := by
    rcases h with h | h
    · exact mul_pos h.1 h.2
    · exact mul_pos_of_neg_of_neg h.1 h.2
  nlinarith only [hp, sq_nonneg (x - y)]

lemma diagonal (lp lm b : Fin 3 → F) :
    gb4 (diag3 lp) (diag3 lm) (diag3 b) =
      (lp 0 ^ 2 + lm 0 ^ 2 - 2 * b 0 ^ 2) +
      (lp 1 ^ 2 + lm 1 ^ 2 - 2 * b 1 ^ 2) +
      (lp 2 ^ 2 + lm 2 ^ 2 - 2 * b 2 ^ 2) := by
  simp [gb4, frobSq3, diag3, fin_zero_ne_one, fin_zero_ne_two, fin_one_ne_two,
    Ne.symm fin_zero_ne_one, Ne.symm fin_zero_ne_two, Ne.symm fin_one_ne_two]
  ring

end OMA.P_mo_446227

open OMA.P_mo_446227

theorem OMA.solution : type_of% @OMA.S_mo_446227.main := by
  refine ⟨fun _ _ _ _ Ap Am B => decomp Ap Am B, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ Ap Am h3 ht
    have hp := frob_nonneg Ap
    have hm := frob_nonneg Am
    have hb : gb4 Ap Am (fun _ _ => 0) = frobSq3 Ap + frobSq3 Am := by
      simp [gb4, frobSq3]
    refine ⟨by rw [hb]; exact add_nonneg hp hm, ?_⟩
    constructor
    · intro hz
      rw [hb] at hz
      have ep := frob_entries_zero Ap (by linarith)
      have em := frob_entries_zero Am (by linarith)
      exact ⟨by simp [weylPart3, trace3, ep], by simp [weylPart3, trace3, em],
        by simp [trace3, ep]⟩
    · rintro ⟨ep, em, et⟩
      rw [decomp Ap Am _ h3 ht]
      simp [frobSq3, ep, em, et]
  · intro F _ _ _ lp lm b _
    constructor <;> intro h <;> rw [diagonal]
    · have hn (a : Fin 3) := sectional_nonneg (lp a) (lm a) (b a)
        (h.elim (fun ha => Or.inl (ha a)) (fun ha => Or.inr (ha a)))
      exact add_nonneg (add_nonneg (hn 0) (hn 1)) (hn 2)
    · have hp (a : Fin 3) := sectional_pos (lp a) (lm a) (b a)
        (h.elim (fun ha => Or.inl (ha a)) (fun ha => Or.inr (ha a)))
      exact add_pos (add_pos (hp 0) (hp 1)) (hp 2)
  · intro F _ _ _ h x y z
    constructor
    · intro hh hx hy hz
      unfold gb6KahlerCritical
      exact add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg (hh 0) (hh 1)) (hh 2))
          (mul_nonneg (hh 0) (sq_nonneg z)))
        (mul_nonneg (hh 1) (sq_nonneg y)))
        (mul_nonneg (hh 2) (sq_nonneg x)))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx) hy) hz)
    · intro hh hx hy hz
      have hxy := mul_nonneg_of_nonpos_of_nonpos hx hy
      have hc : 2 * x * y * z ≤ 0 := by
        rw [mul_assoc (2 : F) x y]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hxy) hz
      unfold gb6KahlerCritical
      exact add_nonpos (add_nonpos (add_nonpos
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (hh 0) (hh 1)) (hh 2))
          (mul_nonpos_of_nonpos_of_nonneg (hh 0) (sq_nonneg z)))
        (mul_nonpos_of_nonpos_of_nonneg (hh 1) (sq_nonneg y)))
        (mul_nonpos_of_nonpos_of_nonneg (hh 2) (sq_nonneg x)))
        hc
  · intro F _ _ _ m
    constructor
    · rintro ⟨k, rfl⟩
      rw [pow_mul]
      norm_num
    · intro h
      have he : m = 2 * (m / 2) + 1 := by omega
      rw [he, pow_succ, pow_mul]
      norm_num
  · intro F _ _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_⟩
    rw [diagonal]
    norm_num
