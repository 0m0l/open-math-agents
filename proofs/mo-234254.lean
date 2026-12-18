import OMAStatements.S_mo_234254

open OMA.S_mo_234254 MvPolynomial

namespace Tracking

def idx (i : Fin 7) : Fin 9 := ⟨i.val + 2, by omega⟩

noncomputable def F : System
  | .linear => X 2
  | .quadratic i => X (idx i) ^ 2
  | .cubic _ => X 2 ^ 3 + (X 0 ^ 2 - X 0)
  | .quartic _ => X 2 ^ 4 + (X 0 + X 1 - 1)

lemma deg (e : Equation) : (F e).totalDegree = degree e := by
  cases e with
  | linear => exact totalDegree_X _
  | quadratic i => exact totalDegree_X_pow _ _
  | cubic i =>
    simp only [F, degree]
    rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
    apply lt_of_le_of_lt (totalDegree_sub _ _)
    simp [totalDegree_X_pow]
  | quartic i =>
    simp only [F, degree]
    rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
    apply lt_of_le_of_lt (totalDegree_sub _ _)
    apply max_lt
    · apply lt_of_le_of_lt (totalDegree_add _ _)
      simp
    · simp

def p : Point := fun i => if i = 0 then 1 else 0

def q : Point := fun i => if i = 1 then 1 else 0

lemma swapped : p ∘ Equiv.swap (0 : Fin 9) 1 = q := by
  funext i
  fin_cases i <;> norm_num [p, q, Equiv.swap_apply_def]

lemma root (x : Point) :
    x ∈ zeros F ↔ (∀ i, x (idx i) = 0) ∧
      x 0 ^ 2 - x 0 = 0 ∧ x 0 + x 1 - 1 = 0 := by
  constructor
  · intro h
    have hz : x 2 = 0 := by simpa [F] using h .linear
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simpa [F] using h (.quadratic i)
    · simpa [F, hz] using h (.cubic 0)
    · simpa [F, hz] using h (.quartic 0)
  · rintro ⟨h, hc, hd⟩ e
    have hz : x 2 = 0 := h 0
    cases e <;> simp [F, hz, h, hc, hd]

lemma roots : zeros F = {p, q} := by
  ext x
  rw [root, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hc, hd⟩
    have tail (i : Fin 9) (hi : 2 ≤ i.val) : x i = 0 := by
      have he : idx ⟨i.val - 2, by omega⟩ = i := by
        apply Fin.ext
        simp only [idx]
        omega
      exact he ▸ h ⟨i.val - 2, by omega⟩
    have mul : x 0 * (x 0 - 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp mul with h0 | h0
    · right
      have h1 : x 1 = 1 := by linear_combination hd - h0
      funext i
      by_cases hi : i = 0
      · simp [hi, q, h0]
      by_cases hj : i = 1
      · simp [hj, q, h1]
      rw [tail i (by omega)]
      simp [q, hj]
    · left
      have h1 : x 1 = 0 := by linear_combination hd - h0
      replace h0 := sub_eq_zero.mp h0
      funext i
      by_cases hi : i = 0
      · simp [hi, p, h0]
      by_cases hj : i = 1
      · simp [hj, p, h1]
      rw [tail i (by omega)]
      simp [p, hi]
  · rintro (rfl | rfl)
    · refine ⟨fun i => ?_, by norm_num [p], by norm_num [p]⟩
      exact if_neg (show idx i ≠ 0 by revert i; decide)
    · refine ⟨fun i => ?_, by norm_num [q], by norm_num [q]⟩
      exact if_neg (show idx i ≠ 1 by revert i; decide)

end Tracking

open Tracking

theorem OMA.solution : type_of% @OMA.S_mo_234254.main := by
  refine ⟨F, p, deg, ?_, ?_, ?_⟩
  · rw [swapped]
    intro he
    have := congrFun he 0
    norm_num [p, q] at this
  · rw [swapped, roots]
  · intro a
    refine ⟨fun e => by simp, ?_⟩
    intro ha t ht ht'
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hl : x 2 = (1 - t) * a 2 := by simpa [F] using hx .linear
    have hs : x 2 ^ 2 = (1 - t) * a 2 ^ 2 := by
      simpa only [F, map_pow, eval_X, show idx 0 = 2 from rfl] using hx (.quadratic 0)
    rw [hl] at hs
    apply mul_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr ht')) (pow_ne_zero 2 ha)
    linear_combination hs
