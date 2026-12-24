import OMAStatements.S_mo_294162
import Mathlib

open OMA.S_mo_294162

theorem OMA.solution : type_of% @OMA.S_mo_294162.main := by
  intro n H hp r hr
  have minor (i : Fin (n+2)) (hi : i ≠ 0) : H i 0 * H i 0 < H 0 0 * H i i := by
    have := (hp.submatrix (e := ![0, i]) (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [eq_comm])).det_pos
    have hs : H 0 i = H i 0 := by simpa using congrFun₂ hp.isHermitian i 0
    rw [Matrix.det_fin_two] at this
    simp [hs] at this
    linarith
  unfold scalSym
  have row (i : Fin (n+2)) : (∑ j, r^2 * (H i 0 * H j 0 - H 0 0 * H i j) * adjSym r i j) = if i = 0 then 0 else r^4 * (H 0 0 * H i i - H i 0 * H i 0) := by
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [adjSym, Ne.symm hji]) (by simp)]
    by_cases hi : i = 0 <;> simp [adjSym, hi]; ring
  simp_rw [row]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
  · split_ifs with h
    exacts [le_rfl, mul_nonneg (by positivity) (sub_nonneg.2 (minor i h).le)]
  have h : (1 : Fin (n+2)) ≠ 0 := Fin.zero_lt_one.ne'
  simp only [if_neg h]
  exact mul_pos (by positivity) (sub_pos.2 (minor 1 h))
