import OMAStatements.S_mo_424850
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_424850

private theorem pair_symm (u v : Fin 6 → ℤ) : e6Pair u v = e6Pair v u := by
  unfold e6Pair
  ring

private theorem pair_pos (v : Fin 6 → ℤ) (h : ∃ i : Fin 6, v i ≠ 0) :
    0 < e6Pair v v := by
  have hsq : 6 * e6Pair v v =
      3 * (2 * v 0 - v 2) ^ 2 + (3 * v 2 - 2 * v 3) ^ 2 +
      3 * (2 * v 5 - v 4) ^ 2 + (3 * v 4 - 2 * v 3) ^ 2 +
      3 * (2 * v 1 - v 3) ^ 2 + (v 3) ^ 2 := by
    unfold e6Pair
    ring
  by_contra hle
  have hle0 : 6 * e6Pair v v ≤ 0 := by omega
  have s0 : 0 ≤ (2 * v 0 - v 2) ^ 2 := sq_nonneg _
  have s1 : 0 ≤ (3 * v 2 - 2 * v 3) ^ 2 := sq_nonneg _
  have s2 : 0 ≤ (2 * v 5 - v 4) ^ 2 := sq_nonneg _
  have s3 : 0 ≤ (3 * v 4 - 2 * v 3) ^ 2 := sq_nonneg _
  have s4 : 0 ≤ (2 * v 1 - v 3) ^ 2 := sq_nonneg _
  have s5 : 0 ≤ (v 3) ^ 2 := sq_nonneg _
  have h3 : v 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h1 : 2 * v 1 - v 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h4 : 3 * v 4 - 2 * v 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h5 : 2 * v 5 - v 4 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h2 : 3 * v 2 - 2 * v 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h0 : 2 * v 0 - v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  obtain ⟨i, hi⟩ := h
  fin_cases i <;> apply hi
  · exact (show v 0 = 0 by omega)
  · exact (show v 1 = 0 by omega)
  · exact (show v 2 = 0 by omega)
  · exact (show v 3 = 0 by omega)
  · exact (show v 4 = 0 by omega)
  · exact (show v 5 = 0 by omega)

private theorem pair_shift (u v r : Fin 6 → ℤ) (x y : ℤ) :
    e6Pair (fun i => u i - x * r i) (fun i => v i - y * r i) =
      e6Pair u v - y * e6Pair u r - x * e6Pair r v + x * y * e6Pair r r := by
  unfold e6Pair
  ring

private theorem refl_props (k : Fin 6) (u v : Fin 6 → ℤ) :
    e6Refl k (e6Refl k u) = u ∧ e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v := by
  have hn : e6Pair (simpleRoot k) (simpleRoot k) = 2 := by
    fin_cases k <;> rfl
  have hs : e6Pair (e6Refl k u) (simpleRoot k) = -e6Pair u (simpleRoot k) := by
    have he := pair_shift u (simpleRoot k) (simpleRoot k) (e6Pair u (simpleRoot k)) 0
    simp only [zero_mul, sub_zero, mul_zero, add_zero, hn] at he
    change e6Pair (fun i => u i - e6Pair u (simpleRoot k) * simpleRoot k i)
      (simpleRoot k) = _
    rw [he]
    ring
  constructor
  · funext i
    change (u i - e6Pair u (simpleRoot k) * simpleRoot k i) -
      e6Pair (e6Refl k u) (simpleRoot k) * simpleRoot k i = u i
    rw [hs]
    ring
  · change e6Pair (fun i => u i - e6Pair u (simpleRoot k) * simpleRoot k i)
        (fun i => v i - e6Pair v (simpleRoot k) * simpleRoot k i) = _
    rw [pair_shift, hn, pair_symm (simpleRoot k) v]
    ring

private theorem word_preserves (w : List (Fin 6)) (u v : Fin 6 → ℤ) :
    e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v := by
  induction w generalizing u v with
  | nil => rfl
  | cons k ks ih =>
    simp only [applyWeylWord]
    rw [ih, (refl_props k u v).2]

private theorem highest_orbit :
    ∃ w : List (Fin 6), applyWeylWord w (simpleRoot 0) = e6HighestRoot := by
  refine ⟨[2, 3, 1, 4, 3, 2, 5, 4, 3, 1], ?_⟩
  funext i
  fin_cases i <;> rfl

private theorem span_A2x3_dvd (v : Fin 6 → ℤ) (h : inIntSpan6 basisA2x3 v) :
    3 ∣ v 3 := by
  obtain ⟨c, hc⟩ := h
  have h3 := congr_fun hc 3
  norm_num [intComb6, basisA2x3, simpleRoot, e6Alpha0, e6HighestRoot] at h3
  exact ⟨-c 5, by omega⟩

private theorem span_del2_dvd (v : Fin 6 → ℤ) (h : inIntSpan6 basisA5xA1Del2 v) :
    2 ∣ v 1 := by
  obtain ⟨c, hc⟩ := h
  have h1 := congr_fun hc 1
  norm_num [intComb6, basisA5xA1Del2, simpleRoot, e6Alpha0, e6HighestRoot] at h1
  exact ⟨-c 5, by omega⟩

private theorem del2_del3_equiv :
    ∃ w : List (Fin 6),
      (∀ u v : Fin 6 → ℤ, e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v) ∧
      (∀ i : Fin 6, inIntSpan6 basisA5xA1Del3 (applyWeylWord w (basisA5xA1Del2 i))) ∧
      (∀ i : Fin 6, inIntSpan6 basisA5xA1Del2 (applyWeylWord w.reverse (basisA5xA1Del3 i))) := by
  refine ⟨[1, 3, 2, 4, 3, 1, 5, 4, 3, 2], word_preserves _, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨![-1, -1, -1, -1, -1, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 0, 0, 0, 1, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 0, 0, 1, 0, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 0, 1, 0, 0, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 1, 0, 0, 0, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 0, 0, 0, 0, -1], ?_⟩
      funext j
      fin_cases j <;> rfl
  · intro i
    fin_cases i
    · refine ⟨![-1, -1, -1, -1, -1, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 0, 0, 0, 1, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 0, 0, 1, 0, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 0, 1, 0, 0, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 1, 0, 0, 0, 0], ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨![0, 0, 0, 0, 0, -1], ?_⟩
      funext j
      fin_cases j <;> rfl

end OMA.S_mo_424850

open OMA.S_mo_424850 in
theorem OMA.solution : type_of% @OMA.S_mo_424850.main := by
  refine ⟨⟨pair_symm, ?_, pair_pos, refl_props, rfl, highest_orbit, ?_⟩,
          ⟨?_, span_A2x3_dvd, ?_, ?_, span_del2_dvd, ?_⟩,
          ⟨?_, del2_del3_equiv⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro k
    fin_cases k <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have hd := span_A2x3_dvd _ h
    norm_num [simpleRoot] at hd
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have hd := span_del2_dvd _ h
    norm_num [simpleRoot] at hd
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
