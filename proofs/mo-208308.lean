import OMAStatements.S_mo_208308
import Mathlib
open OMA.S_mo_208308
theorem OMA.solution : type_of% @OMA.S_mo_208308.main := by
  have le {C : Type} [Fintype C] [Nonempty C] (r : C → ℝ) j : |r j| ≤ rowScale r := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j => |r j|) (Finset.mem_univ j))
  refine ⟨fun r a ha => ?_, fun A hA steps => ?_⟩
  · have h : rowScale (fun j => a * r j) = |a| * rowScale r := by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image fun j => |r j|) (Finset.univ_nonempty.image _))
      refine le_antisymm (Finset.max'_le _ _ _ ?_) ?_
      · intro y hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le r i) (abs_nonneg a)
      · rw [rowScale, ← hj, ← abs_mul]; exact le (fun j => a * r j) j
    exact ⟨h, fun j => by rw [h, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.2 ha)]⟩
  generalize hS : (fun i => rowScale (A i)) = s
  have hs i : 0 < s i := by
    obtain ⟨j, hj⟩ := hA i
    exact hS ▸ (abs_pos.2 hj).trans_le (le (A i) j)
  clear hS hA
  induction steps generalizing A with
  | nil => exact fun B => ⟨by rintro rfl; rfl, fun h => funext fun i => funext fun j => (div_left_inj' (hs i).ne').1 (congrFun (congrFun h i) j)⟩
  | cons st rest ih =>
    obtain ⟨U, k, p⟩ := st
    intro B
    have e : eliminate (divideRows A s) U k p = divideRows (eliminate A U k p) s := by
      funext i j
      simp only [eliminate, divideRows]
      split_ifs
      · by_cases hpk : A p k = 0
        · simp [hpk]
        · field_simp [hpk, (hs i).ne', (hs p).ne']
      · rfl
    simp [follows, divideRows, abs_div, abs_of_pos (hs _), (hs _).ne']
    intro _ _ _
    rw [e, ← ih]
