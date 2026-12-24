import OMAStatements.S_mo_232304
import Mathlib
open OMA.S_mo_232304

theorem OMA.solution : type_of% @OMA.S_mo_232304.main := by
  intro n hn a c hc hca
  have ha : 0 < a := lt_trans hc hca
  have neD : (diskLevels n a).Nonempty := by
    refine ⟨0, fun _ => (0,0), ?_, ?_⟩ <;> simp [planar, sq_nonneg]
  have bdD : BddAbove (diskLevels n a) := by
    refine ⟨4*a^2, ?_⟩
    rintro d ⟨p,h,h'⟩
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i,j]
    have H := h' i j hij
    unfold planar at H
    nlinarith [h i,h j,sq_nonneg ((p i).1+(p j).1),sq_nonneg ((p i).2+(p j).2)]
  have liftD : diskLevels n a ⊆ surfaceLevels n a c := by
    rintro d ⟨p,h,hd⟩
    refine ⟨p, fun i => c * Real.sqrt (a^2-((p i).1^2+(p i).2^2))/a, ?_, ?_⟩
    · intro i
      have H := Real.sq_sqrt (sub_nonneg.mpr (h i))
      field_simp
      nlinarith only [H]
    · intro i j hij
      exact le_add_of_le_of_nonneg (hd i j hij) (sq_nonneg _)
  have proj : ∀ d ∈ surfaceLevels n a c, d-4*c^2 ∈ diskLevels n a := by
    rintro d ⟨p,z,h,hd⟩
    have hz (i) : (z i)^2 ≤ c^2 := by
      have H := h i
      field_simp at H
      apply le_of_not_gt
      intro hh
      nlinarith only [H, mul_pos (sq_pos_of_pos ha) (sub_pos.mpr hh),mul_nonneg (sq_nonneg ((p i).1)) (sq_nonneg c),mul_nonneg (sq_nonneg ((p i).2)) (sq_nonneg c)]
    refine ⟨p, ?_, ?_⟩
    · intro i
      nlinarith [h i,mul_nonneg (sq_nonneg a) (sq_nonneg (z i/c))]
    · intro i j hij
      nlinarith [hd i j hij,hz i,hz j,sq_nonneg (z i+z j)]
  have ub : ∀ d ∈ surfaceLevels n a c, d ≤ sSup (diskLevels n a) + 4*c^2 := by
    intro d hd
    linarith [le_csSup bdD (proj d hd)]
  exact ⟨csSup_le neD (fun d hd => le_csSup ⟨_,ub⟩ (liftD hd)), csSup_le (neD.mono liftD) ub⟩
