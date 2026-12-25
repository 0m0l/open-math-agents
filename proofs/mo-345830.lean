import OMAStatements.S_mo_345830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345830.main := by
  intro G D Pic _ K o tr same _ pol z add pair degree square genus sections ho hnd hso hpol hinj hdeg hz hadd htr h2 hsq hs hg
  have hfold : ∀ L : List G, pair ((L.map tr).foldr add z) = 2 * (L.length : Int) := by
    intro L
    induction L with
    | nil => simp [hz]
    | cons a L ih => simp [hadd, ih, htr a, h2]; ring
  have hfilt : K.filter (fun g => decide (same g)) = K.filter (fun g => g == o) := by
    apply List.filter_congr
    intro g _
    have : same g ↔ g = o := ⟨fun h => hinj _ _ (hpol g h), fun h => h ▸ hso⟩
    by_cases h : g = o <;> simp [this, h, hso]
  have hd : degree = 1 := by
    rw [hdeg, hfilt, ← List.count_eq_length_filter]
    exact List.count_eq_one_of_mem hnd ho
  have hpos : 0 < K.length := List.length_pos_of_mem ho
  have hsq' := hsq hd
  rw [hfold] at hsq'
  refine ⟨hd, hsq', by omega, by omega, by omega⟩
