import OMAStatements.S_mo_34949
import Mathlib
theorem hq2aux_34949 {n : ℕ} (x y : Fin n → Bool) (h : OMA.S_mo_34949.HypercubeEdge x y) :
    OMA.S_mo_34949.hweight y = OMA.S_mo_34949.hweight x + 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  unfold OMA.S_mo_34949.hweight
  have e : Finset.univ.filter (fun j => Function.update x i true j = true) =
      insert i (Finset.univ.filter (fun j => x j = true)) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, hj]
  rw [e, Finset.card_insert_of_notMem]
  simp [hi]

open OMA.S_mo_34949 in
theorem OMA.solution : type_of% @OMA.S_mo_34949.main := by
  rintro ⟨n, f, h01, h12, h02⟩
  have a := hq2aux_34949 _ _ h01
  have b := hq2aux_34949 _ _ h12
  have c := hq2aux_34949 _ _ h02
  omega
