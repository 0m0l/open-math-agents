import OMAStatements.S_mo_361381

-- Credit: @mjkang-estrella

namespace OMA.P_mo_361381

open OMA.S_mo_361381

/-- The plücker coordinate written as an explicit sign times the unsorted minor. -/
lemma plucker_eq {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin 2) (Fin n) R) (a b : Fin n) :
    plucker A a b =
      if a ≤ b then A 0 a * A 1 b - A 0 b * A 1 a else A 0 b * A 1 a - A 0 a * A 1 b := by
  unfold plucker
  rw [Matrix.det_fin_two]
  by_cases h : a ≤ b
  · simp [h, min_eq_left h, max_eq_right h]
  · have h' : b ≤ a := le_of_lt (lt_of_not_ge h)
    simp [h, min_eq_right h', max_eq_left h']

set_option maxHeartbeats 2000000 in
lemma key {R : Type} [CommRing R] {m : ℕ} (A : Matrix (Fin 2) (Fin (m + 1)) R)
    (a b c d : Fin (m + 1))
    (hb : (b : ℕ) = if (a : ℕ) = m then 0 else (a : ℕ) + 1)
    (hd : (d : ℕ) = if (c : ℕ) = m then 0 else (c : ℕ) + 1)
    (hac : (a : ℕ) ≠ c) (hbc : (b : ℕ) ≠ c) (had : (a : ℕ) ≠ d) :
    plucker A a c * plucker A b d =
      plucker A a d * plucker A b c + plucker A a b * plucker A c d := by
  have ha := a.isLt
  have hc := c.isLt
  simp only [plucker_eq, Fin.le_iff_val_le_val]
  split_ifs at hb hd <;> split_ifs <;> first | (exfalso; omega) | ring

end OMA.P_mo_361381

theorem OMA.solution : type_of% @OMA.S_mo_361381.main := by
  intro R _ n _ A i j hij h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero
    (NeZero.ne n))).symm⟩
  have hb := Fin.val_add_one (i - 1)
  have hd := Fin.val_add_one (j - 1)
  simp only [sub_add_cancel, Fin.ext_iff, Fin.val_last] at hb hd
  have hac : ((i - 1 : Fin (m + 1)) : ℕ) ≠ ((j - 1 : Fin (m + 1)) : ℕ) := fun h =>
    hij (by have h' := congrArg (· + 1) (Fin.ext h); simpa only [sub_add_cancel] using h')
  have hbc : (i : ℕ) ≠ ((j - 1 : Fin (m + 1)) : ℕ) := fun h =>
    h1 (by rw [Fin.ext h]; simp)
  have had : ((i - 1 : Fin (m + 1)) : ℕ) ≠ (j : ℕ) := fun h =>
    h2 (by rw [← Fin.ext h]; simp)
  exact OMA.P_mo_361381.key A (i - 1) i (j - 1) j hb hd hac hbc had
