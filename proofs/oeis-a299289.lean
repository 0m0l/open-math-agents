import OMAStatements.S_oeis_a299289

open OMA.S_oeis_a299289 PowerSeries

private theorem L (r m : ℕ) : interiorLayers r m = 4 * (r : ℚ) * m - m * (m + 1) := by
  unfold interiorLayers; induction m <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, *] <;> push_cast <;> ring

private theorem E (n : ℕ) (hn : 0 < n) (h : Even n) : shell n = (13 * (n : ℚ) ^ 2 + 4) / 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 + 1 := ⟨n / 2 - 1, by grind⟩
  rw [shell, L, show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1 + 2) / 2 = t + 1 by omega]
  push_cast; ring

private theorem O (n : ℕ) (h : Odd n) : shell n = (13 * (n : ℚ) ^ 2 + 3) / 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := h
  rw [shell, L, show (2 * t + 1) / 2 = t by omega, show (2 * t + 2) / 2 = t + 1 by omega]
  push_cast; ring

private theorem R (m : ℕ) : shell (m + 5) = 2 * shell (m + 4) - 2 * shell (m + 2) + shell (m + 1) := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [O _ ⟨t + 2, by omega⟩, E _ (by omega) ⟨t + 2, by omega⟩, E _ (by omega) ⟨t + 1, by omega⟩, O _ ⟨t, rfl⟩]
    push_cast; ring
  · rw [E _ (by omega) ⟨t + 3, by omega⟩, O _ ⟨t + 2, by omega⟩, O _ ⟨t + 1, by omega⟩, E _ (by omega) ⟨t + 1, by omega⟩]
    push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a299289.main := by
  refine ⟨?_, E, O, fun n hn => ?_⟩
  · show mk shell * ((1 - X) ^ 3 * (1 + X)) = _
    rw [show ((1 - X) ^ 3 * (1 + X) : ℚ⟦X⟧) = 1 - X ^ 1 - X ^ 1 + X ^ 3 + X ^ 3 - X ^ 4 by ring]
    rw [← map_ofNat C 6, ← map_ofNat C 12]
    ext (_ | _ | _ | _ | _ | m)
    all_goals simp [mul_sub, mul_add, coeff_mul_X_pow', coeff_X_pow]
    all_goals first | (rw [R]; ring) | norm_num [shell, interiorLayers, Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact R m
