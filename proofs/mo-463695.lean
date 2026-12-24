import OMAStatements.S_mo_463695

/-! Forward: S n = points within ceiling-distance n of a base point (chosen via Nonempty.some, so
no case split on emptiness is needed). Backward: the hedgehog metric 2 max (f x) (f y) + 1 off the
diagonal, with values in ℕ so that the triangle inequality is omega. -/

theorem OMA.solution : type_of% @OMA.S_mo_463695.main := by
  classical exact fun X d h0 _ _ => ⟨fun ⟨m, hm⟩ => let _ := m; ⟨fun n => {x | ⌈dist x (Nonempty.some ⟨x⟩)⌉₊ ≤ n}, fun _ _ h _ => (·.trans h), fun x => ⟨_, Nat.le.refl⟩, fun n x hx y hy => by linarith [hm x y, dist_triangle_right x y (Nonempty.some ⟨x⟩), Nat.ceil_le.1 hx, Nat.ceil_le.1 hy]⟩, fun ⟨S, hs, hx, hd⟩ => by
    choose f hf using hx
    let D x y : ℝ := (if x = y then 0 else 2 * max (f x) (f y) + 1 : ℕ)
    exact ⟨{ dist := D, dist_self := by simp [D], dist_comm := by simp [D, eq_comm, max_comm], dist_triangle x y z := by unfold D; norm_cast; split_ifs <;> simp_all <;> omega, eq_of_dist_eq_zero h := by simpa [D] using Nat.cast_eq_zero.1 h }, fun x y => show _ ≤ D x y by unfold D; split_ifs; simp_all; exact (hd _ x (hs (le_max_left _ _) (hf x)) y (hs (le_max_right _ _) (hf y))).trans (by simp)⟩⟩
