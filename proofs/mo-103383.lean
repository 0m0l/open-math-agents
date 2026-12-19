import OMAStatements.S_mo_103383

theorem OMA.solution : type_of% @OMA.S_mo_103383.main := by
  intro d x N hN
  have h : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let v (k : ℕ) (i : _) := Int.fract (k * x i) * N
  have hv k i : 0 ≤ v k i := mul_nonneg (Int.fract_nonneg _) h.le
  let box (k : Fin (N^d+1)) (i : Fin d) : Fin N :=
    ⟨⌊v k i⌋₊, (Nat.floor_lt (hv k i)).2 (mul_lt_of_lt_one_left h (Int.fract_lt_one _))⟩
  obtain ⟨a,b,hab,e⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  wlog lt : a < b generalizing a b
  · exact this b a hab.symm e.symm (by omega)
  have ab : a.val ≤ b.val := lt.le
  refine ⟨b.val-a.val, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩⟩
  intro i
  have eqn := congrArg (fun t => (t.val : ℤ)) (congrFun e i)
  dsimp only [box] at eqn
  simp only [Int.natCast_floor_eq_floor (hv _ _)] at eqn
  refine (round_le _ (⌊b.val * x i⌋ - ⌊a.val * x i⌋)).trans_lt ((lt_div_iff₀ h).2 ?_)
  rw [← abs_of_pos h, ← abs_mul]
  convert Int.abs_sub_lt_one_of_floor_eq_floor eqn.symm using 2
  simp only [v, Int.fract, Nat.cast_sub ab, Int.cast_sub]
  ring
