import OMAStatements.S_oeis_a097154

-- Proof of oeis-a097154
-- Credit: @lettucrisp

open OMA.S_oeis_a097154

theorem OMA.solution : type_of% @OMA.S_oeis_a097154.main := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hfx => ?_, by rintro (rfl | rfl) <;> decide⟩
  rcases Nat.eq_zero_or_pos x with hx0 | hxpos
  · exact Or.inl hx0
  right
  unfold f at hfx
  set L := Nat.digits 10 x with hL
  have hdig : ∀ d ∈ L, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hm9 : maxDigit x ≤ 9 := List.max_le_of_forall_le L 9 (fun d hd => Nat.le_of_lt_succ (hdig d hd))
  have hrev : reverse x = x + maxDigit x := by omega
  have odm (L : List ℕ) : Nat.ofDigits 10 L % 9 = L.sum % 9 := by
    simpa [Nat.ofDigits_one] using Nat.ofDigits_mod 10 9 L
  have hmod : reverse x % 9 = x % 9 := by
    unfold reverse
    rw [odm, List.sum_reverse, ← odm, Nat.ofDigits_digits]
  have hmpos : 1 ≤ maxDigit x := List.le_max_of_le' 0 (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hxpos.ne'))
    (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hxpos.ne'))
  have hm : maxDigit x = 9 := by omega
  rw [hm] at hrev
  have hx10 : 10 ≤ x := by
    by_contra hlt
    have : reverse x = x := by
      unfold reverse; rw [Nat.digits_of_lt 10 x (by omega) (by omega)]; simp
    omega
  obtain ⟨mid, a, hmid⟩ := (List.eq_nil_or_concat (Nat.digits 10 (x / 10))).resolve_left
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  set d0 := x % 10
  have hLf : L = d0 :: (mid ++ [a]) := by rw [hL, Nat.digits_def' (by norm_num) hxpos, hmid, List.concat_eq_append]
  have ha : a < 10 := hdig a (by simp [hLf])
  have hmidd : ∀ d ∈ mid, d < 10 := fun d hd => hdig d (by simp [hLf, hd])
  set M := Nat.ofDigits 10 mid
  set M' := Nat.ofDigits 10 mid.reverse
  set Q := 10 ^ mid.length with hQ
  have hMlt : M < Q := Nat.ofDigits_lt_base_pow_length (by norm_num) hmidd
  have hxe : x = d0 + 10 * (M + Q * a) := by
    have := Nat.ofDigits_digits 10 x
    rw [← hL, hLf, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton] at this
    rw [← this]
  have hre : reverse x = a + 10 * (M' + Q * d0) := by
    unfold reverse
    rw [← hL, hLf, List.reverse_cons, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_append,
      Nat.ofDigits_singleton, List.length_reverse]
  rw [hre, hxe] at hrev
  have hcase : d0 = a + 1 ∨ (d0 = 0 ∧ a = 9) := by omega
  rcases hcase with hc | ⟨hc1, hc2⟩
  · have hQa : Q * d0 = Q * a + Q := by rw [hc]; ring
    have hM'0 : M' = 0 := by omega
    have hM0 : Nat.ofDigits 10 mid = 0 := by
      rw [List.eq_replicate_iff.2 ⟨rfl, fun d hd => Nat.digits_zero_of_eq_zero (by norm_num) hM'0 d (List.mem_reverse.2 hd)⟩]
      simp
    have hmidnil : mid = [] := by simpa [hQ, hM0] using (show Q = 1 by omega)
    have hmax : maxDigit x = max d0 (max a 0) := by
      unfold maxDigit
      rw [← hL, hLf, hmidnil]
      rfl
    rw [hm] at hmax
    rw [show Q = 1 by omega] at hxe
    omega
  · have : M' < Q := by
      rw [hQ, ← List.length_reverse]
      exact Nat.ofDigits_lt_base_pow_length (by norm_num) fun d hd => hmidd d (List.mem_reverse.1 hd)
    rw [hc1, hc2] at hrev
    omega
