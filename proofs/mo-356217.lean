import OMAStatements.S_mo_356217

open OMA.S_mo_356217 Set

theorem OMA.solution : type_of% @OMA.S_mo_356217.main := by
  have extend {S : Set ℝ} (hne : S.Nonempty) (hb : BddAbove S)
      {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ}
      (h : ∀ x ∈ S, f x ≤ a) : f (sSup S) ≤ a := by
    apply (isClosed_le hf continuous_const).closure_subset_iff.mpr h
    exact csSup_mem_closure hne hb
  have selfPair (r : ℕ) : delPezzoPair (antiCan r) (antiCan r) = 9 - (r : ℤ) := by
    simp [delPezzoPair, antiCan]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n L t s hn
    have h : blowupPair n L t s = L - t * s ^ (n - 1) := by
      unfold blowupPair
      rw [mul_assoc, ← mul_pow]
      ring
    exact ⟨h, by rw [h, sub_nonneg]⟩
  · intro n L B A hn hL hB hA hBn hAn hb hp
    have bound (ha : BddAbove A) : sSup B * sSup A ^ (n - 1) ≤ L := by
      apply extend hB hb (continuous_id.mul continuous_const)
      intro t ht
      exact extend hA ha (continuous_const.mul (continuous_id.pow _)) (hp t ht)
    refine ⟨?_, ?_⟩
    · by_cases ha : BddAbove A
      · exact bound ha
      · rw [Real.sSup_of_not_bddAbove ha]
        cases hk : n - 1 with
        | zero =>
          obtain ⟨s, hs⟩ := hA
          simpa [hk] using (csSup_le hB fun t ht => by simpa [hk] using hp t ht s hs)
        | succ k => simp [hL.le]
    · intro hsub ha
      have hs : sSup A ≤ sSup B := csSup_le hA fun s hs => le_csSup hb (hsub hs)
      have hz : 0 ≤ sSup A := by
        obtain ⟨s, hs⟩ := hA
        exact (hAn s hs).trans (le_csSup ha hs)
      calc
        sSup A ^ n = sSup A * sSup A ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        _ ≤ _ := (mul_le_mul_of_nonneg_right hs (pow_nonneg hz _)).trans (bound ha)
  · intro X inst n L sig eps hn hsig heps hes hb ha hp
    have hz : 0 ≤ sInf (range eps) := le_csInf (range_nonempty _) (by
      rintro _ ⟨x, rfl⟩
      exact heps x)
    have he (x : X) : sInf (range eps) ≤ eps x := csInf_le ha (mem_range_self x)
    have hs (x : X) : sig x ≤ sSup (range sig) := le_csSup hb (mem_range_self x)
    have hm : sSup (range sig) * sInf (range eps) ^ (n - 1) ≤ L := by
      apply extend (range_nonempty _) hb (continuous_id.mul continuous_const)
      rintro _ ⟨x, rfl⟩
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz (he x) _) (hsig x)).trans (hp x)
    obtain ⟨x⟩ := inst
    have hle := (he x).trans ((hes x).trans (hs x))
    refine ⟨hm, ?_, ?_⟩
    · calc
        sInf (range eps) ^ n = sInf (range eps) * sInf (range eps) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        _ ≤ _ := (mul_le_mul_of_nonneg_right hle (pow_nonneg hz _)).trans hm
    · intro c hc hce
      apply (le_div_iff₀ (pow_pos hc _)).mpr
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hce _)
        ((hsig x).trans (hs x))).trans hm
  · intros
    simp
  · intro r
    refine ⟨selfPair r, ?_, ?_, ?_, ?_⟩
    · intro hr
      rw [selfPair]
      omega
    · intro i
      simpa [delPezzoPair, antiCan, excDiv, mul_ite]
    · intro i
      norm_num [delPezzoPair, antiCan, mul_ite]
    · intro i j hij
      have h (k : Fin r) : (if k = i ∨ k = j then (-1 : ℤ) else 0) =
          (if k = i then -1 else 0) + (if k = j then -1 else 0) := by
        by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
      norm_num [delPezzoPair, antiCan, h, mul_add, mul_ite, Finset.sum_add_distrib]
  · refine ⟨by norm_num [selfPair], by norm_num [selfPair], ?_⟩
    intro s h₁ h₂
    exact le_antisymm (by simpa using h₂) h₁
