import OMAStatements.S_oeis_a010051

/-!
Write n = m + 1. Every term of H (m + 1) but the last one is a multiple of m + 1, and the last
term is m !, so H (m + 1) is congruent to m ! modulo m + 1. In H (m + 2) the terms with k at most m
are multiples of m + 1, the term k = m + 1 is (m + 2) * m !, which is congruent to m !, and the
last term (m + 1) * m ! is a multiple of m + 1. Hence the product is congruent to (m !) ^ 2.
If m + 1 is prime, Wilson's theorem gives (m !) ^ 2 = 1 modulo m + 1. If m + 1 = d * e is
composite with d, e at most m, then d and e both divide m !, so m + 1 divides (m !) ^ 2.
-/

open OMA.S_oeis_a010051 Finset Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdiv : ∀ k ∈ Icc 1 m, k ∣ m ! := fun k hk =>
    Nat.dvd_factorial (by have := (mem_Icc.1 hk).1; omega) (mem_Icc.1 hk).2
  have key1 : H (m + 1) ≡ m ! [MOD m + 1] := by
    unfold H
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h2 : (m + 1)! / (m + 1) = m ! := by
      rw [Nat.factorial_succ]; exact Nat.mul_div_cancel_left _ (by omega)
    rw [h2]
    have h1 : (m + 1) ∣ ∑ k ∈ Icc 1 m, (m + 1)! / k := by
      refine Finset.dvd_sum fun k hk => ?_
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (hdiv k hk)]
      exact Dvd.intro _ rfl
    have h3 := ((Nat.modEq_zero_iff_dvd).2 h1).add_right (m !)
    simpa using h3
  have key2 : H (m + 2) ≡ m ! [MOD m + 1] := by
    unfold H
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have h2 : (m + 1 + 1)! / (m + 1 + 1) = (m + 1) * m ! := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      exact Nat.mul_div_cancel_left _ (by omega)
    have h3 : (m + 1 + 1)! / (m + 1) = (m + 2) * m ! := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      rw [show (m + 1 + 1) * ((m + 1) * m !) = (m + 1) * ((m + 2) * m !) by ring]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [h2, h3]
    have h1 : (m + 1) ∣ ∑ k ∈ Icc 1 m, (m + 1 + 1)! / k := by
      refine Finset.dvd_sum fun k hk => ?_
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      rw [show (m + 1 + 1) * ((m + 1) * m !) = (m + 1) * ((m + 2) * m !) by ring]
      rw [Nat.mul_div_assoc _ (Dvd.dvd.mul_left (hdiv k hk) _)]
      exact Dvd.intro _ rfl
    have e1 : (m + 2) * m ! ≡ m ! [MOD m + 1] := by
      have : m + 2 ≡ 1 [MOD m + 1] := by
        show (m + 2) % (m + 1) = 1 % (m + 1)
        rw [show m + 2 = 1 + (m + 1) by ring, Nat.add_mod_right]
      simpa using this.mul_right (m !)
    have e2 : (m + 1) * m ! ≡ 0 [MOD m + 1] :=
      Nat.modEq_zero_iff_dvd.2 (Dvd.intro _ rfl)
    have e0 : ∑ k ∈ Icc 1 m, (m + 1 + 1)! / k ≡ 0 [MOD m + 1] :=
      Nat.modEq_zero_iff_dvd.2 h1
    simpa using (e0.add e1).add e2
  have key : H (m + 1) * H (m + 1 + 1) % (m + 1) = m ! * m ! % (m + 1) := key1.mul key2
  rw [key]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [a, Nat.not_prime_one]
  by_cases hp : (m + 1).Prime
  · have : Fact (m + 1).Prime := ⟨hp⟩
    have hw : ((m ! : ℕ) : ZMod (m + 1)) = -1 := by
      simpa using ZMod.wilsons_lemma (p := m + 1)
    have h1 : m ! * m ! ≡ 1 [MOD m + 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [hw]
      ring
    have h2 : m ! * m ! % (m + 1) = 1 % (m + 1) := h1
    rw [h2, Nat.mod_eq_of_lt (by omega)]
    simp [a, hp]
  · obtain ⟨d, hd, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    obtain ⟨e, he⟩ := hd
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | h
      · simp at he
      · exact h
    have hele : e ≤ m := by
      by_contra hcon
      have : (m + 1) * 2 ≤ d * e := by
        calc (m + 1) * 2 ≤ e * d := Nat.mul_le_mul (by omega) hd2
          _ = d * e := Nat.mul_comm _ _
      omega
    have hdm : d ∣ m ! := Nat.dvd_factorial (by omega) (by omega)
    have hem : e ∣ m ! := Nat.dvd_factorial he1 hele
    have hdvd : (m + 1) ∣ m ! * m ! := by
      rw [he]; exact Nat.mul_dvd_mul hdm hem
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    simp [a, hp]
