import OMAStatements.S_oeis_a060393

open OMA.S_oeis_a060393

private lemma exists_avoid (q : ℕ) (hq : q.Prime) : ∃ r : ℕ, ∀ k : ℕ, ¬ q ∣ k ^ 2 + k + r := by
  have := Fact.mk hq
  have hni : ¬ Function.Injective (fun x : ZMod q => x ^ 2 + x) := by
    intro h
    have h1 : (fun x : ZMod q => x ^ 2 + x) 0 = (fun x : ZMod q => x ^ 2 + x) (-1) := by
      simp
    have h2 := h h1
    have h3 : (1 : ZMod q) = 0 := by linear_combination h2
    exact one_ne_zero h3
  have hns : ¬ Function.Surjective (fun x : ZMod q => x ^ 2 + x) := by
    rwa [← Finite.injective_iff_surjective]
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨s, hs⟩ := hns
  refine ⟨(-s).val, fun k hk => ?_⟩
  have h0 : ((k ^ 2 + k + (-s).val : ℕ) : ZMod q) = 0 := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hk
  push_cast at h0
  rw [ZMod.natCast_zmod_val] at h0
  exact hs (k : ZMod q) (by linear_combination h0)

private lemma exists_m (p : ℕ) (hp : p.Prime) :
    ∀ N : ℕ, ∃ m : ℕ, p ∣ m ∧ ∀ q, q.Prime → q < N → q < p → ∀ k, ¬ q ∣ k ^ 2 + k + m := by
  intro N
  induction N with
  | zero => exact ⟨0, dvd_zero p, fun q _ hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨m, hpm, hm⟩ := ih
    by_cases hN : N.Prime ∧ N < p
    · obtain ⟨r, hr⟩ := exists_avoid N hN.1
      have hcop : Nat.Coprime (p * (N - 1).factorial) N := by
        apply Nat.Coprime.mul_left
        · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hN.1]
          intro h
          rcases (Nat.dvd_prime hp).mp h with h1 | h1
          · exact hN.1.one_lt.ne' h1
          · omega
        · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hN.1, hN.1.dvd_factorial]
          have := hN.1.one_lt
          omega
      obtain ⟨m', h1, h2⟩ := Nat.chineseRemainder hcop m r
      refine ⟨m', ?_, ?_⟩
      · have : m' ≡ m [MOD p] := Nat.ModEq.of_mul_right _ h1
        exact (Nat.ModEq.dvd_iff this dvd_rfl).mpr hpm
      · intro q hq hqN hqp k hdvd
        rcases Nat.lt_succ_iff_lt_or_eq.mp hqN with hlt | rfl
        · have hq1 : q ∣ (N - 1).factorial := Nat.dvd_factorial hq.pos (by omega)
          have : m' ≡ m [MOD q] := (Nat.ModEq.of_mul_left _ h1).of_dvd hq1
          have h3 : k ^ 2 + k + m' ≡ k ^ 2 + k + m [MOD q] := Nat.ModEq.add_left _ this
          exact hm q hq hlt hqp k ((Nat.ModEq.dvd_iff h3 dvd_rfl).mp hdvd)
        · have h3 : k ^ 2 + k + m' ≡ k ^ 2 + k + r [MOD q] := Nat.ModEq.add_left _ h2
          exact hr k ((Nat.ModEq.dvd_iff h3 dvd_rfl).mp hdvd)
    · refine ⟨m, hpm, fun q hq hqN hqp k => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hqN with hlt | rfl
      · exact hm q hq hlt hqp k
      · exact absurd ⟨hq, hqp⟩ hN

theorem OMA.solution : type_of% @OMA.S_oeis_a060393.main := by
  intro n _ p
  have hp : p.Prime := Nat.prime_nth_prime (n - 1)
  have hex : ∃ m, 2 ≤ m ∧ IsSmallestEulerTrinomialPrime m p := by
    obtain ⟨m, hpm, hm⟩ := exists_m p hp p
    refine ⟨m + p * (p - 1).factorial * 2, ?_, hp, ⟨0, ?_, ?_⟩⟩
    · have := hp.two_le
      have : 0 < (p - 1).factorial := Nat.factorial_pos _
      nlinarith
    · simpa using dvd_add hpm (dvd_mul_of_dvd_left (dvd_mul_right p _) 2)
    · intro q hq ⟨j, hj⟩
      by_contra hlt
      push Not at hlt
      have hq1 : q ∣ p * (p - 1).factorial * 2 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos (by omega)) p) 2
      apply hm q hq hlt hlt j
      have e : j ^ 2 + j + (m + p * (p - 1).factorial * 2) =
          (j ^ 2 + j + m) + p * (p - 1).factorial * 2 := by ring
      rw [e] at hj
      exact (Nat.dvd_add_left hq1).mp hj
  classical
  obtain ⟨m, hm, hmin⟩ : ∃ m, (2 ≤ m ∧ IsSmallestEulerTrinomialPrime m p) ∧
      ∀ m', m' < m → ¬ (2 ≤ m' ∧ IsSmallestEulerTrinomialPrime m' p) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' h => Nat.find_min hex h⟩
  have hk : ∃ k, p ∣ k ^ 2 + k + m := by
    obtain ⟨k0, hk0, _⟩ := hm.2.2
    exact ⟨k0, hk0⟩
  obtain ⟨k, hk1, hkmin⟩ : ∃ k, p ∣ k ^ 2 + k + m ∧ ∀ j, j < k → ¬ p ∣ j ^ 2 + j + m :=
    ⟨Nat.find hk, Nat.find_spec hk, fun j h => Nat.find_min hk h⟩
  refine ⟨k, ⟨m, hm.1, hm.2, fun m' h2 hlt hS => hmin m' hlt ⟨h2, hS⟩, hk1, hkmin⟩, ?_⟩
  rintro k' ⟨m', h2', hS', hmin', hdvd', hlow'⟩
  have hmm : m' = m := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      exact hmin' m hm.1 hlt hm.2
    · by_contra hlt
      push Not at hlt
      exact hmin m' hlt ⟨h2', hS'⟩
  rw [hmm] at hdvd' hlow'
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    exact hlow' k hlt hk1
  · by_contra hlt
    push Not at hlt
    exact hkmin k' hlt hdvd'
