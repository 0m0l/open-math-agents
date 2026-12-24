import OMAStatements.S_mo_233042

private lemma exists_cube_div_interval :
    ∀ L : ℕ, ∃ a M : ℕ, 1 ≤ a ∧ 1 ≤ M ∧
      ∀ k : ℕ, k < L → ∃ p : ℕ, Nat.Prime p ∧ p ^ 3 ∣ a + k ∧ p ^ 3 ∣ M := by
  intro L
  induction L with
  | zero =>
    refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
    intro k hk
    omega
  | succ L ih =>
    rcases ih with ⟨a, M, ha, hM, hprev⟩
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (M + 1)
    have hq_not_dvd : ¬ q ∣ M := by
      intro hdvd
      have hle : q ≤ M := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcop_q : Nat.Coprime M q :=
      (hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd).symm
    have hcop : Nat.Coprime M (q ^ 3) := hcop_q.pow_right 3
    let r : ℕ := q ^ 3 - L % q ^ 3
    let cr := Nat.chineseRemainder hcop a r
    let a' : ℕ := cr.val + M * q ^ 3
    let M' : ℕ := M * q ^ 3
    have hq3_pos : 0 < q ^ 3 := pow_pos hq_prime.pos 3
    have hM'_pos : 1 ≤ M' := by
      have : 0 < M * q ^ 3 := Nat.mul_pos (by omega) hq3_pos
      omega
    refine ⟨a', M', by omega, hM'_pos, ?_⟩
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | hk_eq
    · obtain ⟨p, hp_prime, hp_ak, hp_M⟩ := hprev k hk_lt
      refine ⟨p, hp_prime, ?_, dvd_mul_of_dvd_left hp_M (q ^ 3)⟩
      have hmodM : a' ≡ a [MOD M] := by
        have h1 : cr.val ≡ a [MOD M] := cr.property.1
        have h2 : M * q ^ 3 ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M (q ^ 3))
        simpa [a', Nat.add_zero] using h1.add h2
      have hmodp : a' ≡ a [MOD p ^ 3] := hmodM.of_dvd hp_M
      have hmodp' : a' + k ≡ a + k [MOD p ^ 3] := hmodp.add_right k
      exact (Nat.dvd_iff_mod_eq_zero.mpr (by
        rw [hmodp', Nat.dvd_iff_mod_eq_zero.mp hp_ak]))
    · rw [hk_eq]
      refine ⟨q, hq_prime, ?_, dvd_mul_left (q ^ 3) M⟩
      have hmodq : a' ≡ r [MOD q ^ 3] := by
        have h1 : cr.val ≡ r [MOD q ^ 3] := cr.property.2
        have h2 : M * q ^ 3 ≡ 0 [MOD q ^ 3] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (q ^ 3) M)
        simpa [a', Nat.add_zero] using h1.add h2
      have hL_mod : L ≡ L % q ^ 3 [MOD q ^ 3] := (Nat.mod_modEq L (q ^ 3)).symm
      have hsum : a' + L ≡ r + L % q ^ 3 [MOD q ^ 3] := hmodq.add hL_mod
      have hr_add : r + L % q ^ 3 = q ^ 3 := by
        dsimp [r]
        have hlt : L % q ^ 3 < q ^ 3 := Nat.mod_lt L hq3_pos
        omega
      rw [hr_add] at hsum
      exact Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

private lemma not_prime_of_cube_dvd {n p : ℕ} (hp : Nat.Prime p) (hdvd : p ^ 3 ∣ n) :
    ¬ Nat.Prime n := by
  intro hn
  have hp_dvd : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) hdvd
  have hp_eq : p = n := (hn.eq_one_or_self_of_dvd p hp_dvd).resolve_left hp.ne_one
  subst hp_eq
  have hle : p ^ 3 ≤ p := Nat.le_of_dvd hp.pos hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : p < p ^ 3 := by
    calc p = p * 1 := by ring
      _ < p * (p * p) := Nat.mul_lt_mul_of_pos_left (by nlinarith) hp.pos
      _ = p ^ 3 := by ring
  omega

private lemma not_semiprime_of_cube_dvd {n p q r : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hr : Nat.Prime r) (hdvd : p ^ 3 ∣ n) : n ≠ q * r := by
  intro hEq
  rw [hEq] at hdvd
  have hp_dvd : p ∣ q * r := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) hdvd
  rcases hp.dvd_mul.mp hp_dvd with hpq | hpr
  · have hp_eq : p = q := (hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
    subst hp_eq
    have h2 : p ^ 2 ∣ r := by
      have h3 : p * p ^ 2 ∣ p * r := by simpa [pow_succ'] using hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h3
    have hp_dvd_r : p ∣ r := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h2
    have hpr_eq : p = r := (hr.eq_one_or_self_of_dvd p hp_dvd_r).resolve_left hp.ne_one
    subst hpr_eq
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h2
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  · have hp_eq : p = r := (hr.eq_one_or_self_of_dvd p hpr).resolve_left hp.ne_one
    subst hp_eq
    have h2 : p ^ 2 ∣ q := by
      have h3 : p * p ^ 2 ∣ p * q := by
        simpa [pow_succ', mul_comm] using hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h3
    have hp_dvd_q : p ∣ q := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h2
    have hpq_eq : p = q := (hq.eq_one_or_self_of_dvd p hp_dvd_q).resolve_left hp.ne_one
    subst hpq_eq
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h2
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_233042.main := by
  intro L
  obtain ⟨a, M, ha, _, hdiv⟩ := exists_cube_div_interval L
  refine ⟨a, ha, ?_⟩
  intro n han hnL
  have hk : n - a < L := by omega
  obtain ⟨p, hp, hpdvd, _⟩ := hdiv (n - a) hk
  have hna : a + (n - a) = n := by omega
  rw [hna] at hpdvd
  exact ⟨not_prime_of_cube_dvd hp hpdvd, fun q r hq hr => not_semiprime_of_cube_dvd hp hq hr hpdvd⟩
