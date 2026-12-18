import OMAReductions.R_oeis_a309132_R2

/-!
# Proof of oeis-a309132.R2.H1

If `n > 1` is a composite Carmichael number with `a n = 1`, then `n` is odd (`n = 2k + 1`) and
`n ∣ den B_{2k}`. Writing `den B_{2k} = n * E`, the integrality of `F n = (num B_{2k} + E) / n`
gives `n ∣ num B_{2k} + E`, hence `p ∣ num B_{2k} + E` for every prime `p ∣ n`. On the other hand,
von Staudt–Clausen at the prime `p ∈ s` gives `num B_{2k} ≡ -(n / p) * E (mod p)` with `p ∤ E`.
Subtracting yields `p ∣ (n / p - 1) * E`, so `p ∣ n / p - 1`.
-/

open OMA.S_oeis_a309132 OMA.R_oeis_a309132_R2 Finset

theorem OMA.solution : OMA.R_oeis_a309132_R2.H1 := by
  intro n hn hnp _hsq hkor ha p hp hpn
  have hdvd_den : n ∣ (bernoulli (n - 1)).den := dvd_den_of_a n hn ha
  have hn_odd : Odd n := by
    rcases Nat.even_or_odd n with he | ho
    · exfalso
      obtain ⟨j, hj⟩ := he
      have h4 : 4 ≤ n := by
        by_contra h
        have : n = 2 := by omega
        exact hnp (this ▸ Nat.prime_two)
      have hodd1 : Odd (n - 1) := ⟨j - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd1 (by omega)] at hdvd_den
      have : n ∣ 1 := by simpa using hdvd_den
      have := Nat.le_of_dvd one_pos this
      omega
    · exact ho
  obtain ⟨k, rfl⟩ := hn_odd
  have hk_eq : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hk_eq] at hdvd_den
  set B : ℚ := bernoulli (2 * k) with hBdef
  obtain ⟨E, hE⟩ := hdvd_den
  -- Step 1: a (2k+1) = 1 implies (2k+1) ∣ B.num + E, hence p ∣ B.num + E in ℤ
  have hp_dvd_numE : (p : ℤ) ∣ B.num + (E : ℤ) := by
    unfold a at ha
    have hz := Rat.coe_int_num_of_den_eq_one ha
    set z : ℤ := (F (2 * k + 1)).num
    unfold F at hz
    rw [hk_eq, ← hBdef] at hz
    have hn0 : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hden_cast : ((B.den : ℕ) : ℚ) = ((2 * k + 1 : ℕ) : ℚ) * (E : ℚ) := by
      exact_mod_cast hE
    have hEqQ : ((B.num + (E : ℤ) : ℤ) : ℚ) = ((z * ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [hz, hden_cast]
      field_simp
      push_cast
      ring
    have hEqZ : B.num + (E : ℤ) = z * ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast hEqQ
    have hndvd : ((2 * k + 1 : ℕ) : ℤ) ∣ B.num + (E : ℤ) := ⟨z, by linarith⟩
    exact (Int.natCast_dvd_natCast.mpr hpn).trans hndvd
  -- Step 2: von Staudt-Clausen at p ∈ s
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : p ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    have hple : p ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hpn
    refine ⟨by omega, hp, ?_⟩
    simpa [hk_eq] using hkor p hp hpn
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase p with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ p := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1⟩
  have hD : (∏ q ∈ t, (q : ℚ)) * ∑ q ∈ t, (1 : ℚ) / q =
      ((∑ q ∈ t, ∏ r ∈ t.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [← Finset.mul_prod_erase t (fun r => (r : ℚ)) hq]
    field_simp
  set M : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set Q : ℕ := ∏ q ∈ t, q with hQdef
  have hpQ : ¬ p ∣ Q := by
    intro h
    rw [hQdef] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm
  have hpQZ : ¬ (p : ℤ) ∣ (Q : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  -- Step 3: p ∤ E because B.den = (2k+1) * E = p * (n/p * E) divides p * Q
  have hpE : ¬ p ∣ E := by
    intro hpe
    have hden_s : B.den ∣ ∏ q ∈ s, q := den_dvd_prod k
    rw [← Finset.mul_prod_erase s (fun q => q) hps] at hden_s
    change B.den ∣ p * Q at hden_s
    rw [hE] at hden_s
    have h1 : p * ((2 * k + 1) / p * E) ∣ p * Q := by
      rwa [← mul_assoc, Nat.mul_div_cancel' hpn]
    have h2 : (2 * k + 1) / p * E ∣ Q := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
    exact hpQ (hpe.trans ((dvd_mul_left E _).trans h2))
  have hpEZ : ¬ (p : ℤ) ∣ (E : ℤ) := fun h => hpE (Int.natCast_dvd_natCast.mp h)
  -- Step 4: B.num * Q = U * ((2k+1)/p * E) where U = p * Q * I - Q - p * M
  set U : ℤ := (p : ℤ) * (Q : ℤ) * I - (Q : ℤ) - (p : ℤ) * (M : ℤ) with hU
  have hxU : B * ((p : ℚ) * (Q : ℚ)) = (U : ℚ) := by
    have hB : B = I - 1 / (p : ℚ) - ∑ q ∈ t, (1 : ℚ) / q := by rw [hBdef, hI]; ring
    have hQc : (Q : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hQdef]; push_cast; rfl
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hB, hU]
    push_cast
    rw [← hD, ← hQc]
    field_simp
  have heq : B.num * ((p : ℤ) * (Q : ℤ)) = U * (B.den : ℤ) := by
    have h1 : (B.num : ℚ) = B * B.den := (Rat.mul_den_eq_num B).symm
    have : (B.num : ℚ) * ((p : ℚ) * (Q : ℚ)) = (U : ℚ) * B.den := by
      rw [h1, ← hxU]; ring
    exact_mod_cast this
  set m : ℕ := (2 * k + 1) / p with hmdef
  have hpm : p * m = 2 * k + 1 := Nat.mul_div_cancel' hpn
  have hm_pos : 1 ≤ m :=
    Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hpm; omega
  have heq2 : B.num * (Q : ℤ) = U * ((m : ℤ) * (E : ℤ)) := by
    have hdenZ : (B.den : ℤ) = (p : ℤ) * ((m : ℤ) * (E : ℤ)) := by
      have : B.den = p * (m * E) := by rw [hE, ← mul_assoc, hpm]
      exact_mod_cast this
    have hp0Z : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0Z
    rw [hdenZ] at heq
    linear_combination heq
  -- Step 5: p ∣ Q * (B.num + m * E), hence p ∣ B.num + m * E
  have hpPZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_numME : (p : ℤ) ∣ B.num + (m : ℤ) * (E : ℤ) := by
    have hmul : (Q : ℤ) * (B.num + (m : ℤ) * (E : ℤ)) =
        (p : ℤ) * (((Q : ℤ) * I - (M : ℤ)) * ((m : ℤ) * (E : ℤ))) := by
      rw [hU] at heq2
      linear_combination heq2
    have hd : (p : ℤ) ∣ (Q : ℤ) * (B.num + (m : ℤ) * (E : ℤ)) := ⟨_, hmul⟩
    rcases hpPZ.dvd_or_dvd hd with h | h
    · exact absurd h hpQZ
    · exact h
  -- Step 6: Subtracting gives p ∣ ((m - 1) : ℤ) * E, hence p ∣ m - 1
  have hp_dvd_diff : (p : ℤ) ∣ (((m - 1 : ℕ) : ℤ)) * (E : ℤ) := by
    have hsub : (p : ℤ) ∣ (B.num + (m : ℤ) * (E : ℤ)) - (B.num + (E : ℤ)) :=
      dvd_sub hp_dvd_numME hp_dvd_numE
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm_pos
    rw [hcast]
    convert hsub using 1
    ring
  rcases hpPZ.dvd_or_dvd hp_dvd_diff with h | h
  · exact Int.natCast_dvd_natCast.mp h
  · exact absurd h hpEZ
