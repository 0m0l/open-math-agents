import OMAReductions.R_MagicSquares_exists_magic_square_squares_R3

private lemma parity_two_dvd {a b c : ℕ} (h : a ^ 2 + b ^ 2 = 2 * c ^ 2) :
    (2 ∣ b - a) ∧ (2 ∣ b + a) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · obtain ⟨a', rfl⟩ := even_iff_exists_two_mul.mp ha
    obtain ⟨b', rfl⟩ := even_iff_exists_two_mul.mp hb
    constructor
    · refine ⟨b' - a', ?_⟩
      omega
    · refine ⟨b' + a', ?_⟩
      ring
  · exfalso
    obtain ⟨a', rfl⟩ := even_iff_exists_two_mul.mp ha
    obtain ⟨b', rfl⟩ := hb
    have hEven : Even ((2 * a') ^ 2 + (2 * b' + 1) ^ 2) := by
      rw [h]
      exact even_two_mul (c ^ 2)
    have hOdd : Odd ((2 * a') ^ 2 + (2 * b' + 1) ^ 2) := by
      have h1 : Even ((2 * a') ^ 2) :=
        (even_two_mul a').pow_of_ne_zero (by norm_num)
      have h2 : Odd ((2 * b' + 1) ^ 2) := (show Odd (2 * b' + 1) from ⟨b', rfl⟩).pow
      exact h1.add_odd h2
    rw [even_iff_two_dvd] at hEven
    exact hOdd.not_two_dvd_nat hEven
  · exfalso
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := even_iff_exists_two_mul.mp hb
    have hEven : Even ((2 * a' + 1) ^ 2 + (2 * b') ^ 2) := by
      rw [h]
      exact even_two_mul (c ^ 2)
    have hOdd : Odd ((2 * a' + 1) ^ 2 + (2 * b') ^ 2) := by
      have h1 : Odd ((2 * a' + 1) ^ 2) := (show Odd (2 * a' + 1) from ⟨a', rfl⟩).pow
      have h2 : Even ((2 * b') ^ 2) :=
        (even_two_mul b').pow_of_ne_zero (by norm_num)
      exact h1.add_even h2
    rw [even_iff_two_dvd] at hEven
    exact hOdd.not_two_dvd_nat hEven
  · obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    constructor
    · refine ⟨b' - a', ?_⟩
      omega
    · refine ⟨b' + a' + 1, ?_⟩
      ring

theorem OMA.solution : OMA.R_MagicSquares_exists_magic_square_squares_R3.H1 := by
  intro c d hd
  constructor
  · intro hsq
    have hsq1 := hsq.1
    have hsq2 := hsq.2
    rw [isSquare_iff_exists_sq] at hsq1 hsq2
    obtain ⟨a, ha⟩ := hsq1
    obtain ⟨b, hb⟩ := hsq2
    have hcne : c ≠ 0 := by
      intro h0
      subst c
      simp at hd
    have hcpos : 0 < c := Nat.pos_of_ne_zero hcne
    have hd_le : d ≤ c ^ 2 := le_of_lt hd
    have habd : a ^ 2 + 2 * d = b ^ 2 := by
      rw [← ha, ← hb]
      omega
    have h_ab : a ^ 2 + b ^ 2 = 2 * c ^ 2 := by
      rw [← ha, ← hb]
      omega
    have hsqle : a ^ 2 ≤ b ^ 2 := by
      rw [← ha, ← hb]
      omega
    have hab : a ≤ b := (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsqle
    obtain ⟨h2sub, h2add⟩ := parity_two_dvd h_ab
    let u := (b - a) / 2
    let v := (b + a) / 2
    have h2u : 2 * u = b - a := by
      dsimp [u]
      exact Nat.mul_div_cancel' h2sub
    have h2v : 2 * v = b + a := by
      dsimp [v]
      exact Nat.mul_div_cancel' h2add
    have h2uZ : (2 : ℤ) * (u : ℤ) = (b : ℤ) - (a : ℤ) := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) h2u
      rw [Nat.cast_sub hab] at h
      push_cast at h
      exact h
    have h2vZ : (2 : ℤ) * (v : ℤ) = (b : ℤ) + (a : ℤ) := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) h2v
      push_cast at h
      exact h
    have habdZ : (a : ℤ) ^ 2 + 2 * (d : ℤ) = (b : ℤ) ^ 2 := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) habd
      push_cast at h
      exact h
    have h_uv_sq : u ^ 2 + v ^ 2 = c ^ 2 := by
      have hZ : ((u ^ 2 + v ^ 2 : ℕ) : ℤ) = ((c ^ 2 : ℕ) : ℤ) := by
        push_cast
        have h_abZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by
          have h := congrArg (fun n : ℕ => (n : ℤ)) h_ab
          push_cast at h
          exact h
        have h4a : (2 * (u : ℤ)) ^ 2 + (2 * (v : ℤ)) ^ 2 =
            2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by
          rw [h2uZ, h2vZ]
          ring
        have h4b : (2 * (u : ℤ)) ^ 2 + (2 * (v : ℤ)) ^ 2 = 4 * (c : ℤ) ^ 2 := by
          rw [h4a, h_abZ]
          ring
        have h4c : (4 : ℤ) * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) = 4 * (c : ℤ) ^ 2 := by
          calc
            (4 : ℤ) * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2)
                = (2 * (u : ℤ)) ^ 2 + (2 * (v : ℤ)) ^ 2 := by ring
            _ = 4 * (c : ℤ) ^ 2 := h4b
        exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4c
      exact Nat.cast_injective hZ
    have hu_le_v : u ≤ v := by omega
    have hvpos : 0 < v := by
      by_contra hv
      have hv0 : v = 0 := by omega
      have hb0 : b = 0 := by omega
      have ha0 : a = 0 := by omega
      have hu0 : u = 0 := by dsimp [u]; omega
      have hc0 : c ^ 2 = 0 := by rw [← h_uv_sq, hu0, hv0]; norm_num
      have hc2pos : 0 < c ^ 2 := pow_pos hcpos 2
      omega
    let k := Nat.gcd u v
    let u' := u / k
    let v' := v / k
    have hkpos : 0 < k := Nat.gcd_pos_of_pos_right u hvpos
    have hcop_uv' : u'.Coprime v' := by
      dsimp [u', v', k]
      exact Nat.coprime_div_gcd_div_gcd hkpos
    have hu_fact : u = k * u' := by
      dsimp [u', k]
      rw [mul_comm]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_left u v)).symm
    have hv_fact : v = k * v' := by
      dsimp [v', k]
      rw [mul_comm]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_right u v)).symm
    have hu'_le_v' : u' ≤ v' := by
      dsimp [u', v']
      exact Nat.div_le_div_right hu_le_v
    have hk_dvd_c : k ∣ c := by
      have hk2_dvd_c2 : k ^ 2 ∣ c ^ 2 := by
        rw [← h_uv_sq, hu_fact, hv_fact]
        refine ⟨u' ^ 2 + v' ^ 2, ?_⟩
        ring
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hk2_dvd_c2
    let z := c / k
    have hc_fact : c = k * z := by
      dsimp [z]
      rw [mul_comm]
      exact (Nat.div_mul_cancel hk_dvd_c).symm
    have h_uv'_sq : u' ^ 2 + v' ^ 2 = z ^ 2 := by
      have h1 : k ^ 2 * (u' ^ 2 + v' ^ 2) = k ^ 2 * z ^ 2 := by
        calc
          k ^ 2 * (u' ^ 2 + v' ^ 2) = (k * u') ^ 2 + (k * v') ^ 2 := by ring
          _ = u ^ 2 + v ^ 2 := by rw [← hu_fact, ← hv_fact]
          _ = c ^ 2 := h_uv_sq
          _ = (k * z) ^ 2 := by rw [← hc_fact]
          _ = k ^ 2 * z ^ 2 := by ring
      have hk2pos : 0 < k ^ 2 := pow_pos hkpos 2
      exact Nat.mul_left_cancel hk2pos h1
    have hpt : PythagoreanTriple (u' : ℤ) (v' : ℤ) (z : ℤ) := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) h_uv'_sq
      push_cast at h
      simpa [PythagoreanTriple, pow_two] using h
    have hgcd_int : Int.gcd (u' : ℤ) (v' : ℤ) = 1 := by
      simpa [Int.gcd_def, Nat.Coprime] using hcop_uv'
    have hle_sq : u' ^ 2 ≤ v' ^ 2 := Nat.pow_le_pow_left hu'_le_v' 2
    let x := 2 * u' * v'
    let y := v' ^ 2 - u' ^ 2
    have hy_odd : Odd y := by
      rcases hpt.even_odd_of_coprime hgcd_int with hpar | hpar
      · have heu : Even u' := (Int.even_coe_nat u').mp (Int.even_iff.mpr hpar.1)
        have hov : Odd v' := (Int.odd_coe_nat v').mp (Int.odd_iff.mpr hpar.2)
        have hEven : Even (u' ^ 2) := heu.pow_of_ne_zero (by norm_num)
        have hOdd : Odd (v' ^ 2) := hov.pow
        exact Nat.Odd.sub_even hle_sq hOdd hEven
      · have hev : Even v' := (Int.even_coe_nat v').mp (Int.even_iff.mpr hpar.2)
        have hou : Odd u' := (Int.odd_coe_nat u').mp (Int.odd_iff.mpr hpar.1)
        have hEven : Even (v' ^ 2) := hev.pow_of_ne_zero (by norm_num)
        have hOdd : Odd (u' ^ 2) := hou.pow
        exact Nat.Even.sub_odd hle_sq hEven hOdd
    have hxy_cop : x.Coprime y := by
      by_contra hnc
      rw [Nat.Prime.not_coprime_iff_dvd] at hnc
      obtain ⟨p, hp, hpx, hpy⟩ := hnc
      have hpy_not2 : p ≠ 2 := by
        intro hp2
        rw [hp2] at hpy
        exact hy_odd.not_two_dvd_nat hpy
      have hpuv : p ∣ u' * v' := by
        have hpx' : p ∣ 2 * (u' * v') := by
          have hxeq : x = 2 * (u' * v') := by dsimp [x]; ring
          rwa [hxeq] at hpx
        rcases (hp.dvd_mul.mp hpx') with hp2 | hpuv
        · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
          exact absurd hp_eq hpy_not2
        · exact hpuv
      have hy_eq : y = v' ^ 2 - u' ^ 2 := rfl
      have hy_decomp : v' ^ 2 = y + u' ^ 2 := (Nat.sub_add_cancel hle_sq).symm
      rcases (hp.dvd_mul.mp hpuv) with hpu | hpv
      · have hpu2 : p ∣ u' ^ 2 := by
          rw [pow_two]
          exact dvd_mul_of_dvd_left hpu u'
        have hpv2 : p ∣ v' ^ 2 := by
          rw [hy_decomp]
          exact dvd_add hpy hpu2
        have hpv' : p ∣ v' := hp.dvd_of_dvd_pow hpv2
        exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpu hpv') hcop_uv'
      · have hpv2 : p ∣ v' ^ 2 := by
          rw [pow_two]
          exact dvd_mul_of_dvd_left hpv v'
        have hsub : v' ^ 2 - y = u' ^ 2 := by
          rw [hy_eq]
          omega
        have hpu2 : p ∣ u' ^ 2 := by
          have hdvd := Nat.dvd_sub hpv2 hpy
          rwa [hsub] at hdvd
        have hpu' : p ∣ u' := hp.dvd_of_dvd_pow hpu2
        exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpu' hpv) hcop_uv'
    have hxy_z : x ^ 2 + y ^ 2 = z ^ 4 := by
      have hsubZ : ((v' ^ 2 - u' ^ 2 : ℕ) : ℤ) = (v' : ℤ) ^ 2 - (u' : ℤ) ^ 2 := by
        rw [Nat.cast_sub hle_sq]
        push_cast
        ring
      have hZ : ((x ^ 2 + y ^ 2 : ℕ) : ℤ) = ((z ^ 4 : ℕ) : ℤ) := by
        have hxZ : (x : ℤ) = 2 * (u' : ℤ) * (v' : ℤ) := by
          rw [show x = 2 * u' * v' from rfl]
          push_cast
          ring
        have hyZ : (y : ℤ) = (v' : ℤ) ^ 2 - (u' : ℤ) ^ 2 := by
          dsimp [y]
          exact hsubZ
        have huvZ : ((u' : ℤ) ^ 2 + (v' : ℤ) ^ 2 : ℤ) = (z : ℤ) ^ 2 := by
          have h := congrArg (fun n : ℕ => (n : ℤ)) h_uv'_sq
          push_cast at h
          exact h
        push_cast
        rw [hxZ, hyZ]
        calc
          (2 * (u' : ℤ) * (v' : ℤ)) ^ 2 + ((v' : ℤ) ^ 2 - (u' : ℤ) ^ 2) ^ 2
              = ((u' : ℤ) ^ 2 + (v' : ℤ) ^ 2) ^ 2 := by ring
          _ = ((z : ℤ) ^ 2) ^ 2 := by rw [huvZ]
          _ = (z : ℤ) ^ 4 := by ring
      exact Nat.cast_injective hZ
    have hd_eq : d = k ^ 2 * x := by
      have hduv : d = 2 * u * v := by
        have h2uv : (2 : ℤ) * ((u : ℤ) * (v : ℤ)) = (d : ℤ) := by
          have hprod : (2 * (u : ℤ)) * (2 * (v : ℤ)) = 2 * (d : ℤ) := by
            rw [h2uZ, h2vZ]
            have hdiff : ((b : ℤ) - (a : ℤ)) * ((b : ℤ) + (a : ℤ)) =
                (b : ℤ) ^ 2 - (a : ℤ) ^ 2 := by ring
            rw [hdiff]
            linarith [habdZ]
          have h2eq : (2 : ℤ) * (2 * ((u : ℤ) * (v : ℤ))) = (2 : ℤ) * (d : ℤ) := by
            calc
              2 * (2 * ((u : ℤ) * (v : ℤ))) = (2 * (u : ℤ)) * (2 * (v : ℤ)) := by ring
              _ = 2 * (d : ℤ) := hprod
          exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2eq
        have hZ : ((d : ℕ) : ℤ) = ((2 * u * v : ℕ) : ℤ) := by
          push_cast
          rw [← h2uv]
          ring
        exact Nat.cast_injective hZ
      calc
        d = 2 * u * v := hduv
        _ = 2 * (k * u') * (k * v') := by rw [hu_fact, hv_fact]
        _ = k ^ 2 * (2 * u' * v') := by ring
        _ = k ^ 2 * x := rfl
    exact ⟨k, z, x, y, hc_fact, hd_eq, hxy_cop, hy_odd, hxy_z⟩
  · rintro ⟨k, z, x, y, hc, hd_eq, hxy_cop, hy_odd, heq⟩
    have hkpos : 0 < k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      subst k
      have hc0 : c = 0 := by simpa using hc
      rw [hc0] at hd
      omega
    have hk2pos : 0 < k ^ 2 := pow_pos hkpos 2
    have hxz : x < z ^ 2 := by
      have hlt : k ^ 2 * x < k ^ 2 * z ^ 2 := by
        calc
          k ^ 2 * x = d := by rw [hd_eq]
          _ < c ^ 2 := hd
          _ = (k * z) ^ 2 := by rw [hc]
          _ = k ^ 2 * z ^ 2 := by ring
      exact (Nat.mul_lt_mul_left hk2pos).mp hlt
    have hfactor : (z ^ 2 - x) * (z ^ 2 + x) = y ^ 2 := by
      have hsubZ : ((z ^ 2 - x : ℕ) : ℤ) = (z : ℤ) ^ 2 - (x : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hxz)]
        push_cast
        ring
      have hZ : (((z ^ 2 - x) * (z ^ 2 + x) : ℕ) : ℤ) = ((y ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [hsubZ]
        have heZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (z : ℤ) ^ 4 := by
          have h := congrArg (fun n : ℕ => (n : ℤ)) heq
          push_cast at h
          exact h
        calc
          ((z : ℤ) ^ 2 - (x : ℤ)) * ((z : ℤ) ^ 2 + (x : ℤ))
              = (z : ℤ) ^ 4 - (x : ℤ) ^ 2 := by ring
          _ = (y : ℤ) ^ 2 := by linarith [heZ]
      exact Nat.cast_injective hZ
    have hcop_factor : Nat.Coprime (z ^ 2 - x) (z ^ 2 + x) := by
      by_contra hnc
      rw [Nat.Prime.not_coprime_iff_dvd] at hnc
      obtain ⟨p, hp, hpm, hpn⟩ := hnc
      have hp2x : p ∣ 2 * x := by
        have hdvd := Nat.dvd_sub hpn hpm
        rwa [show (z ^ 2 + x) - (z ^ 2 - x) = 2 * x by omega] at hdvd
      have hpy2 : p ∣ y ^ 2 := by
        rw [← hfactor]
        exact dvd_mul_of_dvd_left hpm _
      have hpy : p ∣ y := hp.dvd_of_dvd_pow hpy2
      have hpne2 : p ≠ 2 := by
        intro hp2
        rw [hp2] at hpy
        exact hy_odd.not_two_dvd_nat hpy
      have hpx : p ∣ x := by
        rcases hp.dvd_mul.mp hp2x with hp2 | hpx
        · have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
          exact absurd hp_eq2 hpne2
        · exact hpx
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpx hpy) hxy_cop
    have hunit : IsUnit (gcd (z ^ 2 - x) (z ^ 2 + x)) := by
      rw [gcd_isUnit_iff_isRelPrime]
      exact Nat.coprime_iff_isRelPrime.mp hcop_factor
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hunit hfactor
    have hfactor2 : (z ^ 2 + x) * (z ^ 2 - x) = y ^ 2 := by
      rw [mul_comm, hfactor]
    have hunit2 : IsUnit (gcd (z ^ 2 + x) (z ^ 2 - x)) := by
      rw [gcd_isUnit_iff_isRelPrime]
      exact Nat.coprime_iff_isRelPrime.mp hcop_factor.symm
    obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hunit2 hfactor2
    have hcd1 : IsSquare (c ^ 2 - d) := by
      rw [isSquare_iff_exists_sq]
      refine ⟨k * a, ?_⟩
      calc
        c ^ 2 - d = (k * z) ^ 2 - k ^ 2 * x := by rw [hc, hd_eq]
        _ = k ^ 2 * z ^ 2 - k ^ 2 * x := by
          rw [show (k * z) ^ 2 = k ^ 2 * z ^ 2 by ring]
        _ = k ^ 2 * (z ^ 2 - x) := by rw [Nat.mul_sub_left_distrib]
        _ = k ^ 2 * a ^ 2 := by rw [ha]
        _ = (k * a) ^ 2 := by ring
    have hcd2 : IsSquare (c ^ 2 + d) := by
      rw [isSquare_iff_exists_sq]
      refine ⟨k * b, ?_⟩
      calc
        c ^ 2 + d = (k * z) ^ 2 + k ^ 2 * x := by rw [hc, hd_eq]
        _ = k ^ 2 * z ^ 2 + k ^ 2 * x := by
          rw [show (k * z) ^ 2 = k ^ 2 * z ^ 2 by ring]
        _ = k ^ 2 * (z ^ 2 + x) := by rw [Nat.mul_add]
        _ = k ^ 2 * b ^ 2 := by rw [hb]
        _ = (k * b) ^ 2 := by ring
    exact ⟨hcd1, hcd2⟩
