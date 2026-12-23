import OMAStatements.S_mo_248276

open OMA.S_mo_248276

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_248276.main := by
  intro p a b x y hp hp2 ha hb hx hy hxo hyo _ _ _ h
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpz : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hpodd : Odd (p : ℤ) := by
    have := hp.odd_of_ne_two hp2
    exact_mod_cast this
  have hPe : ((p ^ a : ℕ) : ℤ) = (p : ℤ) ^ a := by push_cast; rfl
  have hX : (1 : ℤ) ≤ x := by exact_mod_cast hx
  have hY : (1 : ℤ) ≤ y := by exact_mod_cast hy
  have hP3 : (3 : ℤ) ≤ (p : ℤ) ^ a := by
    calc (3 : ℤ) ≤ p := hpz
      _ = (p : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℤ) ^ a := pow_le_pow_right₀ (by omega) ha
  have hQ3 : (3 : ℤ) ≤ (p : ℤ) ^ b := by
    calc (3 : ℤ) ≤ p := hpz
      _ = (p : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℤ) ^ b := pow_le_pow_right₀ (by omega) hb
  have hxy : (x : ℤ) + y ≤ (x : ℤ) * y + 1 := by nlinarith
  have hW : (1 : ℤ) ≤ (x : ℤ) * y := by nlinarith
  -- a ≤ b
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, rfl⟩ : ∃ c, a = b + 1 + c := ⟨a - b - 1, by omega⟩
    have hc : (1 : ℤ) ≤ (p : ℤ) ^ c := one_le_pow₀ (by omega)
    have hPa : (p : ℤ) ^ (b + 1 + c) = (p : ℤ) ^ b * p * (p : ℤ) ^ c := by ring
    rw [hPa] at h
    have h1 : (p : ℤ) ^ b * p ≤ (p : ℤ) ^ b * p * (p : ℤ) ^ c := by nlinarith
    have h2 : 3 * (p : ℤ) ^ b ≤ (p : ℤ) ^ b * p * (p : ℤ) ^ c := by nlinarith
    have h3 : 3 * (p : ℤ) ^ b * ((x : ℤ) * y) ≤ (p : ℤ) ^ b * p * (p : ℤ) ^ c * x * y := by
      have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℤ) ≤ (x : ℤ) * y)
      linarith
    nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hpd : (p : ℤ) ^ (a + d) = (p : ℤ) ^ a * (p : ℤ) ^ d := pow_add _ _ _
  have hdiv : (x : ℤ) + y = (p : ℤ) ^ a * ((x : ℤ) * y - (p : ℤ) ^ d) := by
    rw [hpd] at h
    linarith
  have hPodd : Odd ((p : ℤ) ^ a) := hpodd.pow
  have hxyeven : Even ((x : ℤ) + y) := by
    have hx' : Odd (x : ℤ) := by exact_mod_cast hxo
    have hy' : Odd (y : ℤ) := by exact_mod_cast hyo
    exact hx'.add_odd hy'
  have hmeven : Even ((x : ℤ) * y - (p : ℤ) ^ d) := by
    rw [hdiv] at hxyeven
    rcases Int.even_mul.mp hxyeven with h' | h'
    · exact absurd h' (Int.not_even_iff_odd.mpr hPodd)
    · exact h'
  obtain ⟨m, hm⟩ := hmeven
  have hsum : (x : ℤ) + y = 2 * (p : ℤ) ^ a * m := by
    rw [hdiv, hm]; ring
  have hP0 : (0 : ℤ) ≤ 2 * (p : ℤ) ^ a := by linarith
  have hm1 : 1 ≤ m := by
    by_contra hm0
    push Not at hm0
    have := mul_nonpos_of_nonneg_of_nonpos hP0 (by omega : m ≤ 0)
    linarith
  have hs2 : 2 * (p : ℤ) ^ a ≤ (x : ℤ) + y := by
    have := mul_le_mul_of_nonneg_left hm1 hP0
    rw [hsum]; linarith
  have hxyge : 2 * (p : ℤ) ^ a - 1 ≤ (x : ℤ) * y := by linarith
  have hQeq : (p : ℤ) ^ (a + d) = (p : ℤ) ^ a * ((x : ℤ) * y) - ((x : ℤ) + y) := by
    linarith
  have hQ : (p : ℤ) ^ (a + d) ≥ 2 * ((p : ℤ) ^ a) ^ 2 - 3 * (p : ℤ) ^ a := by
    have h1 := mul_le_mul_of_nonneg_left hxyge (by linarith : (0 : ℤ) ≤ (p : ℤ) ^ a - 1)
    nlinarith
  have hb2 : 2 * a ≤ a + d := by
    by_contra hlt
    push Not at hlt
    have h1 : (p : ℤ) ^ (a + d + 1) ≤ (p : ℤ) ^ (2 * a) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have h2 : (p : ℤ) ^ (a + d + 1) = (p : ℤ) ^ (a + d) * p := pow_succ _ _
    have h3 : (p : ℤ) ^ (2 * a) = ((p : ℤ) ^ a) ^ 2 := by ring
    rw [h2, h3] at h1
    have h4 : 3 * (p : ℤ) ^ (a + d) ≤ (p : ℤ) ^ (a + d) * p := by nlinarith
    nlinarith
  have hb5 : 5 ≤ p → 2 * a + 1 ≤ a + d := by
    intro h5
    by_contra hlt
    push Not at hlt
    have h5z : (5 : ℤ) ≤ p := by exact_mod_cast h5
    have hP5 : (5 : ℤ) ≤ (p : ℤ) ^ a := by
      calc (5 : ℤ) ≤ p := h5z
        _ = (p : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℤ) ^ a := pow_le_pow_right₀ (by omega) ha
    have h1 : (p : ℤ) ^ (a + d) ≤ (p : ℤ) ^ (2 * a) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have h3 : (p : ℤ) ^ (2 * a) = ((p : ℤ) ^ a) ^ 2 := by ring
    rw [h3] at h1
    nlinarith
  have hodd : Odd (a + (a + d)) := by
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    obtain ⟨n, hn⟩ := hne
    have hid : ((p : ℤ) ^ a * x - 1) * ((p : ℤ) ^ a * y - 1)
        = (p : ℤ) ^ (a + (a + d)) + 1 := by
      have : (p : ℤ) ^ (a + (a + d)) = (p : ℤ) ^ a * (p : ℤ) ^ (a + d) := pow_add _ _ _
      rw [this]
      linear_combination ((p : ℤ) ^ a) * h
    have hx' : Odd (x : ℤ) := by exact_mod_cast hxo
    have hy' : Odd (y : ℤ) := by exact_mod_cast hyo
    obtain ⟨u, hu⟩ := hPodd.mul hx'
    obtain ⟨v, hv⟩ := hPodd.mul hy'
    have hpn : Odd ((p : ℤ) ^ n) := hpodd.pow
    obtain ⟨k, hk⟩ := hpn
    have hpw : (p : ℤ) ^ (a + (a + d)) = ((p : ℤ) ^ n) ^ 2 := by
      rw [hn]; ring
    have h4 : 4 * (u * v) = 4 * (k * k + k) + 2 := by
      have e1 : (p : ℤ) ^ a * x - 1 = 2 * u := by linarith
      have e2 : (p : ℤ) ^ a * y - 1 = 2 * v := by linarith
      rw [e1, e2, hpw, hk] at hid
      linarith
    generalize u * v = U at h4
    generalize k * k + k = K at h4
    omega
  refine ⟨hodd, hab, ?_, hb2, hb5⟩
  rw [hPe, hsum]
  exact ⟨2 * m, by ring⟩
