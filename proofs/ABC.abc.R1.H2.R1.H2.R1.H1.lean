import OMAReductions.R_ABC_abc_R1_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ABC.abc.R1.H2.R1.H2.R1.H1`

We prove the Frey–Vieta discriminant parametrization for coprime split-cubic solutions of
`Y ^ 2 + 27 * z ^ 2 = 4 * X ^ 3`:
1. Sort the three integer roots `r₀, s₀, t₀` into `r ≤ s ≤ t`, preserving all three elementary
   symmetric polynomials `r + s + t = 0`, `r*s + s*t + t*r = -3*X`, `r*s*t = Y`.
2. Setting `u = s - r ≥ 0` and `v = t - s ≥ 0`, substituting `t = -(r + s)` gives the polynomial
   identities `u ^ 2 + u * v + v ^ 2 = 9 * X` and `(u * v * (u + v)) ^ 2 = (27 * z) ^ 2`, whence
   `u * v * (u + v) = 27 * z` by nonnegativity.
3. Passing to natural numbers `U = u.toNat`, `V = v.toNat`, congruence modulo `3` forces
   `3 ∣ U` and `3 ∣ V`, so `a = U / 3` and `b = V / 3` satisfy `X = a ^ 2 + a * b + b ^ 2` and
   `z = a * b * (a + b)` with `0 < a`, `0 < b`, and `a.Coprime b`.
-/

private lemma sort_three_int (r₀ s₀ t₀ : ℤ) :
    ∃ r s t : ℤ, r ≤ s ∧ s ≤ t ∧
      r + s + t = r₀ + s₀ + t₀ ∧
      r * s + s * t + t * r = r₀ * s₀ + s₀ * t₀ + t₀ * r₀ ∧
      r * s * t = r₀ * s₀ * t₀ := by
  rcases le_total r₀ s₀ with hrs | hsr
  · rcases le_total s₀ t₀ with hst | hts
    · exact ⟨r₀, s₀, t₀, hrs, hst, rfl, rfl, rfl⟩
    · rcases le_total r₀ t₀ with hrt | htr
      · exact ⟨r₀, t₀, s₀, hrt, hts, by ring, by ring, by ring⟩
      · exact ⟨t₀, r₀, s₀, htr, hrs, by ring, by ring, by ring⟩
  · rcases le_total r₀ t₀ with hrt | htr
    · exact ⟨s₀, r₀, t₀, hsr, hrt, by ring, by ring, by ring⟩
    · rcases le_total s₀ t₀ with hst | hts
      · exact ⟨s₀, t₀, r₀, hst, htr, by ring, by ring, by ring⟩
      · exact ⟨t₀, s₀, r₀, hts, hsr, by ring, by ring, by ring⟩

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R1_H2_R1.H1 := by
  intro X z Y hz hcop heq ⟨r₀, s₀, t₀, hsum₀, hsym₂₀, hprod₀⟩
  obtain ⟨r, s, t, hrs, hst, hsum', hsym₂', hprod'⟩ := sort_three_int r₀ s₀ t₀
  have hsum : r + s + t = 0 := hsum'.trans hsum₀
  have hsym₂ : r * s + s * t + t * r = -3 * (X : ℤ) := hsym₂'.trans hsym₂₀
  have hprod : r * s * t = Y := hprod'.trans hprod₀
  have ht : t = -(r + s) := by omega
  let u : ℤ := s - r
  let v : ℤ := t - s
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hquad_aux : u ^ 2 + u * v + v ^ 2 = -3 * (r * s + s * t + t * r) := by
    dsimp only [u, v]
    rw [ht]
    ring
  have hquad : u ^ 2 + u * v + v ^ 2 = 9 * (X : ℤ) := by
    rw [hquad_aux, hsym₂]
    ring
  have hdisc_aux : (u * v * (u + v)) ^ 2 =
      -4 * (r * s + s * t + t * r) ^ 3 - 27 * (r * s * t) ^ 2 := by
    dsimp only [u, v]
    rw [ht]
    ring
  have hdisc_sq : (u * v * (u + v)) ^ 2 = (27 * (z : ℤ)) ^ 2 := by
    rw [hdisc_aux, hsym₂, hprod]
    linear_combination -27 * heq
  have hdisc : u * v * (u + v) = 27 * (z : ℤ) := by
    have hnonneg1 : 0 ≤ u * v * (u + v) := mul_nonneg (mul_nonneg hu hv) (add_nonneg hu hv)
    have hnonneg2 : 0 ≤ 27 * (z : ℤ) := by positivity
    nlinarith
  let U : ℕ := u.toNat
  let V : ℕ := v.toNat
  have hU_eq : (U : ℤ) = u := Int.toNat_of_nonneg hu
  have hV_eq : (V : ℤ) = v := Int.toNat_of_nonneg hv
  have hQ : U ^ 2 + U * V + V ^ 2 = 9 * X := by
    have hQ_int : ((U ^ 2 + U * V + V ^ 2 : ℕ) : ℤ) = ((9 * X : ℕ) : ℤ) := by
      push_cast
      rw [hU_eq, hV_eq]
      exact hquad
    exact Nat.cast_injective hQ_int
  have hP : U * V * (U + V) = 27 * z := by
    have hP_int : ((U * V * (U + V) : ℕ) : ℤ) = ((27 * z : ℕ) : ℤ) := by
      push_cast
      rw [hU_eq, hV_eq]
      exact hdisc
    exact Nat.cast_injective hP_int
  have hmod : U % 3 = 0 ∧ V % 3 = 0 := by
    let q₁ : ℕ := U / 3
    let q₂ : ℕ := V / 3
    obtain ⟨r₁, hr₁_eq⟩ : ∃ r₁ : ℕ, U % 3 = r₁ := ⟨U % 3, rfl⟩
    obtain ⟨r₂, hr₂_eq⟩ : ∃ r₂ : ℕ, V % 3 = r₂ := ⟨V % 3, rfl⟩
    have hU_div : U = 3 * q₁ + r₁ := by rw [← hr₁_eq]; exact (Nat.div_add_mod U 3).symm
    have hV_div : V = 3 * q₂ + r₂ := by rw [← hr₂_eq]; exact (Nat.div_add_mod V 3).symm
    have hQ_mod : (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) % 3 = 0 := by
      have hexp : U ^ 2 + U * V + V ^ 2 =
          3 * (3 * q₁ ^ 2 + 2 * q₁ * r₁ + 3 * q₁ * q₂ + q₁ * r₂ + q₂ * r₁ +
            3 * q₂ ^ 2 + 2 * q₂ * r₂) + (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by
        rw [hU_div, hV_div]
        ring
      omega
    have hP_mod : (r₁ * r₂ * (r₁ + r₂)) % 3 = 0 := by
      have hexp : U * V * (U + V) =
          3 * (9 * q₁ ^ 2 * q₂ + 9 * q₁ * q₂ ^ 2 + 6 * q₁ * q₂ * r₁ + 6 * q₁ * q₂ * r₂ +
            3 * q₁ ^ 2 * r₂ + 3 * q₂ ^ 2 * r₁ + 2 * q₁ * r₁ * r₂ + 2 * q₂ * r₁ * r₂ +
            q₁ * r₂ ^ 2 + q₂ * r₁ ^ 2) + r₁ * r₂ * (r₁ + r₂) := by
        rw [hU_div, hV_div]
        ring
      omega
    have hr₁ : r₁ < 3 := by rw [← hr₁_eq]; exact Nat.mod_lt U (by decide)
    have hr₂ : r₂ < 3 := by rw [← hr₂_eq]; exact Nat.mod_lt V (by decide)
    rw [hr₁_eq, hr₂_eq]
    interval_cases r₁ <;> interval_cases r₂ <;> omega
  let a : ℕ := U / 3
  let b : ℕ := V / 3
  have hUa : U = 3 * a := by
    have := Nat.div_add_mod U 3
    omega
  have hVb : V = 3 * b := by
    have := Nat.div_add_mod V 3
    omega
  have hX : X = a ^ 2 + a * b + b ^ 2 := by
    have : 9 * (a ^ 2 + a * b + b ^ 2) = 9 * X := by
      rw [← hQ, hUa, hVb]
      ring
    omega
  have hz_eq : z = a * b * (a + b) := by
    have : 27 * (a * b * (a + b)) = 27 * z := by
      rw [← hP, hUa, hVb]
      ring
    omega
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hz_eq
    omega
  have hb : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hz_eq
    omega
  have hab : a.Coprime b := by
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    apply Nat.dvd_gcd
    · rw [hX, sq]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) a)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b))
        (by rw [sq]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) b)
    · rw [hz_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b) (a + b)
  exact ⟨a, b, ha, hb, hab, hX, hz_eq⟩
