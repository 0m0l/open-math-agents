import OMAReductions.R_oeis_a381464_R2_H1_R1

/-!
# Reduction oeis-a381464.R2.H1.R1.H1.R1: Tribonacci PID descent in `ℤ[u] / (u^3 - u^2 - u - 1)`

The Diophantine equation `t * (t + 1) = q * (q + 1) ^ 2` (`q ≥ 2`) rewrites as
`(2 * t + 1) ^ 2 = 4 * q * (q + 1) ^ 2 + 1 = N_{K/ℚ}((q + 1) * u ^ 2 - q)` in the cubic field
`K = ℚ(u)` where `u ^ 3 = u ^ 2 + u + 1` (ring of integers `ℤ[u]`, discriminant `-44`,
class number `h_K = 1`, unit group `ℤ[u]ˣ = ⟨-1, u⟩`).

This file discharges the ENTIRE elementary arithmetic descent in pure `ℤ`:
1. Given `(q + 1) * u ^ 2 - q = ε * (a + b * u + c * u ^ 2) ^ 2` with `ε ∈ {1, -1, u, -u}`:
   - `ε = ±u` is impossible mod 2 (since the `1`- and `u^2`-coefficients sum to an even integer
     whereas `-q + (q + 1) = 1`).
   - `ε = -1` is impossible mod 4 (`x^2 + y^2 + 4yz + 2z^2 ≢ 3 (mod 4)` when `xy = -z^2`).
   - `ε = +1` sets `x = a + c, y = b, z = c`, yielding `x * y = -z^2`, `gcd(x, y) = 1`, and
     `x^2 + y^2 + 4*y*z + 2*z^2 = 1`. Writing `(x, -y, z) = (m^2, n^2, ±m*n)` factors the
     quartic as `(m - u') * (m^3 + m^2*u' + 3*m*u'^2 - u'^3) = 1`, whose only integer solutions
     have `m = 0` or `u' = 0`, contradicting `2 ≤ q`.

The reduction leaves two algebraic number theory hypotheses in `ℤ[u]`,
expressed here via integer coordinates:
- `H1` (PID square-up-to-unit factorization): `(q + 1) * u^2 - q = e * γ^2` for a unit `e ∈ ℤ[u]ˣ`.
- `H2` (Unit group modulo squares): every unit `e ∈ ℤ[u]ˣ` lies in `{±1, ±u} * (ℤ[u]ˣ)^2`.
-/

namespace OMA.R_oeis_a381464_R2_H1_R1_H1_R1

private theorem mul_unit_sq_eq (e0 e1 e2 s0 s1 s2 a b c q : ℤ)
    (h1 : -q = e0 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2))
    (h2 : 0 = e0 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +
        e1 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2))
    (h3 : q + 1 = e0 * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e1 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +
        e2 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2))
    (he : (e0 = s0 ^ 2 + 2 * s1 * s2 + s2 ^ 2 ∧
           e1 = 2 * s0 * s1 + 2 * s1 * s2 + 2 * s2 ^ 2 ∧
           e2 = 2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2) ∨
          (e0 = -(s0 ^ 2 + 2 * s1 * s2 + s2 ^ 2) ∧
           e1 = -(2 * s0 * s1 + 2 * s1 * s2 + 2 * s2 ^ 2) ∧
           e2 = -(2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2)) ∨
          (e0 = 2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2 ∧
           e1 = s0 ^ 2 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 3 * s2 ^ 2 ∧
           e2 = 2 * s0 * s1 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 4 * s2 ^ 2) ∨
          (e0 = -(2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2) ∧
           e1 = -(s0 ^ 2 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 3 * s2 ^ 2) ∧
           e2 = -(2 * s0 * s1 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 4 * s2 ^ 2))) :
    ∃ A B C : ℤ,
      (-q = A ^ 2 + 2 * B * C + C ^ 2 ∧
       0 = 2 * A * B + 2 * B * C + 2 * C ^ 2 ∧
       q + 1 = 2 * A * C + B ^ 2 + 2 * B * C + 2 * C ^ 2) ∨
      (-q = -(A ^ 2 + 2 * B * C + C ^ 2) ∧
       0 = -(2 * A * B + 2 * B * C + 2 * C ^ 2) ∧
       q + 1 = -(2 * A * C + B ^ 2 + 2 * B * C + 2 * C ^ 2)) ∨
      (-q = 2 * A * C + B ^ 2 + 2 * B * C + 2 * C ^ 2 ∧
       0 = A ^ 2 + 2 * A * C + B ^ 2 + 4 * B * C + 3 * C ^ 2 ∧
       q + 1 = 2 * A * B + 2 * A * C + B ^ 2 + 4 * B * C + 4 * C ^ 2) ∨
      (-q = -(2 * A * C + B ^ 2 + 2 * B * C + 2 * C ^ 2) ∧
       0 = -(A ^ 2 + 2 * A * C + B ^ 2 + 4 * B * C + 3 * C ^ 2) ∧
       q + 1 = -(2 * A * B + 2 * A * C + B ^ 2 + 4 * B * C + 4 * C ^ 2)) := by
  refine ⟨s0 * a + s1 * c + s2 * b + s2 * c,
          s0 * b + s1 * a + s1 * c + s2 * b + 2 * s2 * c,
          s0 * c + s1 * b + s2 * a + s1 * c + s2 * b + 2 * s2 * c, ?_⟩
  rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · exact Or.inr (Or.inl ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩))

private theorem no_sol_plus_one {A B C q : ℤ} (hq : 2 ≤ q)
    (h1 : -q = A ^ 2 + 2 * B * C + C ^ 2)
    (h2 : 0 = 2 * A * B + 2 * B * C + 2 * C ^ 2)
    (h3 : q + 1 = 2 * A * C + B ^ 2 + 2 * B * C + 2 * C ^ 2) : False := by
  suffices hpos : ∀ a b c : ℤ, 0 ≤ a + c →
      -q = a ^ 2 + 2 * b * c + c ^ 2 →
      0 = 2 * a * b + 2 * b * c + 2 * c ^ 2 →
      q + 1 = 2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2 → False by
    by_cases hsign : 0 ≤ A + C
    · exact hpos A B C hsign h1 h2 h3
    · exact hpos (-A) (-B) (-C) (by omega)
        (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
  intro a b c hx0 ha1 ha2 ha3
  set x : ℤ := a + c
  set y : ℤ := b
  set z : ℤ := c
  have hxy : x * (-y) = z ^ 2 := by
    have : 2 * (x * (-y) - z ^ 2) = 0 := by
      simp only [x, y, z]
      linear_combination ha2
    omega
  have hsum : x ^ 2 + y ^ 2 + 4 * y * z + 2 * z ^ 2 = 1 := by
    simp only [x, y, z]
    linear_combination -ha1 - ha3
  have hxne : x ≠ 0 := by
    intro hx0'
    have hz0 : z = 0 := by
      have : z ^ 2 = 0 := by rw [← hxy, hx0']; ring
      exact sq_eq_zero_iff.mp this
    have ha0 : a = 0 := by omega
    have hy1 : y ^ 2 = 1 := by
      rw [hx0', hz0] at hsum
      linarith
    have hq0 : q + 1 = 1 := by
      simpa [ha0, hz0, hy1] using ha3
    omega
  have hyne : y ≠ 0 := by
    intro hy0'
    have hz0 : z = 0 := by
      have : z ^ 2 = 0 := by rw [← hxy, hy0']; ring
      exact sq_eq_zero_iff.mp this
    have hq0 : q + 1 = 0 := by
      simpa [hy0', hz0] using ha3
    omega
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxne)
  have hnypos : 0 < -y := by
    by_contra! h
    have hn : -y < 0 := lt_of_le_of_ne h (by omega)
    have hbad : x * (-y) < 0 := mul_neg_of_pos_of_neg hxpos hn
    rw [hxy] at hbad
    exact (not_lt_of_ge (sq_nonneg z)) hbad
  have hcop : Nat.Coprime x.natAbs (-y).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpx : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
    have hpy : (p : ℤ) ∣ y := by
      have h1' : (p : ℤ) ∣ -y := Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
      exact dvd_neg.mp h1'
    have hpz2 : (p : ℤ) ∣ z ^ 2 := by
      rw [← hxy]
      exact dvd_mul_of_dvd_left hpx (-y)
    have hpz : (p : ℤ) ∣ z := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpz2
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← hsum]
      exact dvd_add (dvd_add (dvd_add (dvd_pow hpx (by decide)) (dvd_pow hpy (by decide)))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpy 4) z))
        (dvd_mul_of_dvd_right (dvd_pow hpz (by decide)) 2)
    have hple1 : p ≤ 1 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hp1)
    exact absurd hple1 (not_le_of_gt hp.one_lt)
  have hnat_mul : x.natAbs * (-y).natAbs = z.natAbs ^ 2 := by
    have h1' : ((x * (-y)).natAbs : ℕ) = (z ^ 2).natAbs := congrArg Int.natAbs hxy
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1'
  obtain ⟨m, hm⟩ := exists_eq_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hcop)) hnat_mul
  obtain ⟨n, hn⟩ := exists_eq_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hcop.symm))
    (show (-y).natAbs * x.natAbs = z.natAbs ^ 2 from by simpa only [mul_comm] using hnat_mul)
  have hx_eq : x = (m : ℤ) ^ 2 := by
    rw [← Int.natAbs_of_nonneg hx0, hm]
    push_cast
    rfl
  have hy_eq : y = -((n : ℤ) ^ 2) := by
    have hny_eq : -y = (n : ℤ) ^ 2 := by
      rw [← Int.natAbs_of_nonneg hnypos.le, hn]
      push_cast
      rfl
    linarith
  have hz_sq : z ^ 2 = ((m : ℤ) * (n : ℤ)) ^ 2 := by
    rw [← hxy, hx_eq, hy_eq]
    ring
  have hmne : (m : ℤ) ≠ 0 := by
    intro h0
    rw [h0] at hx_eq
    exact hxne (by simpa using hx_eq)
  have hnne : (n : ℤ) ≠ 0 := by
    intro h0
    rw [h0] at hy_eq
    exact hyne (by simpa using hy_eq)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with hz_eq | hz_eq
  · have hfac : ((m : ℤ) - (n : ℤ)) *
        ((m : ℤ) ^ 3 + (m : ℤ) ^ 2 * (n : ℤ) + 3 * (m : ℤ) * (n : ℤ) ^ 2 - (n : ℤ) ^ 3) = 1 := by
      rw [hx_eq, hy_eq, hz_eq] at hsum
      linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨hmn, hP⟩ | ⟨hmn, hP⟩
    · have hm_eq : (m : ℤ) = (n : ℤ) + 1 := by omega
      rw [hm_eq] at hP
      have hzero : 4 * (n : ℤ) * ((n : ℤ) + 1) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h4n | hn1
      · have : (n : ℤ) = 0 := by omega
        exact hnne this
      · have : (n : ℤ) + 1 = 0 := sq_eq_zero_iff.mp hn1
        exact hmne (by omega)
    · have hn_eq : (n : ℤ) = (m : ℤ) + 1 := by omega
      rw [hn_eq] at hP
      have hzero : 4 * (m : ℤ) ^ 2 * ((m : ℤ) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h4m | hm1
      · have : (m : ℤ) ^ 2 = 0 := by omega
        exact hmne (sq_eq_zero_iff.mp this)
      · exact hnne (by omega)
  · set u : ℤ := -(n : ℤ)
    have hune : u ≠ 0 := by omega
    have hfac : ((m : ℤ) - u) *
        ((m : ℤ) ^ 3 + (m : ℤ) ^ 2 * u + 3 * (m : ℤ) * u ^ 2 - u ^ 3) = 1 := by
      rw [hx_eq, hy_eq, hz_eq] at hsum
      simp only [u]
      linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨hmu, hP⟩ | ⟨hmu, hP⟩
    · have hm_eq : (m : ℤ) = u + 1 := by omega
      rw [hm_eq] at hP
      have hzero : 4 * u * (u + 1) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h4u | hu1
      · exact hune (by omega)
      · have : u + 1 = 0 := sq_eq_zero_iff.mp hu1
        exact hmne (by omega)
    · have hu_eq : u = (m : ℤ) + 1 := by omega
      rw [hu_eq] at hP
      have hzero : 4 * (m : ℤ) ^ 2 * ((m : ℤ) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h4m | hm1
      · have : (m : ℤ) ^ 2 = 0 := by omega
        exact hmne (sq_eq_zero_iff.mp this)
      · exact hune (by omega)

private theorem no_sol_minus_one {A B C q : ℤ}
    (h1 : -q = -(A ^ 2 + 2 * B * C + C ^ 2))
    (h2 : 0 = -(2 * A * B + 2 * B * C + 2 * C ^ 2))
    (h3 : q + 1 = -(2 * A * C + B ^ 2 + 2 * B * C + 2 * C ^ 2)) : False := by
  set x : ℤ := A + C
  set y : ℤ := B
  set z : ℤ := C
  have hxy : x * y = -(z ^ 2) := by
    have : 2 * (x * y + z ^ 2) = 0 := by
      simp only [x, y, z]
      linear_combination h2
    omega
  have hsum : x ^ 2 + y ^ 2 + 4 * y * z + 2 * z ^ 2 = -1 := by
    simp only [x, y, z]
    linear_combination h1 + h3
  have hxmod : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
    have hsq : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by
      rw [sq, sq, Int.mul_emod]
    rw [hsq]
    interval_cases (x % 4) <;> decide
  have hymod : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    have := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 4)
    have hsq : y ^ 2 % 4 = (y % 4) ^ 2 % 4 := by
      rw [sq, sq, Int.mul_emod]
    rw [hsq]
    interval_cases (y % 4) <;> decide
  by_cases hz : z % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, z = 2 * k := ⟨z / 2, by omega⟩
    have hmod : (x ^ 2 + y ^ 2 + 4 * y * (2 * k) + 2 * (2 * k) ^ 2) % 4 = 3 := by
      rw [hsum]
      decide
    have hmod2 : (x ^ 2 + y ^ 2) % 4 = 3 := by
      have : x ^ 2 + y ^ 2 + 4 * y * (2 * k) + 2 * (2 * k) ^ 2 =
          (x ^ 2 + y ^ 2) + 4 * (2 * y * k + 2 * k ^ 2) := by ring
      rw [this, Int.add_mul_emod_self_left] at hmod
      exact hmod
    omega
  · have hzodd : z % 2 = 1 := by omega
    have hxodd : x % 2 = 1 := by
      by_contra hxe
      have h2x : x % 2 = 0 := by omega
      have h2z2 : (z ^ 2) % 2 = 1 := by
        rw [sq, Int.mul_emod, hzodd]
        decide
      have h2xy : (x * y) % 2 = 0 := by
        rw [Int.mul_emod, h2x]
        simp
      omega
    have hyodd : y % 2 = 1 := by
      by_contra hye
      have h2y : y % 2 = 0 := by omega
      have h2z2 : (z ^ 2) % 2 = 1 := by
        rw [sq, Int.mul_emod, hzodd]
        decide
      have h2xy : (x * y) % 2 = 0 := by
        rw [Int.mul_emod, h2y]
        simp
      omega
    obtain ⟨kx, hx_eq⟩ : ∃ kx : ℤ, x = 2 * kx + 1 := ⟨x / 2, by omega⟩
    obtain ⟨ky, hy_eq⟩ : ∃ ky : ℤ, y = 2 * ky + 1 := ⟨y / 2, by omega⟩
    obtain ⟨kz, hz_eq⟩ : ∃ kz : ℤ, z = 2 * kz + 1 := ⟨z / 2, by omega⟩
    rw [hx_eq, hy_eq, hz_eq] at hsum
    have h4 : ((2 * kx + 1) ^ 2 + (2 * ky + 1) ^ 2 + 4 * (2 * ky + 1) * (2 * kz + 1) +
        2 * (2 * kz + 1) ^ 2) % 4 = 0 := by
      have : (2 * kx + 1) ^ 2 + (2 * ky + 1) ^ 2 + 4 * (2 * ky + 1) * (2 * kz + 1) +
          2 * (2 * kz + 1) ^ 2 =
          4 * (kx ^ 2 + kx + ky ^ 2 + ky + (2 * ky + 1) * (2 * kz + 1) +
            2 * kz ^ 2 + 2 * kz + 1) := by ring
      rw [this]
      exact Int.mul_emod_right 4 _
    rw [hsum] at h4
    omega

/-- Hypothesis 1 (PID square-up-to-unit factorization in `ℤ[u]`): for every `q ≥ 2` and `t` with
`t * (t + 1) = q * (q + 1) ^ 2`, `(q + 1) * u ^ 2 - q` factors as `e * γ ^ 2` for a unit
`e = e0 + e1 * u + e2 * u ^ 2 ∈ ℤ[u]ˣ` (norm `±1`) and `γ = a + b * u + c * u ^ 2 ∈ ℤ[u]`. -/
def H1 : Prop :=
  ∀ q t : ℕ, 2 ≤ q → t * (t + 1) = q * (q + 1) ^ 2 →
    ∃ e0 e1 e2 a b c : ℤ,
      (e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -
        e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = 1 ∨
       e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -
        e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = -1) ∧
      (-(q : ℤ) = e0 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2)) ∧
      (0 = e0 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +
        e1 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2)) ∧
      ((q : ℤ) + 1 = e0 * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e1 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +
        e2 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2))

/-- Hypothesis 2 (Dirichlet unit group modulo squares in `ℤ[u]`): every unit
`e0 + e1 * u + e2 * u ^ 2 ∈ ℤ[u]ˣ` (norm `±1`) is of the form `±s^2` or `±u * s^2` for some
`s = s0 + s1 * u + s2 * u ^ 2 ∈ ℤ[u]`. -/
def H2 : Prop :=
  ∀ e0 e1 e2 : ℤ,
    (e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -
      e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = 1 ∨
     e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -
      e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = -1) →
    ∃ s0 s1 s2 : ℤ,
      (e0 = s0 ^ 2 + 2 * s1 * s2 + s2 ^ 2 ∧
       e1 = 2 * s0 * s1 + 2 * s1 * s2 + 2 * s2 ^ 2 ∧
       e2 = 2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2) ∨
      (e0 = -(s0 ^ 2 + 2 * s1 * s2 + s2 ^ 2) ∧
       e1 = -(2 * s0 * s1 + 2 * s1 * s2 + 2 * s2 ^ 2) ∧
       e2 = -(2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2)) ∨
      (e0 = 2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2 ∧
       e1 = s0 ^ 2 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 3 * s2 ^ 2 ∧
       e2 = 2 * s0 * s1 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 4 * s2 ^ 2) ∨
      (e0 = -(2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2) ∧
       e1 = -(s0 ^ 2 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 3 * s2 ^ 2) ∧
       e2 = -(2 * s0 * s1 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 4 * s2 ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a381464_R2_H1_R1.H1 := by
  intro h1 h2 q t hq heq
  obtain ⟨e0, e1, e2, a, b, c, hnorm, heq1, heq2, heq3⟩ := h1 q t hq heq
  obtain ⟨s0, s1, s2, hs⟩ := h2 e0 e1 e2 hnorm
  obtain ⟨A, B, C, hcase⟩ := mul_unit_sq_eq e0 e1 e2 s0 s1 s2 a b c (q : ℤ) heq1 heq2 heq3 hs
  rcases hcase with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
  · exact no_sol_plus_one (by exact_mod_cast hq) hc1 hc2 hc3
  · exact no_sol_minus_one hc1 hc2 hc3
  · have heven : (1 : ℤ) = 2 * (A * B + 2 * A * C + B ^ 2 + 3 * B * C + 3 * C ^ 2) := by
      linear_combination hc1 + hc3
    omega
  · have heven : (1 : ℤ) = -(2 * (A * B + 2 * A * C + B ^ 2 + 3 * B * C + 3 * C ^ 2)) := by
      linear_combination hc1 + hc3
    omega

end OMA.R_oeis_a381464_R2_H1_R1_H1_R1
