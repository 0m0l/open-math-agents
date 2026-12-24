import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1

-- Reduction mo-181683.R1.H2.R1.H3.R1.H2.R1 of step mo-181683.R1.H2.R1.H3.R1.H2

/-!
# MathOverflow 181683, the nonminimal branch: a parity law and the cube split

The parent step is the nonminimal branch of the simultaneous least Pell solutions, a
binary quartic with right hand side `±h²`. Writing `y = c + h x` for the two factors of
`r`, the hypothesis is that `(x² + y²)(c² − x²) = h²(x⁴ + e)` has no solution in the
stated range, for `e = 1` and for `e = -1`.

The sign is split off first by a 2-adic law, and then the branch `e = 1` is rewritten in
coordinates in which the cube `h³` has been extracted. None of the 2-adic work uses the
size conditions.

* `quartic_form`: the branch equation is exactly the binary quartic
  `(x² + h x c + c²)² − 2 x² (x² + y²) = h² e`, homogeneous of degree four in `x` and `c`.
* Dividing the branch equation by `h²` gives `h k (x² + y²) = x⁴ + e`, hence both
  `h ∣ x⁴ + e` and `k ∣ x⁴ + e`, and with them `IsCoprime x h` and `IsCoprime x c` by
  explicit Bézout coefficients. For `e = 1` it also forces `17 ≤ h`: a fourth root of `-1`
  modulo `h` needs every odd prime factor of `h` to be `1 mod 8`, so no base below 17 can
  occur, and `4 ∤ h`.
* A 2-adic law: the sign is determined by the parity of `x`. The sign `1` forces `x`
  even and `h` odd, the sign `-1` forces `x` odd, and in both cases `c` is odd.
  Modulo 8 this kills `c` even for either sign, `x` even for the sign `-1`, and `x` odd
  together with `h` odd for the sign `1`. The one remaining case, sign `1` with `x` odd
  and `h ≡ 2 mod 4`, survives modulo 8 and dies modulo 16; with `4 ∤ h` nothing but `x`
  even is left.

For the sign `1` four further steps are taken, and together they are what `H1` records.

* `coprime_sub_add`: with `x` even, `c` odd and `x`, `c` coprime, the two factors `c − x`
  and `c + x` of `c² − x²` are coprime.
* `mod_eight_eq_one`: every odd divisor of `x⁴ + 1` is `1` mod `8`. Since `x` is even,
  `x⁴ + 1` is odd, so this applies to `h`, to `k` and to every factor of either.
* `ratio_lower`: `17 ≤ h` forces `4x < 3c`, pinning `c/x` into `(4/3, √2)`.
* `cube_split`: if `A B = h³ k` with `A` and `B` coprime, the cube distributes between
  them: `A = n³k₁`, `B = q³k₂` with `h = nq`, `k = k₁k₂` and `n`, `q` coprime. Nothing is
  assumed about `gcd h k`. Applied to `(c − x)(c + x) = h³ k`.
* `step_four`: assembling these, `x` and `c` disappear. With `P = n³k₁` and `Q = q³k₂`,
  so that `2x = Q − P` and `2c = Q + P`, the two inequalities of `H1` say exactly
  `3 + 2√2 < Q/P < 7`, and the two equations of the branch collapse into the single
  quartic equation of `H1`.

So `H1` is the branch `e = 1` in the variables `n, q, k₁, k₂`, and `H2` is the branch
`e = -1`, where `x` and `c` are both odd. Neither branch is settled here.

Builds on the reduction `mo-181683.R1.H2.R1.H3.R1`.
-/

namespace OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R1

/-- The branch equation in quartic form. With `y = c + h x` the left side of the parent
step, minus `h² x⁴`, is the binary quartic `(x² + h x c + c²)² − 2 x² (x² + y²)`.
A polynomial identity, with no hypothesis at all. -/
theorem quartic_form {R : Type*} [CommRing R] (h x c : R) :
    (x ^ 2 + h * x * c + c ^ 2) ^ 2 - 2 * x ^ 2 * (x ^ 2 + (c + h * x) ^ 2) =
      (x ^ 2 + (c + h * x) ^ 2) * (c ^ 2 - x ^ 2) - h ^ 2 * x ^ 4 := by
  ring

/-- `-1` is not a fourth power modulo a base with a prime factor below 17, nor modulo 4. -/
private theorem no_quartic (n : ℕ) (hn : ∀ z : ZMod n, z ^ 4 + 1 ≠ 0) (x : ℤ)
    (hd : (n : ℤ) ∣ x ^ 4 + 1) : False := by
  refine hn (x : ZMod n) ?_
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 4 + 1) n).mpr hd
  push_cast at h
  exact h

/-- In the branch of sign `1` the power of two in `h` is at most one. -/
private theorem not_four_dvd {h x : ℤ} (hd : h ∣ x ^ 4 + 1) : ¬ ((4 : ℤ) ∣ h) := fun h4 =>
  no_quartic 4 (by decide) x (by exact_mod_cast h4.trans hd)

/-- In the branch of sign `1` the modulus `h` has no prime factor below 17. -/
private theorem ge_seventeen {h x : ℤ} (h3 : 3 ≤ h) (hd : h ∣ x ^ 4 + 1) : 17 ≤ h := by
  by_contra hge
  have hlt : h < 17 := by omega
  interval_cases h
  · exact no_quartic 3 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 4 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 5 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 6 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 7 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 8 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 9 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 10 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 11 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 12 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 13 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 14 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 15 (by decide) x (by exact_mod_cast hd)
  · exact no_quartic 16 (by decide) x (by exact_mod_cast hd)

/-- Modulo 8: `x` odd with `c` even is impossible for either sign. -/
private theorem mod8_c_even : ∀ H A B : ZMod 8,
    (((2 * A + 1) ^ 2 + H * (2 * A + 1) * (2 * B) + (2 * B) ^ 2) ^ 2 -
        2 * (2 * A + 1) ^ 2 * ((2 * A + 1) ^ 2 + ((2 * B) + H * (2 * A + 1)) ^ 2) ≠ H ^ 2) ∧
    (((2 * A + 1) ^ 2 + H * (2 * A + 1) * (2 * B) + (2 * B) ^ 2) ^ 2 -
        2 * (2 * A + 1) ^ 2 * ((2 * A + 1) ^ 2 + ((2 * B) + H * (2 * A + 1)) ^ 2) ≠ -H ^ 2) := by
  decide

/-- Modulo 8: `x` even is impossible for the sign `-1`. -/
private theorem mod8_x_even : ∀ H A B : ZMod 8,
    ((2 * A) ^ 2 + H * (2 * A) * (2 * B + 1) + (2 * B + 1) ^ 2) ^ 2 -
      2 * (2 * A) ^ 2 * ((2 * A) ^ 2 + ((2 * B + 1) + H * (2 * A)) ^ 2) ≠ -H ^ 2 := by
  decide

/-- Modulo 8: `x`, `c` and `h` all odd is impossible for the sign `1`. -/
private theorem mod8_h_odd : ∀ T A B : ZMod 8,
    ((2 * A + 1) ^ 2 + (2 * T + 1) * (2 * A + 1) * (2 * B + 1) + (2 * B + 1) ^ 2) ^ 2 -
        2 * (2 * A + 1) ^ 2 *
          ((2 * A + 1) ^ 2 + ((2 * B + 1) + (2 * T + 1) * (2 * A + 1)) ^ 2) ≠
      (2 * T + 1) ^ 2 := by
  decide

-- The case the obstructions modulo 8 miss: the sign `1` with `x`, `c` odd and
-- `h ≡ 2 mod 4` survives modulo 8 and dies modulo 16.
set_option maxHeartbeats 1000000 in
private theorem mod16_h_two : ∀ U A B : ZMod 16,
    ((2 * A + 1) ^ 2 + (4 * U + 2) * (2 * A + 1) * (2 * B + 1) + (2 * B + 1) ^ 2) ^ 2 -
        2 * (2 * A + 1) ^ 2 *
          ((2 * A + 1) ^ 2 + ((2 * B + 1) + (4 * U + 2) * (2 * A + 1)) ^ 2) ≠
      (4 * U + 2) ^ 2 := by
  decide

/-- `c - x` and `c + x` are coprime when `x` is even, `c` is odd and `x`, `c` are coprime.
This is what lets the cube `h ^ 3` split between the two factors of `c ^ 2 - x ^ 2`. -/
private theorem coprime_sub_add {x c : ℤ} (hx : 2 ∣ x) (hc : ¬ (2 ∣ c)) (hxc : IsCoprime x c) :
    IsCoprime (c - x) (c + x) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ : ∃ b, c = 2 * b + 1 := by
    rcases Int.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact absurd ⟨r, by omega⟩ hc
    · exact ⟨r, hr⟩
  obtain ⟨u, v, huv⟩ := hxc
  exact ⟨1 - (b - a) * (v - u), -((b - a) * (u + v)),
    by linear_combination (-2 * (b - a)) * huv⟩

/-- Every odd divisor of `x ^ 4 + 1` is `1 mod 8`: modulo such a divisor both `-1` and `2`
are squares, with witnesses `x ^ 2` and `x - x ^ 3`. -/
private theorem mod_eight_eq_one : ∀ (n : ℕ), ¬ (2 ∣ n) → ∀ x : ℤ, (n : ℤ) ∣ x ^ 4 + 1 → n % 8 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hodd x hd
    rcases Nat.lt_or_ge n 2 with h1 | h1
    · interval_cases n
      · exact absurd (by norm_num : (2 : ℕ) ∣ 0) hodd
      · rfl
    -- n ≥ 2: peel off a prime factor
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hodd hpn
    have hdp : (p : ℤ) ∣ x ^ 4 + 1 := (Int.natCast_dvd_natCast.mpr hpn).trans hd
    have h0 : (x : ZMod p) ^ 4 + 1 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 4 + 1) p).mpr hdp
      push_cast at this
      exact this
    -- -1 is a square, so p is not 3 mod 4
    have hneg : ((x : ZMod p) ^ 2) ^ 2 = -1 := by linear_combination h0
    have h4 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hneg
    -- 2 is a square, so p is 1 or 7 mod 8
    have htwo : IsSquare (2 : ZMod p) := by
      refine ⟨(x : ZMod p) - (x : ZMod p) ^ 3, ?_⟩
      linear_combination (-(x : ZMod p) ^ 2 + 2) * h0
    have h8 : p % 8 = 1 ∨ p % 8 = 7 := (ZMod.exists_sq_eq_two_iff hp2).mp htwo
    have hp8 : p % 8 = 1 := by omega
    -- and the cofactor is smaller, odd, and still divides x ^ 4 + 1
    obtain ⟨m, rfl⟩ := hpn
    have hm0 : m ≠ 0 := by rintro rfl; simp at h1
    have hmlt : m < p * m := by
      have h2 : 1 < p := hp.one_lt
      have h3 : 0 < m := Nat.pos_of_ne_zero hm0
      nlinarith
    have hmodd : ¬ (2 ∣ m) := fun h => hodd (Dvd.dvd.mul_left h p)
    have hmd : (m : ℤ) ∣ x ^ 4 + 1 := (Int.natCast_dvd_natCast.mpr ⟨p, by ring⟩).trans hd
    have hm8 : m % 8 = 1 := ih m hmlt hmodd x hmd
    calc p * m % 8 = p % 8 * (m % 8) % 8 := by rw [Nat.mul_mod]
      _ = 1 := by rw [hp8, hm8]

/-- Step 2, the ratio window. The branch quartic is also
`c⁴ - x⁴ + h²x²(c² - 2x²) + 2hcx(c² - x²)`, and for `h ≥ 17` that forces `c/x > 4/3`:
together with `c² < 2x²` the ratio `(c+x)/(c-x)` is pinned near `3 + 2√2`. -/
private theorem ratio_lower {h x c : ℤ} (hh : 17 ≤ h) (hx : 0 < x) (hxc : x < c)
    (hc2 : c ^ 2 < 2 * x ^ 2)
    (heq : (x ^ 2 + h * x * c + c ^ 2) ^ 2 - 2 * x ^ 2 * (x ^ 2 + (c + h * x) ^ 2) = h ^ 2) :
    4 * x < 3 * c := by
  by_contra hcon
  have hb : 3 * c ≤ 4 * x := by omega
  have hc0 : 0 < c := lt_trans hx hxc
  have hh0 : (0 : ℤ) < h := by omega
  have key : h ^ 2 * x ^ 2 * (2 * x ^ 2 - c ^ 2) =
      c ^ 4 - x ^ 4 + 2 * h * c * x * (c ^ 2 - x ^ 2) - h ^ 2 := by linear_combination -heq
  have hd0 : 0 < c ^ 2 - x ^ 2 := by nlinarith
  have e1 : 0 ≤ 16 * x ^ 2 - 9 * c ^ 2 := by nlinarith
  have e2 : 81 * c ^ 4 ≤ 256 * x ^ 4 := by nlinarith
  have e3 : 9 * (c ^ 2 - x ^ 2) ≤ 7 * x ^ 2 := by nlinarith
  have e4 : 54 * (h * c * x * (c ^ 2 - x ^ 2)) ≤ 56 * (h * x ^ 4) := by
    have s1 : 0 ≤ 4 * x - 3 * c := by omega
    have s2 : 0 ≤ 7 * x ^ 2 - 9 * (c ^ 2 - x ^ 2) := by omega
    nlinarith [mul_pos hh0 hx, mul_pos hx hc0, mul_nonneg s1 s2,
      mul_nonneg (mul_nonneg hh0.le hx.le) s1, mul_nonneg (mul_nonneg hh0.le hx.le) s2,
      mul_nonneg (mul_nonneg (mul_nonneg hh0.le hx.le) hx.le) s1,
      mul_nonneg (mul_nonneg (mul_nonneg hh0.le hx.le) hx.le) s2]
  -- 81 * LHS >= 18 h^2 x^4 while 81 * RHS <= (256 + 168h) x^4 - 81 h^2
  have hx4 : 0 < x ^ 4 := by positivity
  nlinarith [key, e1, e2, e4, hx4, mul_pos (mul_pos hh0 hh0) hx4,
    mul_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg x)) e1]

/-- Step 3, the cube split. If `A * B = h ^ 3 * k` with `A` and `B` coprime, then the cube
distributes between the two factors: `h = n * q` with `n`, `q` coprime, `k = k₁ * k₂`,
`A = n ^ 3 * k₁` and `B = q ^ 3 * k₂`. Nothing is assumed about `gcd h k`. -/
private theorem cube_split : ∀ h : ℕ, 0 < h → ∀ A B k : ℕ, 0 < A → 0 < B → Nat.Coprime A B →
    A * B = h ^ 3 * k →
    ∃ n q k₁ k₂ : ℕ, h = n * q ∧ k = k₁ * k₂ ∧ A = n ^ 3 * k₁ ∧ B = q ^ 3 * k₂ ∧
      Nat.Coprime n q := by
  intro h
  induction h using Nat.recOnPrimePow with
  | zero => intro h0; exact absurd h0 (lt_irrefl 0)
  | one =>
    intro _ A B k _ _ _ hprod
    exact ⟨1, 1, A, B, by norm_num, by simpa using hprod.symm, by ring, by ring, by norm_num⟩
  | prime_pow_mul a p m hp hpa hm ih =>
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact hpa (dvd_zero p))
    -- the construction, written once, for whichever side p divides
    have step : ∀ A B k : ℕ, 0 < A → 0 < B → Nat.Coprime A B →
        A * B = (p ^ m * a) ^ 3 * k → p ∣ A →
        ∃ n q k₁ k₂ : ℕ, p ^ m * a = n * q ∧ k = k₁ * k₂ ∧ A = n ^ 3 * k₁ ∧
          B = q ^ 3 * k₂ ∧ Nat.Coprime n q := by
      intro A B k hA hB hcop hprod hpA
      have hpB : ¬ p ∣ B := by
        intro hpB
        have hg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
        rw [hcop] at hg
        exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
      have hcopB : Nat.Coprime (p ^ (3 * m)) B :=
        Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpB)
      have hdvd : p ^ (3 * m) ∣ A := by
        refine hcopB.dvd_of_dvd_mul_right ?_
        rw [hprod]
        exact ⟨a ^ 3 * k, by ring⟩
      obtain ⟨A', hA'⟩ := hdvd
      have hpe0 : (0 : ℕ) < p ^ (3 * m) := pow_pos hp.pos _
      have hA'0 : 0 < A' := by
        rcases Nat.eq_zero_or_pos A' with rfl | hpos
        · rw [hA'] at hA; simp at hA
        · exact hpos
      have hprod' : A' * B = a ^ 3 * k := by
        refine Nat.eq_of_mul_eq_mul_left hpe0 ?_
        calc p ^ (3 * m) * (A' * B) = A * B := by rw [hA']; ring
          _ = (p ^ m * a) ^ 3 * k := hprod
          _ = p ^ (3 * m) * (a ^ 3 * k) := by ring
      have hcop' : Nat.Coprime A' B :=
        Nat.Coprime.coprime_dvd_left ⟨p ^ (3 * m), by rw [hA']; ring⟩ hcop
      obtain ⟨n', q', k₁, k₂, e1, e2, e3, e4, e5⟩ := ih ha0 A' B k hA'0 hB hcop' hprod'
      refine ⟨p ^ m * n', q', k₁, k₂, by rw [e1]; ring, e2, by rw [hA', e3]; ring, e4, ?_⟩
      have hq'a : q' ∣ a := ⟨n', by rw [e1]; ring⟩
      have hpq' : ¬ p ∣ q' := fun hd => hpa (hd.trans hq'a)
      exact Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpq')) e5
    intro _ A B k hA hB hcop hprod
    have hpx : p ∣ p ^ m * a := Dvd.dvd.mul_right (dvd_pow_self p hm.ne') a
    have hpAB : p ∣ A * B := by
      rw [hprod]
      exact Dvd.dvd.mul_right (hpx.trans (dvd_pow_self _ (by norm_num : (3 : ℕ) ≠ 0))) k
    rcases (Nat.Prime.dvd_mul hp).mp hpAB with hpA | hpB
    · exact step A B k hA hB hcop hprod hpA
    · obtain ⟨n', q', k₁, k₂, e1, e2, e3, e4, e5⟩ :=
        step B A k hB hA hcop.symm (by rw [Nat.mul_comm]; exact hprod) hpB
      exact ⟨q', n', k₂, k₁, by rw [e1]; ring, by rw [e2]; ring, e4, e3, e5.symm⟩

/-- Step 3 in the coordinates of the branch: with `c - x` and `c + x` coprime (Step 1) and
`(c - x)(c + x) = h ^ 3 * k`, the cube splits as `c - x = n ^ 3 * k₁`, `c + x = q ^ 3 * k₂`
with `h = n * q` and `k = k₁ * k₂`, all factors positive and `n`, `q` coprime. -/
private theorem cube_split_int {h k x c : ℤ} (hh : 0 < h) (hk : 0 < k) (hx : 0 < x) (hxc : x < c)
    (hcop : IsCoprime (c - x) (c + x)) (hprod : (c - x) * (c + x) = h ^ 3 * k) :
    ∃ n q k₁ k₂ : ℤ, 0 < n ∧ 0 < q ∧ 0 < k₁ ∧ 0 < k₂ ∧ h = n * q ∧ k = k₁ * k₂ ∧
      c - x = n ^ 3 * k₁ ∧ c + x = q ^ 3 * k₂ ∧ IsCoprime n q := by
  have hA : 0 < c - x := by omega
  have hB : 0 < c + x := by omega
  obtain ⟨A, hAeq⟩ : ∃ A : ℕ, c - x = (A : ℤ) := ⟨(c - x).toNat, (Int.toNat_of_nonneg hA.le).symm⟩
  obtain ⟨B, hBeq⟩ : ∃ B : ℕ, c + x = (B : ℤ) := ⟨(c + x).toNat, (Int.toNat_of_nonneg hB.le).symm⟩
  obtain ⟨H, hHeq⟩ : ∃ H : ℕ, h = (H : ℤ) := ⟨h.toNat, (Int.toNat_of_nonneg hh.le).symm⟩
  obtain ⟨K, hKeq⟩ : ∃ K : ℕ, k = (K : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
  rw [hAeq] at hA; rw [hBeq] at hB; rw [hHeq] at hh
  have hA0 : 0 < A := by exact_mod_cast hA
  have hB0 : 0 < B := by exact_mod_cast hB
  have hH0 : 0 < H := by exact_mod_cast hh
  have hcopN : Nat.Coprime A B := by
    rw [hAeq, hBeq] at hcop
    exact Nat.isCoprime_iff_coprime.mp hcop
  have hprodN : A * B = H ^ 3 * K := by
    have hc : ((A * B : ℕ) : ℤ) = ((H ^ 3 * K : ℕ) : ℤ) := by
      push_cast
      rw [← hAeq, ← hBeq, ← hHeq, ← hKeq]
      exact hprod
    exact_mod_cast hc
  obtain ⟨n, q, k₁, k₂, e1, e2, e3, e4, e5⟩ := cube_split H hH0 A B K hA0 hB0 hcopN hprodN
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [e1] at hH0; simp at hH0)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; rw [e1] at hH0; simp at hH0)
  have hk10 : 0 < k₁ := Nat.pos_of_ne_zero (by rintro rfl; rw [e3] at hA0; simp at hA0)
  have hk20 : 0 < k₂ := Nat.pos_of_ne_zero (by rintro rfl; rw [e4] at hB0; simp at hB0)
  refine ⟨(n : ℤ), (q : ℤ), (k₁ : ℤ), (k₂ : ℤ), by exact_mod_cast hn0, by exact_mod_cast hq0,
    by exact_mod_cast hk10, by exact_mod_cast hk20, ?_, ?_, ?_, ?_,
    Nat.isCoprime_iff_coprime.mpr e5⟩
  · rw [hHeq]; exact_mod_cast e1
  · rw [hKeq]; exact_mod_cast e2
  · rw [hAeq]; exact_mod_cast e3
  · rw [hBeq]; exact_mod_cast e4

/-- Step 4a. Integer form of `mod_eight_eq_one`: every positive odd divisor of `x ^ 4 + 1`
is `1` mod `8`. -/
private theorem mod_eight_of_dvd {d x : ℤ} (hd : 0 < d) (hodd : ¬ (2 ∣ d)) (hdvd : d ∣ x ^ 4 + 1) :
    d % 8 = 1 := by
  obtain ⟨D, rfl⟩ : ∃ D : ℕ, d = (D : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hDodd : ¬ (2 ∣ D) := by
    rintro ⟨t, rfl⟩
    exact hodd ⟨(t : ℤ), by push_cast; ring⟩
  have h8 := mod_eight_eq_one D hDodd x hdvd
  omega

/-- A divisor of `x ^ 4 + 1` is odd when `x` is even. -/
private theorem odd_of_dvd {d x a : ℤ} (hx : x = 2 * a) (hdvd : d ∣ x ^ 4 + 1) :
    ¬ (2 ∣ d) := by
  rintro ⟨e, rfl⟩
  obtain ⟨t, ht⟩ := hdvd
  rw [hx] at ht
  have h2 : (2 : ℤ) ∣ 1 := ⟨e * t - 8 * a ^ 4, by linear_combination ht⟩
  norm_num at h2

/-- Step 4b. The master equation. Substituting `2x = Q - P`, `2c = Q + P`, `h = nq` and
`k = k₁k₂` into `hk(x² + (c+hx)²) = x⁴ + 1` turns it into a single polynomial equation
in `n, q, k₁, k₂` alone, where `P = n³k₁` and `Q = q³k₂`. -/
private theorem master_identity {h k x c n q k₁ k₂ : ℤ} (e1 : h = n * q) (e2 : k = k₁ * k₂)
    (h2x : 2 * x = q ^ 3 * k₂ - n ^ 3 * k₁) (h2c : 2 * c = q ^ 3 * k₂ + n ^ 3 * k₁)
    (hkey : h * k * (x ^ 2 + (c + h * x) ^ 2) = x ^ 4 + 1) :
    4 * (n * q) * (k₁ * k₂) *
        ((q ^ 3 * k₂ - n ^ 3 * k₁) ^ 2 +
          ((q ^ 3 * k₂ + n ^ 3 * k₁) + n * q * (q ^ 3 * k₂ - n ^ 3 * k₁)) ^ 2)
      = (q ^ 3 * k₂ - n ^ 3 * k₁) ^ 4 + 16 := by
  rw [← h2x, ← h2c, ← e1, ← e2]
  linear_combination 16 * hkey

/-- The branch of sign `1`, transported into the cube coordinates. Writing `P = n³k₁` and
`Q = q³k₂`, so that `2x = Q - P` and `2c = Q + P`, every datum of the branch becomes a
statement about `n, q, k₁, k₂` alone: all four are `1` mod `8`, the ratio `Q/P` is pinned
into `(3 + 2√2, 7)` by the last two inequalities, `h = nq` and `k = k₁k₂` carry the two
size conditions, and the two equations of the branch collapse into one. -/
private theorem step_four {h k x c : ℤ} (hh : 17 ≤ h) (hxe : 2 ∣ x)
    (hco : ¬ (2 ∣ c)) (hx : 0 < x) (hxc : x < c) (hc2 : c ^ 2 < 2 * x ^ 2) (hk : 0 < k)
    (hk17 : h < 17 * k) (hcube : c ^ 2 - x ^ 2 = h ^ 3 * k) (hxcop : IsCoprime x c)
    (hkey : h * k * (x ^ 2 + (c + h * x) ^ 2) = x ^ 4 + 1) :
    ∃ n q k₁ k₂ : ℤ, 0 < n ∧ 0 < q ∧ 0 < k₁ ∧ 0 < k₂ ∧ IsCoprime n q ∧
      n % 8 = 1 ∧ q % 8 = 1 ∧ k₁ % 8 = 1 ∧ k₂ % 8 = 1 ∧
      17 ≤ n * q ∧ n * q < 17 * (k₁ * k₂) ∧
      q ^ 3 * k₂ < 7 * (n ^ 3 * k₁) ∧
      6 * (n ^ 3 * k₁) * (q ^ 3 * k₂) < (n ^ 3 * k₁) ^ 2 + (q ^ 3 * k₂) ^ 2 ∧
      4 * (n * q) * (k₁ * k₂) *
          ((q ^ 3 * k₂ - n ^ 3 * k₁) ^ 2 +
            ((q ^ 3 * k₂ + n ^ 3 * k₁) + n * q * (q ^ 3 * k₂ - n ^ 3 * k₁)) ^ 2)
        = (q ^ 3 * k₂ - n ^ 3 * k₁) ^ 4 + 16 := by
  have hh0 : (0 : ℤ) < h := by omega
  obtain ⟨a, ha⟩ := hxe
  have hcop : IsCoprime (c - x) (c + x) := coprime_sub_add ⟨a, ha⟩ hco hxcop
  have hprod : (c - x) * (c + x) = h ^ 3 * k := by linear_combination hcube
  obtain ⟨n, q, k₁, k₂, hn, hq, hk1, hk2, e1, e2, e3, e4, e5⟩ :=
    cube_split_int hh0 hk hx hxc hcop hprod
  -- the four factors all divide x ^ 4 + 1, hence are odd, hence are 1 mod 8
  have hhd : h ∣ x ^ 4 + 1 := ⟨k * (x ^ 2 + (c + h * x) ^ 2), by linear_combination -hkey⟩
  have hkd : k ∣ x ^ 4 + 1 := ⟨h * (x ^ 2 + (c + h * x) ^ 2), by linear_combination -hkey⟩
  have hnd : n ∣ x ^ 4 + 1 := dvd_trans ⟨q, e1⟩ hhd
  have hqd : q ∣ x ^ 4 + 1 := dvd_trans ⟨n, by linear_combination e1⟩ hhd
  have hk1d : k₁ ∣ x ^ 4 + 1 := dvd_trans ⟨k₂, e2⟩ hkd
  have hk2d : k₂ ∣ x ^ 4 + 1 := dvd_trans ⟨k₁, by linear_combination e2⟩ hkd
  have h8n : n % 8 = 1 := mod_eight_of_dvd hn (odd_of_dvd ha hnd) hnd
  have h8q : q % 8 = 1 := mod_eight_of_dvd hq (odd_of_dvd ha hqd) hqd
  have h8k1 : k₁ % 8 = 1 := mod_eight_of_dvd hk1 (odd_of_dvd ha hk1d) hk1d
  have h8k2 : k₂ % 8 = 1 := mod_eight_of_dvd hk2 (odd_of_dvd ha hk2d) hk2d
  -- the quartic form of the branch equation, for Step 2
  have heq : (x ^ 2 + h * x * c + c ^ 2) ^ 2 - 2 * x ^ 2 * (x ^ 2 + (c + h * x) ^ 2) = h ^ 2 := by
    linear_combination (x ^ 2 + (c + h * x) ^ 2) * hcube + h ^ 2 * hkey
  have hratio : 4 * x < 3 * c := ratio_lower hh hx hxc hc2 heq
  have h2x : 2 * x = q ^ 3 * k₂ - n ^ 3 * k₁ := by linear_combination e4 - e3
  have h2c : 2 * c = q ^ 3 * k₂ + n ^ 3 * k₁ := by linear_combination e4 + e3
  refine ⟨n, q, k₁, k₂, hn, hq, hk1, hk2, e5, h8n, h8q, h8k1, h8k2, ?_, ?_, ?_, ?_,
    master_identity e1 e2 h2x h2c hkey⟩
  · rw [← e1]; exact hh
  · rw [← e1, ← e2]; exact hk17
  · linarith [e3, e4, hratio]
  · rw [← e3, ← e4]; nlinarith [hc2]

/-- The branch of sign `1`, in the cube coordinates. The original variables `x` and `c`
are gone: `2x = q³k₂ - n³k₁` and `2c = q³k₂ + n³k₁`, with `h = nq` and `k = k₁k₂`. All four
factors are `1` mod `8`, the ratio `q³k₂ / n³k₁` lies strictly between `3 + 2√2` and `7`,
and the whole branch is the single quartic equation below. -/
def H1 : Prop := ∀ n q k₁ k₂ : ℤ, 0 < n → 0 < q → 0 < k₁ → 0 < k₂ → IsCoprime n q →
    n % 8 = 1 → q % 8 = 1 → k₁ % 8 = 1 → k₂ % 8 = 1 →
    17 ≤ n * q → n * q < 17 * (k₁ * k₂) →
    q ^ 3 * k₂ < 7 * (n ^ 3 * k₁) →
    6 * (n ^ 3 * k₁) * (q ^ 3 * k₂) < (n ^ 3 * k₁) ^ 2 + (q ^ 3 * k₂) ^ 2 →
    4 * (n * q) * (k₁ * k₂) *
        ((q ^ 3 * k₂ - n ^ 3 * k₁) ^ 2 +
          ((q ^ 3 * k₂ + n ^ 3 * k₁) + n * q * (q ^ 3 * k₂ - n ^ 3 * k₁)) ^ 2)
      ≠ (q ^ 3 * k₂ - n ^ 3 * k₁) ^ 4 + 16

/-- The branch of sign `-1`. The quotient `k` of the cube is explicit, both `x` and `c`
are odd, and `x` is coprime to both `c` and `h`. -/
def H2 : Prop := ∀ h x c k : ℤ, 3 ≤ h → ¬ (2 ∣ x) → ¬ (2 ∣ c) →
    0 < x → x < c → c ^ 2 < 2 * x ^ 2 → 0 < k → h < 17 * k → c ^ 2 - x ^ 2 = h ^ 3 * k →
    IsCoprime x c → IsCoprime x h → h ∣ x ^ 4 - 1 →
    (x ^ 2 + h * x * c + c ^ 2) ^ 2 - 2 * x ^ 2 * (x ^ 2 + (c + h * x) ^ 2) ≠ -h ^ 2

theorem main : H1 → H2 → OMA.R_mo_181683_R1_H2_R1_H3_R1.H2 := by
  intro hA hB h x c e h3 hx0 hxc hc2 hdvd hbig he heq
  obtain ⟨k, hk⟩ := hdvd
  have hh0 : (0 : ℤ) < h := by linarith
  have hgt : 0 < c ^ 2 - x ^ 2 := by nlinarith
  have hcube : (0 : ℤ) < h ^ 3 := by positivity
  -- the quotient of the cube is positive
  have hk0 : 0 < k := by
    by_contra hp
    have hle : k ≤ 0 := by omega
    rw [hk] at hgt
    nlinarith [hcube]
  -- the size condition, in terms of that quotient
  have h17k : h < 17 * k := by
    rw [hk] at hbig
    have e1 : h ^ 3 * h < h ^ 3 * (17 * k) := by
      have r1 : h ^ 3 * h = h ^ 4 := by ring
      have r2 : h ^ 3 * (17 * k) = 17 * (h ^ 3 * k) := by ring
      rw [r1, r2]; exact hbig
    exact lt_of_mul_lt_mul_left e1 hcube.le
  -- divide the branch equation by h²
  have hdiv : h * k * (x ^ 2 + (c + h * x) ^ 2) = x ^ 4 + e := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hh0.ne') ?_
    rw [← heq, hk]; ring
  have hhd : h ∣ x ^ 4 + e :=
    ⟨k * (x ^ 2 + (c + h * x) ^ 2), by linear_combination -hdiv⟩
  -- the branch equation in quartic form
  have hthue : (x ^ 2 + h * x * c + c ^ 2) ^ 2 - 2 * x ^ 2 * (x ^ 2 + (c + h * x) ^ 2) =
      h ^ 2 * e := by
    rw [quartic_form, heq]; ring
  -- x and c are not both even
  have hnb : ¬ (2 ∣ x ∧ 2 ∣ c) := by
    rintro ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
    have h2e : (2 : ℤ) ∣ e :=
      ⟨h * k * (2 * p ^ 2 + 2 * (q + h * p) ^ 2) - 8 * p ^ 4, by linear_combination -hdiv⟩
    rcases he with rfl | rfl <;> omega
  -- c is odd, for either sign
  have hcodd : ¬ (2 ∣ c) := by
    intro hcd
    have hxo : ¬ (2 ∣ x) := fun hxd => hnb ⟨hxd, hcd⟩
    obtain ⟨b, rfl⟩ := hcd
    obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := by
      rcases Int.even_or_odd x with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact absurd ⟨r, by omega⟩ hxo
      · exact ⟨r, hr⟩
    have hc8 := congrArg (fun z : ℤ => (z : ZMod 8)) hthue
    push_cast at hc8
    rcases he with rfl | rfl
    · exact (mod8_c_even (h : ZMod 8) (a : ZMod 8) (b : ZMod 8)).1
        (by linear_combination hc8)
    · exact (mod8_c_even (h : ZMod 8) (a : ZMod 8) (b : ZMod 8)).2
        (by linear_combination hc8)
  obtain ⟨b, rfl⟩ : ∃ b, c = 2 * b + 1 := by
    rcases Int.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact absurd ⟨r, by omega⟩ hcodd
    · exact ⟨r, hr⟩
  rcases he with rfl | rfl
  · -- the sign is 1: h is odd and at least 17, and x is even
    have hd1 : h ∣ x ^ 4 + 1 := hhd
    have h4 : ¬ ((4 : ℤ) ∣ h) := not_four_dvd hd1
    have hxeven : (2 : ℤ) ∣ x := by
      by_contra hxo
      obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := by
        rcases Int.even_or_odd x with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact absurd ⟨r, by omega⟩ hxo
        · exact ⟨r, hr⟩
      rcases Int.even_or_odd h with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · -- h is even, so h ≡ 2 mod 4: this dies modulo 16
        obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := by
          rcases Int.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact absurd ⟨r, by omega⟩ h4
          · exact ⟨r, hr⟩
        have hc16 := congrArg (fun z : ℤ => (z : ZMod 16)) hthue
        push_cast at hc16
        exact mod16_h_two (u : ZMod 16) (a : ZMod 16) (b : ZMod 16)
          (by linear_combination hc16)
      · -- h is odd: this dies modulo 8
        have hc8 := congrArg (fun z : ℤ => (z : ZMod 8)) hthue
        push_cast at hc8
        exact mod8_h_odd (t : ZMod 8) (a : ZMod 8) (b : ZMod 8) (by linear_combination hc8)
    have hxcop : IsCoprime x (2 * b + 1) :=
      ⟨h * k * x * (1 + h ^ 2) + 2 * h ^ 2 * k * (2 * b + 1) - x ^ 3,
        h * k * (2 * b + 1), by linear_combination hdiv⟩
    obtain ⟨n, q, k₁, k₂, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ :=
      step_four (ge_seventeen h3 hd1) hxeven hcodd hx0 hxc hc2 hk0 h17k hk hxcop hdiv
    exact hA n q k₁ k₂ p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  · -- the sign is -1: x is odd
    have hd1 : h ∣ x ^ 4 - 1 := by
      have r : x ^ 4 + -1 = x ^ 4 - 1 := by ring
      rwa [r] at hhd
    have hxodd : ¬ ((2 : ℤ) ∣ x) := by
      intro hxd
      obtain ⟨a, rfl⟩ := hxd
      have hc8 := congrArg (fun z : ℤ => (z : ZMod 8)) hthue
      push_cast at hc8
      exact mod8_x_even (h : ZMod 8) (a : ZMod 8) (b : ZMod 8) (by linear_combination hc8)
    refine hB h x (2 * b + 1) k h3 hxodd hcodd hx0 hxc hc2 hk0 h17k hk ?_ ?_ hd1
      (by linear_combination hthue)
    · exact ⟨-(h * k * x * (1 + h ^ 2) + 2 * h ^ 2 * k * (2 * b + 1) - x ^ 3),
        -(h * k * (2 * b + 1)), by linear_combination -hdiv⟩
    · exact ⟨x ^ 3, -(k * (x ^ 2 + ((2 * b + 1) + h * x) ^ 2)), by linear_combination -hdiv⟩

end OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R1
