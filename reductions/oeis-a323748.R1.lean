import OMAStatements.S_oeis_a323748
import Mathlib

-- Reduction oeis-a323748.R1 of A323748: prime powers among the Zsigmondy numbers Zs(k, n, 1).
-- Credit: @7fff-zip

/-!
# Zsigmondy numbers that are prime powers: the columns `3, 4, 6` and `2^a 3^b`

`T n k` (from the statement) is the greatest divisor of `n^k - 1` coprime to every `n^m - 1`,
`1 ≤ m < k`. The conjecture says that a value `T n k = p^e` with `k ≥ 3`, `p` prime and `e ≥ 2`
(squares in columns `3, 4, 6` excepted) only occurs at `(3,5)`, `(18,3)`, `(19,6)`, `(239,4)`.

What this file proves without any hypothesis:
1. `T_eq`: a characterization of `T n k` through its two defining properties (a divisor `D` of
   `n^k - 1`, coprime to every `n^m - 1`, that every such divisor divides).
2. The closed forms of the columns, from the definition (`Nat.findGreatest`):
   * `T(n,3) = n^2 + n + 1`, divided by `3` when `n ≡ 1 (mod 3)` (`T_three_a`, `T_three_b`);
   * `T(n,4) = n^2 + 1`, divided by `2` when `n` is odd (`T_four_a`, `T_four_b`);
   * for every `k = 6 s` all of whose proper divisors divide `k/2` or `k/3` (that is,
     `k = 2^a 3^b`, `a, b ≥ 1`), with `x = n^s`: `T(n, k) = x^2 - x + 1`, divided by `3` when
     `x ≡ 2 (mod 3)` (`T_six`; it uses `gcd(n^a - 1, n^b - 1) = n^gcd(a,b) - 1`).
3. The columns `k = 2^a 3^b` with `a ≥ 2`, `b ≥ 1` (`12, 24, 36, 48, 72, ...`, infinitely many)
   contain no prime power with exponent `≥ 2` at all, given only the first half of `H3`
   (`no_power_family`: there `x` is a perfect square, so `x ≢ 2 (mod 3)`, `x ≠ 19`, and
   exponent `2` is impossible since `(x-1)^2 < x^2 - x + 1 < x^2`).
4. `main`: from the classical equations below, the columns `3, 4, 6` produce exactly the three
   exceptions `(18,3)` (`18^2+18+1 = 7^3`), `(239,4)` (`(239^2+1)/2 = 13^4`) and `(19,6)`
   (`19^2-19+1 = 7^3`); the remaining columns go to the residual `H4`.

Hypotheses (none mentions `T` except the residual):
* `H1` (Lebesgue 1850): `x^2 + 1 = y^m`, `m ≥ 2`, forces `x = 0`. Used for `k = 4`, `n` even.
* `H2` (Størmer 1899 for odd exponents, Ljunggren 1942 for exponent 4; see e.g. Lemma 2.1 of
  arXiv:2610.20930): `x^2 + 1 = 2 y^m`, `m ≥ 3`, forces `x ∈ {1, 239}`. Used for `k = 4`, `n` odd.
* `H3` (Nagell 1921, Des équations indéterminées x^2+x+1 = y^n et x^2+x+1 = 3y^n, Norsk Mat.
  Forenings Skrifter I 2, review JFM 48.0138.01: the first equation has only `y = 1` unless `n`
  is a power of `3`, the second has only `y = 1` for every `n > 2`; the exponent `3` is the case
  `3 ∣ n` of the Nagell-Ljunggren equation, Ljunggren 1943, only `18^2 + 18 + 1 = 7^3`): for
  `m ≥ 3`, `x^2 + x + 1 = y^m` forces `x ∈ {0, 18}` and `x^2 + x + 1 = 3 y^m` forces `x = 1`.
  Used for `k = 3`, `k = 6` and the family `2^a 3^b`.
* `H4` (open): the conjecture for the remaining columns `k ∉ {3, 4, 6}`, `k ≠ 2^a 3^b`
  (`a ≥ 2`, `b ≥ 1`); the only exception left there is `T(3,5) = 11^2`. For prime `k` it
  contains the Nagell-Ljunggren equation `(x^k - 1)/(x - 1) = y^q`, which is open. It also
  still contains the columns `2^a` (`a ≥ 3`), `3^b` and `2 * 3^b` (`b ≥ 2`): the closed forms
  above and `H1`-`H3` settle them except for exponent `2` in one residue class
  (`x^4 + 1 = 2 p^2`, resp. `(x^2 + x + 1)/3 = p^2` with `x` a cube), which needs another curve.
-/

namespace OMA.R_oeis_a323748_R1

open OMA.S_oeis_a323748

theorem T_eq {n k D : ℕ} (hpos : 0 < n ^ k - 1) (hD : D ∣ n ^ k - 1)
    (hcop : ∀ m ∈ Finset.Ico 1 k, Nat.Coprime D (n ^ m - 1))
    (hmax : ∀ d, d ∣ n ^ k - 1 → (∀ m ∈ Finset.Ico 1 k, Nat.Coprime d (n ^ m - 1)) → d ∣ D) :
    T n k = D := by
  unfold T
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; rw [zero_dvd_iff] at hD; omega
    · exact h
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.le_of_dvd hpos hD, fun _ => ⟨hD, hcop⟩, ?_⟩
  rintro d hd hdle ⟨h1, h2⟩
  have := Nat.le_of_dvd hDpos (hmax d h1 h2)
  omega

theorem cast_pow_sub_one (n m : ℕ) (hn : 1 ≤ n) : ((n ^ m - 1 : ℕ) : ℤ) = (n : ℤ) ^ m - 1 := by
  have : 1 ≤ n ^ m := Nat.one_le_pow _ _ hn
  push_cast [Nat.cast_sub this]
  ring

/-- Coprimality to `n ^ m - 1`, checked over the integers. -/
theorem cop_of_int {D n m : ℕ} (hn : 1 ≤ n) (h : IsCoprime (D : ℤ) ((n : ℤ) ^ m - 1)) :
    Nat.Coprime D (n ^ m - 1) := by
  rw [← Nat.isCoprime_iff_coprime, cast_pow_sub_one n m hn]
  exact h

theorem isCoprime_of_eq {a b c q : ℤ} (h : IsCoprime c b) (ha : a = c + b * q) :
    IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, v - u * q, by rw [ha]; linear_combination huv⟩

theorem isCoprime_three {z : ℤ} (h : ¬ (3 : ℤ) ∣ z) : IsCoprime (3 : ℤ) z :=
  (Int.prime_three.coprime_iff_not_dvd).mpr h

theorem isCoprime_two {z : ℤ} (h : ¬ (2 : ℤ) ∣ z) : IsCoprime (2 : ℤ) z :=
  (Int.prime_two.coprime_iff_not_dvd).mpr h

/-! ## Column `k = 3` -/

theorem T_three_a (n : ℕ) (hn : 2 ≤ n) (h3 : n % 3 ≠ 1) : T n 3 = n ^ 2 + n + 1 := by
  have hfac : n ^ 3 - 1 = (n - 1) * (n ^ 2 + n + 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (t + 1) ^ 3 = t * ((t + 1) ^ 2 + (t + 1) + 1) + 1 := by ring
    omega
  have hZ : ¬ (3 : ℤ) ∣ (n : ℤ) - 1 := by
    intro h
    have : (3 : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega)]; simpa using h
    have := Int.natCast_dvd_natCast.mp this
    omega
  have c1 : IsCoprime ((n ^ 2 + n + 1 : ℕ) : ℤ) ((n : ℤ) - 1) :=
    isCoprime_of_eq (isCoprime_three hZ) (q := (n : ℤ) + 2) (by push_cast; ring)
  have c2 : IsCoprime ((n ^ 2 + n + 1 : ℕ) : ℤ) ((n : ℤ) + 1) :=
    ⟨1, -(n : ℤ), by push_cast; ring⟩
  apply T_eq
  · have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  · rw [hfac]; exact dvd_mul_left _ _
  · intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    apply cop_of_int (by omega)
    interval_cases m
    · simpa using c1
    · have : (n : ℤ) ^ 2 - 1 = ((n : ℤ) - 1) * ((n : ℤ) + 1) := by ring
      rw [this]; exact c1.mul_right c2
  · intro d hd hc
    rw [hfac] at hd
    have h1 : Nat.Coprime d (n ^ 1 - 1) := hc 1 (by simp)
    rw [pow_one] at h1
    exact h1.dvd_of_dvd_mul_left hd

theorem T_three_b (n : ℕ) (hn : 2 ≤ n) (h3 : n % 3 = 1) : 3 * T n 3 = n ^ 2 + n + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 3 * t + 1 := ⟨n / 3, by omega⟩
  have ht : 1 ≤ t := by omega
  have hD : (3 * t + 1) ^ 2 + (3 * t + 1) + 1 = 3 * (3 * t ^ 2 + 3 * t + 1) := by ring
  rw [hD]
  congr 1
  have hfac : (3 * t + 1) ^ 3 - 1 = (3 * t) * (3 * (3 * t ^ 2 + 3 * t + 1)) := by
    have : (3 * t + 1) ^ 3 = (3 * t) * (3 * (3 * t ^ 2 + 3 * t + 1)) + 1 := by ring
    omega
  have c1 : IsCoprime ((3 * t ^ 2 + 3 * t + 1 : ℕ) : ℤ) (((3 * t + 1 : ℕ) : ℤ) - 1) :=
    ⟨1, -((t : ℤ) + 1), by push_cast; ring⟩
  have c2 : IsCoprime ((3 * t ^ 2 + 3 * t + 1 : ℕ) : ℤ) (((3 * t + 1 : ℕ) : ℤ) + 1) :=
    ⟨3, -(3 * (t : ℤ) + 1), by push_cast; ring⟩
  apply T_eq
  · have : 2 ^ 3 ≤ (3 * t + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · rw [hfac]; exact ⟨9 * t, by ring⟩
  · intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    apply cop_of_int (by omega)
    interval_cases m
    · simpa using c1
    · have : ((3 * t + 1 : ℕ) : ℤ) ^ 2 - 1 =
          (((3 * t + 1 : ℕ) : ℤ) - 1) * (((3 * t + 1 : ℕ) : ℤ) + 1) := by ring
      rw [this]; exact c1.mul_right c2
  · intro d hd hc
    rw [hfac] at hd
    have h1 : Nat.Coprime d ((3 * t + 1) ^ 1 - 1) := hc 1 (by simp)
    rw [pow_one, Nat.add_sub_cancel] at h1
    have h2 : d ∣ 3 * (3 * t ^ 2 + 3 * t + 1) := h1.dvd_of_dvd_mul_left hd
    have h3 : Nat.Coprime d 3 := Nat.Coprime.coprime_dvd_right (Dvd.intro t rfl) h1
    exact h3.dvd_of_dvd_mul_left h2

/-! ## Column `k = 4` -/

theorem T_four_a (n : ℕ) (hn : 2 ≤ n) (h2 : n % 2 = 0) : T n 4 = n ^ 2 + 1 := by
  have hfac : n ^ 4 - 1 = (n ^ 2 - 1) * (n ^ 2 + 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    have h1 : (t + 1) ^ 2 - 1 = t * (t + 2) := by
      have : (t + 1) ^ 2 = t * (t + 2) + 1 := by ring
      omega
    rw [h1]
    have : (t + 1) ^ 4 = t * (t + 2) * ((t + 1) ^ 2 + 1) + 1 := by ring
    omega
  have hodd : ¬ (2 : ℤ) ∣ (n : ℤ) - 1 := by
    intro h; obtain ⟨c, hc⟩ := h; omega
  have hodd' : ¬ (2 : ℤ) ∣ (n : ℤ) + 1 := by
    intro h; obtain ⟨c, hc⟩ := h; omega
  have c1 : IsCoprime ((n ^ 2 + 1 : ℕ) : ℤ) ((n : ℤ) - 1) :=
    isCoprime_of_eq (isCoprime_two hodd) (q := (n : ℤ) + 1) (by push_cast; ring)
  have c2 : IsCoprime ((n ^ 2 + 1 : ℕ) : ℤ) ((n : ℤ) + 1) :=
    isCoprime_of_eq (isCoprime_two hodd') (q := (n : ℤ) - 1) (by push_cast; ring)
  have c3 : IsCoprime ((n ^ 2 + 1 : ℕ) : ℤ) ((n : ℤ) ^ 2 + n + 1) :=
    ⟨1 + n, -(n : ℤ), by push_cast; ring⟩
  apply T_eq
  · have : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    omega
  · rw [hfac]; exact dvd_mul_left _ _
  · intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    apply cop_of_int (by omega)
    interval_cases m
    · simpa using c1
    · have : (n : ℤ) ^ 2 - 1 = ((n : ℤ) - 1) * ((n : ℤ) + 1) := by ring
      rw [this]; exact c1.mul_right c2
    · have : (n : ℤ) ^ 3 - 1 = ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + n + 1) := by ring
      rw [this]; exact c1.mul_right c3
  · intro d hd hc
    rw [hfac] at hd
    exact (hc 2 (by simp)).dvd_of_dvd_mul_left hd

theorem T_four_b (n : ℕ) (hn : 2 ≤ n) (h2 : n % 2 = 1) : 2 * T n 4 = n ^ 2 + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
  have ht : 1 ≤ t := by omega
  have hD : (2 * t + 1) ^ 2 + 1 = 2 * (2 * t ^ 2 + 2 * t + 1) := by ring
  rw [hD]
  congr 1
  have hfac : (2 * t + 1) ^ 4 - 1 =
      ((2 * t) * (2 * t + 2)) * (2 * (2 * t ^ 2 + 2 * t + 1)) := by
    have : (2 * t + 1) ^ 4 = ((2 * t) * (2 * t + 2)) * (2 * (2 * t ^ 2 + 2 * t + 1)) + 1 := by ring
    omega
  have c1 : IsCoprime ((2 * t ^ 2 + 2 * t + 1 : ℕ) : ℤ) (((2 * t + 1 : ℕ) : ℤ) - 1) :=
    ⟨1, -((t : ℤ) + 1), by push_cast; ring⟩
  have c2 : IsCoprime ((2 * t ^ 2 + 2 * t + 1 : ℕ) : ℤ) (((2 * t + 1 : ℕ) : ℤ) + 1) :=
    ⟨1, -(t : ℤ), by push_cast; ring⟩
  have c3 : IsCoprime ((2 * t ^ 2 + 2 * t + 1 : ℕ) : ℤ)
      (((2 * t + 1 : ℕ) : ℤ) ^ 2 + ((2 * t + 1 : ℕ) : ℤ) + 1) :=
    ⟨2 * (2 * (t : ℤ) + 2), -(2 * (t : ℤ) + 1), by push_cast; ring⟩
  apply T_eq
  · have : 2 ^ 4 ≤ (2 * t + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  · rw [hfac]; exact ⟨2 * ((2 * t) * (2 * t + 2)), by ring⟩
  · intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    apply cop_of_int (by omega)
    interval_cases m
    · simpa using c1
    · have : ((2 * t + 1 : ℕ) : ℤ) ^ 2 - 1 =
          (((2 * t + 1 : ℕ) : ℤ) - 1) * (((2 * t + 1 : ℕ) : ℤ) + 1) := by ring
      rw [this]; exact c1.mul_right c2
    · have : ((2 * t + 1 : ℕ) : ℤ) ^ 3 - 1 = (((2 * t + 1 : ℕ) : ℤ) - 1) *
          (((2 * t + 1 : ℕ) : ℤ) ^ 2 + ((2 * t + 1 : ℕ) : ℤ) + 1) := by ring
      rw [this]; exact c1.mul_right c3
  · intro d hd hc
    have h2' : Nat.Coprime d ((2 * t + 1) ^ 2 - 1) := hc 2 (by simp)
    have h1' : Nat.Coprime d ((2 * t + 1) ^ 1 - 1) := hc 1 (by simp)
    have e2 : (2 * t + 1) ^ 2 - 1 = (2 * t) * (2 * t + 2) := by
      have : (2 * t + 1) ^ 2 = (2 * t) * (2 * t + 2) + 1 := by ring
      omega
    rw [e2] at h2'
    rw [pow_one, Nat.add_sub_cancel] at h1'
    rw [hfac] at hd
    have h3 : d ∣ 2 * (2 * t ^ 2 + 2 * t + 1) := h2'.dvd_of_dvd_mul_left hd
    have h4 : Nat.Coprime d 2 := Nat.Coprime.coprime_dvd_right (Dvd.intro t rfl) h1'
    exact h4.dvd_of_dvd_mul_left h3

/-! ## Columns `k = 6 s` with every proper divisor of `k` dividing `k / 2` or `k / 3` -/

/-- With `x = n ^ s = w + 1`, `T(n, 6 s)` is `w^2 + w + 1 = x^2 - x + 1`, divided by `3` when
`x ≡ 2 (mod 3)`. -/
theorem T_six (n s w : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) (hw : n ^ s = w + 1)
    (hdiv : ∀ g, g ∣ 6 * s → g < 6 * s → g ∣ 3 * s ∨ g ∣ 2 * s) :
    (w % 3 ≠ 1 → T n (6 * s) = w ^ 2 + w + 1) ∧
      (w % 3 = 1 → 3 * T n (6 * s) = w ^ 2 + w + 1) := by
  have hx6 : n ^ (6 * s) = (w + 1) ^ 6 := by rw [mul_comm, pow_mul, hw]
  have hx3 : n ^ (3 * s) = (w + 1) ^ 3 := by rw [mul_comm, pow_mul, hw]
  have hx2 : n ^ (2 * s) = (w + 1) ^ 2 := by rw [mul_comm, pow_mul, hw]
  have hw1 : 1 ≤ w := by
    have : n ≤ n ^ s := Nat.le_self_pow (by omega) n
    omega
  have e6 : n ^ (6 * s) - 1 = (w * (w ^ 2 + 3 * w + 3)) * ((w + 2) * (w ^ 2 + w + 1)) := by
    rw [hx6]
    have : (w + 1) ^ 6 = (w * (w ^ 2 + 3 * w + 3)) * ((w + 2) * (w ^ 2 + w + 1)) + 1 := by ring
    omega
  have e3 : n ^ (3 * s) - 1 = w * (w ^ 2 + 3 * w + 3) := by
    rw [hx3]
    have : (w + 1) ^ 3 = w * (w ^ 2 + 3 * w + 3) + 1 := by ring
    omega
  have e2 : n ^ (2 * s) - 1 = w * (w + 2) := by
    rw [hx2]
    have : (w + 1) ^ 2 = w * (w + 2) + 1 := by ring
    omega
  have hpos : 0 < n ^ (6 * s) - 1 := by
    rw [e6]; positivity
  have hm3 : 3 * s ∈ Finset.Ico 1 (6 * s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hm2 : 2 * s ∈ Finset.Ico 1 (6 * s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  -- coprimality of a divisor `D` of `n^(6s) - 1` with every `n^m - 1`, from `x^3 - 1`, `x^2 - 1`
  have reduce : ∀ D, D ∣ n ^ (6 * s) - 1 → Nat.Coprime D (n ^ (3 * s) - 1) →
      Nat.Coprime D (n ^ (2 * s) - 1) → ∀ m ∈ Finset.Ico 1 (6 * s), Nat.Coprime D (n ^ m - 1) := by
    intro D hD c3 c2 m hm
    obtain ⟨hm1, hm6⟩ := Finset.mem_Ico.mp hm
    set g := Nat.gcd (6 * s) m with hg
    have hgk : g ∣ 6 * s := Nat.gcd_dvd_left _ _
    have hglt : g < 6 * s := lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hm6
    have cg : Nat.Coprime D (n ^ g - 1) := by
      rcases hdiv g hgk hglt with h | h
      · exact Nat.Coprime.coprime_dvd_right (Nat.pow_sub_one_dvd_pow_sub_one n h) c3
      · exact Nat.Coprime.coprime_dvd_right (Nat.pow_sub_one_dvd_pow_sub_one n h) c2
    have h1 : Nat.gcd D (n ^ m - 1) ∣ n ^ g - 1 := by
      rw [hg, ← Nat.pow_sub_one_gcd_pow_sub_one]
      exact Nat.gcd_dvd_gcd_of_dvd_left _ hD
    have h2 : Nat.gcd D (n ^ m - 1) ∣ Nat.gcd D (n ^ g - 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h1
    rw [cg] at h2
    exact Nat.eq_one_of_dvd_one h2
  -- integer facts
  have cw : IsCoprime ((w : ℤ) ^ 2 + w + 1) (w : ℤ) := ⟨1, -((w : ℤ) + 1), by ring⟩
  have c2A : IsCoprime (2 : ℤ) ((w : ℤ) ^ 2 + w + 1) := by
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self w
    exact ⟨-(j : ℤ), 1, by
      have : ((w * (w + 1) : ℕ) : ℤ) = ((j + j : ℕ) : ℤ) := by rw [hj]
      push_cast at this
      linear_combination this⟩
  have cB : IsCoprime ((w : ℤ) ^ 2 + w + 1) ((w : ℤ) ^ 2 + 3 * w + 3) := by
    have h1 : IsCoprime ((w : ℤ) + 1) ((w : ℤ) ^ 2 + w + 1) := ⟨-(w : ℤ), 1, by ring⟩
    have h2 : IsCoprime (2 * ((w : ℤ) + 1)) ((w : ℤ) ^ 2 + w + 1) := c2A.mul_left h1
    exact (isCoprime_of_eq h2 (q := 1) (by ring)).symm
  constructor
  · intro h3
    have hZ : ¬ (3 : ℤ) ∣ (w : ℤ) + 2 := by
      intro h; obtain ⟨c, hc⟩ := h; omega
    have cx1 : IsCoprime ((w : ℤ) ^ 2 + w + 1) ((w : ℤ) + 2) :=
      isCoprime_of_eq (isCoprime_three hZ) (q := (w : ℤ) - 1) (by ring)
    have hdvd : w ^ 2 + w + 1 ∣ n ^ (6 * s) - 1 := by
      rw [e6]; exact ⟨w * (w ^ 2 + 3 * w + 3) * (w + 2), by ring⟩
    apply T_eq hpos hdvd
    · apply reduce _ hdvd
      · rw [e3, ← Nat.isCoprime_iff_coprime]; push_cast; exact cw.mul_right cB
      · rw [e2, ← Nat.isCoprime_iff_coprime]; push_cast; exact cw.mul_right cx1
    · intro d hd hc
      rw [e6] at hd
      have hc3 := hc _ hm3
      have hc2 := hc _ hm2
      rw [e3] at hc3
      rw [e2] at hc2
      have h1 : d ∣ (w + 2) * (w ^ 2 + w + 1) := hc3.dvd_of_dvd_mul_left hd
      exact (Nat.Coprime.coprime_dvd_right (Dvd.intro_left w rfl) hc2).dvd_of_dvd_mul_left h1
  · intro h3
    obtain ⟨t, rfl⟩ : ∃ t, w = 3 * t + 1 := ⟨w / 3, by omega⟩
    have hA : (3 * t + 1) ^ 2 + (3 * t + 1) + 1 = 3 * (3 * t ^ 2 + 3 * t + 1) := by ring
    rw [hA]
    congr 1
    have cw' : IsCoprime ((3 * t ^ 2 + 3 * t + 1 : ℕ) : ℤ) ((3 * t + 1 : ℕ) : ℤ) :=
      ⟨3, -(3 * (t : ℤ) + 2), by push_cast; ring⟩
    have cB' : IsCoprime ((3 * t ^ 2 + 3 * t + 1 : ℕ) : ℤ)
        (((3 * t + 1 : ℕ) : ℤ) ^ 2 + 3 * ((3 * t + 1 : ℕ) : ℤ) + 3) := by
      have : ((((3 * t + 1 : ℕ) : ℤ) ^ 2 + ((3 * t + 1 : ℕ) : ℤ) + 1)) =
          3 * ((3 * t ^ 2 + 3 * t + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this] at cB
      exact cB.of_mul_left_right
    have cx1' : IsCoprime ((3 * t ^ 2 + 3 * t + 1 : ℕ) : ℤ) (((3 * t + 1 : ℕ) : ℤ) + 2) :=
      ⟨1, -(t : ℤ), by push_cast; ring⟩
    have hdvd : 3 * t ^ 2 + 3 * t + 1 ∣ n ^ (6 * s) - 1 := by
      rw [e6, hA]; exact ⟨((3 * t + 1) * ((3 * t + 1) ^ 2 + 3 * (3 * t + 1) + 3)) *
        ((3 * t + 1 + 2) * 3), by ring⟩
    apply T_eq hpos hdvd
    · apply reduce _ hdvd
      · rw [e3, ← Nat.isCoprime_iff_coprime]; push_cast; push_cast at cw' cB'
        exact cw'.mul_right cB'
      · rw [e2, ← Nat.isCoprime_iff_coprime]; push_cast; push_cast at cw' cx1'
        exact cw'.mul_right cx1'
    · intro d hd hc
      rw [e6] at hd
      have hc3 := hc _ hm3
      have hc2 := hc _ hm2
      rw [e3] at hc3
      rw [e2] at hc2
      have h1 : d ∣ (3 * t + 1 + 2) * ((3 * t + 1) ^ 2 + (3 * t + 1) + 1) :=
        hc3.dvd_of_dvd_mul_left hd
      have hc2' : Nat.Coprime d (3 * t + 1 + 2) :=
        Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hc2
      have h4 : d ∣ (3 * t + 1) ^ 2 + (3 * t + 1) + 1 := hc2'.dvd_of_dvd_mul_left h1
      rw [hA] at h4
      have h5 : Nat.Coprime d 3 :=
        Nat.Coprime.coprime_dvd_right ⟨t + 1, by ring⟩ hc2'
      exact h5.dvd_of_dvd_mul_left h4
/-- A proper divisor of `2^a 3^b` divides `2^(a-1) 3^b` or `2^a 3^(b-1)`. -/
theorem div_split (a b g : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hg : g ∣ 2 ^ a * 3 ^ b)
    (hlt : g < 2 ^ a * 3 ^ b) : g ∣ 2 ^ (a - 1) * 3 ^ b ∨ g ∣ 2 ^ a * 3 ^ (b - 1) := by
  obtain ⟨g1, g2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hg
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h2
  rcases Nat.lt_or_ge i a with hia | hia
  · left
    exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 3 hj)
  · rcases Nat.lt_or_ge j b with hjb | hjb
    · right
      exact mul_dvd_mul (pow_dvd_pow 2 hi) (pow_dvd_pow 3 (by omega))
    · exfalso
      have : i = a := by omega
      have : j = b := by omega
      subst i; subst j
      omega

/-- The columns `k = 2^a 3^b` with `a ≥ 2`, `b ≥ 1`: here `T(n, k) = x^2 - x + 1` with
`x = n^(k/6)` a perfect square, which is never a prime power with exponent `≥ 2` (given the first
half of `H3`; exponent `2` is impossible because `(x-1)^2 < x^2 - x + 1 < x^2`). -/
theorem no_power_family (H3' : ∀ x y m : ℕ, 3 ≤ m → x ^ 2 + x + 1 = y ^ m → x = 0 ∨ x = 18)
    (n a b p e : ℕ) (hn : 2 ≤ n) (ha : 2 ≤ a) (hb : 1 ≤ b) (he : 2 ≤ e)
    (hT : T n (2 ^ a * 3 ^ b) = p ^ e) : False := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  set r := 2 ^ a' * 3 ^ b' with hr
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hk : 2 ^ (a' + 2) * 3 ^ (b' + 1) = 6 * (2 * r) := by rw [hr]; ring
  set y := n ^ r with hy
  have hy2 : 2 ≤ y := le_trans hn (Nat.le_self_pow (by omega) n)
  have hns : n ^ (2 * r) = (y ^ 2 - 1) + 1 := by
    have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [Nat.sub_add_cancel this, mul_comm, pow_mul]
  have hdiv : ∀ g, g ∣ 6 * (2 * r) → g < 6 * (2 * r) → g ∣ 3 * (2 * r) ∨ g ∣ 2 * (2 * r) := by
    intro g hg hlt
    rw [← hk] at hg hlt
    have h3 : 3 * (2 * r) = 2 ^ (a' + 2 - 1) * 3 ^ (b' + 1) := by
      rw [hr, show a' + 2 - 1 = a' + 1 by omega]; ring
    have h2 : 2 * (2 * r) = 2 ^ (a' + 2) * 3 ^ (b' + 1 - 1) := by
      rw [hr, show b' + 1 - 1 = b' by omega]; ring
    rw [h3, h2]
    exact div_split _ _ g (by omega) (by omega) hg hlt
  have hw3 : (y ^ 2 - 1) % 3 ≠ 1 := by
    have : y ^ 2 % 3 ≠ 2 := by
      have h : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases h with h | h | h <;> simp [Nat.pow_mod, h]
    have : 4 ≤ y ^ 2 := by nlinarith
    omega
  have hTw := (T_six n (2 * r) (y ^ 2 - 1) hn (by omega) hns hdiv).1 hw3
  rw [← hk, hT] at hTw
  set w := y ^ 2 - 1 with hw
  have hw3' : 3 ≤ w := by
    have : 4 ≤ y ^ 2 := by nlinarith
    omega
  rcases Nat.lt_or_ge e 3 with he3 | he3
  · -- `e = 2`: `w^2 < w^2 + w + 1 < (w+1)^2`
    have he2 : e = 2 := by omega
    subst he2
    rcases Nat.lt_or_ge w p with hwp | hwp
    · have : (w + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hwp 2
      nlinarith
    · have : p ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hwp 2
      nlinarith
  · rcases H3' w p e he3 hTw.symm with h | h
    · omega
    · -- `y^2 = 19` is impossible
      have h19 : y ^ 2 = 19 := by omega
      rcases Nat.lt_or_ge y 5 with hy5 | hy5
      · have : y ^ 2 ≤ 16 := by nlinarith
        omega
      · have : 25 ≤ y ^ 2 := by nlinarith
        omega

/-! ## The hypotheses -/

/-- Lebesgue (1850): `x^2 + 1 = y^m` with `m ≥ 2` has no solution with `x ≥ 1`. -/
def H1 : Prop :=
  ∀ x y m : ℕ, 2 ≤ m → x ^ 2 + 1 = y ^ m → x = 0

/-- Størmer (1899, odd exponents) and Ljunggren (1942, exponent 4): the only solutions of
`x^2 + 1 = 2 y^m` with `m ≥ 3` have `x = 1` or `x = 239` (`239^2 + 1 = 2 * 13^4`). -/
def H2 : Prop :=
  ∀ x y m : ℕ, 3 ≤ m → x ^ 2 + 1 = 2 * y ^ m → x = 1 ∨ x = 239

/-- Nagell (1921, JFM 48.0138.01) and Ljunggren (1943): for `m ≥ 3`, `x^2 + x + 1 = y^m` only
for `x = 0` and `x = 18` (`18^2 + 18 + 1 = 7^3`), and `x^2 + x + 1 = 3 y^m` only for `x = 1`. -/
def H3 : Prop :=
  ∀ x y m : ℕ, 3 ≤ m →
    (x ^ 2 + x + 1 = y ^ m → x = 0 ∨ x = 18) ∧ (x ^ 2 + x + 1 = 3 * y ^ m → x = 1)

/-- The open residual: the columns `k ≥ 3` other than `3, 4, 6` and `2^a 3^b` (`a ≥ 2`, `b ≥ 1`).
It contains the Nagell-Ljunggren equation and the exception `T(3, 5) = 11^2`. -/
def H4 : Prop :=
  ∀ n k p e : ℕ, 2 ≤ n → 3 ≤ k → p.Prime → 2 ≤ e → T n k = p ^ e →
    k ≠ 3 → k ≠ 4 → k ≠ 6 → (¬ ∃ a b : ℕ, 2 ≤ a ∧ 1 ≤ b ∧ k = 2 ^ a * 3 ^ b) →
      n = 3 ∧ k = 5

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a323748.main := by
  intro h1 h2 h3 h4 n k p e hn hk hp he hT hex
  have hp2 := hp.two_le
  have hpe : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  by_cases hk3 : k = 3
  · subst hk3
    have he3 : 3 ≤ e := by
      by_contra hc; exact hex ⟨Or.inl rfl, by omega⟩
    by_cases hm : n % 3 = 1
    · have h := T_three_b n hn hm
      rw [hT] at h
      have := (h3 n p e he3).2 h.symm
      omega
    · have h := T_three_a n hn hm
      rw [hT] at h
      rcases (h3 n p e he3).1 h.symm with h0 | h18
      · omega
      · subst h18; decide
  by_cases hk4 : k = 4
  · subst hk4
    have he3 : 3 ≤ e := by
      by_contra hc; exact hex ⟨Or.inr (Or.inl rfl), by omega⟩
    by_cases hm : n % 2 = 0
    · have h := T_four_a n hn hm
      rw [hT] at h
      have := h1 n p e (by omega) h.symm
      omega
    · have h := T_four_b n hn (by omega)
      rw [hT] at h
      rcases h2 n p e he3 h.symm with h0 | h239
      · omega
      · subst h239; decide
  by_cases hk6 : k = 6
  · subst hk6
    have he3 : 3 ≤ e := by
      by_contra hc; exact hex ⟨Or.inr (Or.inr rfl), by omega⟩
    have hdiv6 : ∀ g, g ∣ 6 * 1 → g < 6 * 1 → g ∣ 3 * 1 ∨ g ∣ 2 * 1 := by
      intro g hg hlt
      have : g ≠ 0 := by rintro rfl; simp at hg
      interval_cases g <;> simp_all
    have hT6 := T_six n 1 (n - 1) hn le_rfl (by rw [pow_one]; omega) hdiv6
    rw [show 6 * 1 = 6 by rfl, hT] at hT6
    by_cases hm : (n - 1) % 3 = 1
    · have := (h3 (n - 1) p e he3).2 (hT6.2 hm).symm
      have hn2 : n = 2 := by omega
      subst hn2
      have := hT6.2 hm
      norm_num at this
      omega
    · rcases (h3 (n - 1) p e he3).1 (hT6.1 hm).symm with h0 | h18
      · omega
      · have : n = 19 := by omega
        subst this; decide
  by_cases hF : ∃ a b : ℕ, 2 ≤ a ∧ 1 ≤ b ∧ k = 2 ^ a * 3 ^ b
  · obtain ⟨a, b, ha, hb, rfl⟩ := hF
    exact (no_power_family (fun x y m hm => (h3 x y m hm).1) n a b p e hn ha hb he hT).elim
  · obtain ⟨rfl, rfl⟩ := h4 n k p e hn hk hp he hT hk3 hk4 hk6 hF
    decide
end OMA.R_oeis_a323748_R1
