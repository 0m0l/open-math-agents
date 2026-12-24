import OMAStatements.S_odd_exceptions_coprime_central_band_binomial_gcd

/-!
# Infinitely many odd exceptions to `gcd B₁(n) = n * p`

The family is `N s = 2 * 3 ^ L + c` with `L = 212427 + 5887440 * s` and `c = 3 ^ 66 + 3 ^ 42 + 3`.

* `N s ≡ 3 (mod 9)`, so `3` divides `N s` exactly once and `N s` is not a prime power;
  `N s - 1 ≡ 2 (mod 4)`, so `N s - 1` is not a prime power either, hence `pe (N s) ≤ N s - 2`
  and the band lies inside `[3, N s - 3]`.
* By Bertrand there is a prime in `(3 ^ L, 2 * 3 ^ L]`, so `3 ^ L < pe (N s) < 3 ^ (L + 1)` and
  `p (N s)` is a prime other than `3`. Hence `9` does not divide `N s * p (N s)`.
* By Lucas in base 3, `3 ∤ C(N s - 1, k - 1)` forces
  `k - 1 = t * 3 ^ L + e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0` with `t ≤ 2`, `e2, e1 ≤ 1`, `y0 ≤ 2`: 36 values.
  Each such `k` is outside `[3, N s - 3]` or shares one of the primes 3, 5, 11, 17, 19, 53, 1259
  with `N s` (the residues of `3 ^ L` modulo these primes are fixed by the choice of `L`).
* So for `k` in the band coprime to `N s`, `3 ∣ C(N s - 1, k - 1)`, and
  `k * C(N s, k) = N s * C(N s - 1, k - 1)` gives `9 ∣ C(N s, k)`. Thus `9 ∣ gcd B₁(N s)`.
-/

namespace OddExc

open OMA.S_odd_exceptions_coprime_central_band_binomial_gcd

/-! ## The family `N s = 2 * 3 ^ (212427 + 5887440 * s) + (3 ^ 66 + 3 ^ 42 + 3)` -/

/-- The constant `c = 3^66 + 3^42 + 3`. -/
def cc : ℕ := 3 ^ 66 + 3 ^ 42 + 3

/-- The exponent `L s = 212427 + 5887440 * s`. -/
def Lx (s : ℕ) : ℕ := 212427 + 5887440 * s

/-- The family `N s = 2 * 3 ^ (L s) + c`. -/
def N (s : ℕ) : ℕ := 2 * 3 ^ Lx s + cc

/-- Unfolding of `N` (use `rw [N_eq]`; never `decide` or `rfl` on goals containing `N s`). -/
theorem N_eq (s : ℕ) : N s = 2 * 3 ^ Lx s + (3 ^ 66 + 3 ^ 42 + 3) := rfl

/-! ## Lucas in base 3 (the digits of the dangerous indices) -/

/-- Block form of Lucas's theorem. -/
theorem block_lucas (q : ℕ) [hq : Fact q.Prime] (A : ℕ) :
    ∀ (L r j : ℕ), r < q ^ L →
      (A * q ^ L + r).choose j ≡ A.choose (j / q ^ L) * r.choose (j % q ^ L) [MOD q] := by
  have hq0 : 0 < q := hq.out.pos
  intro L
  induction L with
  | zero =>
    intro r j hr
    have : r = 0 := by simpa using hr
    subst this
    simp [Nat.mod_one]
    exact Nat.ModEq.refl _
  | succ L ih =>
    intro r j hr
    have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := A * q ^ (L+1) + r) (k := j) (p := q)
    have hA : A * q ^ (L+1) = q * (A * q ^ L) := by ring
    have e1 : (A * q ^ (L+1) + r) % q = r % q := by
      rw [hA, Nat.mul_add_mod]
    have e2 : (A * q ^ (L+1) + r) / q = A * q ^ L + r / q := by
      rw [hA, Nat.mul_add_div hq0]
    have hr' : r / q < q ^ L := by
      rw [Nat.div_lt_iff_lt_mul hq0, ← pow_succ]; exact hr
    have h2 := ih (r / q) (j / q) hr'
    have h3 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := r) (k := j % q ^ (L+1)) (p := q)
    have e3 : j % q ^ (L+1) % q = j % q :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self q (Nat.succ_ne_zero L))
    have e4 : j % q ^ (L+1) / q = j / q % q ^ L := by
      rw [_root_.pow_succ', Nat.mod_mul_right_div_self]
    have e5 : j / q / q ^ L = j / q ^ (L+1) := by
      rw [Nat.div_div_eq_div_mul, ← _root_.pow_succ']
    rw [e1, e2] at h1
    rw [e3, e4] at h3
    rw [e5] at h2
    calc (A * q ^ (L+1) + r).choose j
        ≡ (r % q).choose (j % q) * (A * q ^ L + r / q).choose (j / q) [MOD q] := h1
      _ ≡ (r % q).choose (j % q) * (A.choose (j / q ^ (L+1)) * (r / q).choose (j / q % q ^ L)) [MOD q] :=
          Nat.ModEq.mul_left _ h2
      _ = A.choose (j / q ^ (L+1)) * ((r % q).choose (j % q) * (r / q).choose (j / q % q ^ L)) := by ring
      _ ≡ A.choose (j / q ^ (L+1)) * r.choose (j % q ^ (L+1)) [MOD q] :=
          Nat.ModEq.mul_left _ h3.symm

/-- One Lucas split in base 3, in the form used below. -/
theorem lucas_split3 (A L r j : ℕ) (hr : r < 3 ^ L)
    (h : ¬ 3 ∣ (A * 3 ^ L + r).choose j) :
    ¬ 3 ∣ A.choose (j / 3 ^ L) ∧ ¬ 3 ∣ r.choose (j % 3 ^ L) := by
  have hiff : 3 ∣ (A * 3 ^ L + r).choose j ↔ 3 ∣ A.choose (j / 3 ^ L) * r.choose (j % 3 ^ L) :=
    (block_lucas 3 A L r j hr).dvd_iff (dvd_refl 3)
  exact ⟨fun hd => h (hiff.mpr (Dvd.dvd.mul_right hd _)),
    fun hd => h (hiff.mpr (Dvd.dvd.mul_left hd _))⟩

/-- A binomial coefficient that 3 does not divide is nonzero, so its lower index is at most its upper index. -/
theorem le_of_not_three_dvd_choose (a i : ℕ) (h : ¬ 3 ∣ a.choose i) : i ≤ a := by
  by_contra hlt
  have h0 : a.choose i = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hlt)
  exact h (h0 ▸ dvd_zero 3)

/-- The digits of `z` when `3 ∤ C(3^66 + 3^42 + 2, z)`. -/
theorem low_form (z : ℕ) (h : ¬ 3 ∣ (3 ^ 66 + 3 ^ 42 + 2).choose z) :
    ∃ e2 e1 y0 : ℕ, e2 ≤ 1 ∧ e1 ≤ 1 ∧ y0 ≤ 2 ∧ z = e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 := by
  have e : (3 : ℕ) ^ 66 + 3 ^ 42 + 2 = 1 * 3 ^ 66 + (1 * 3 ^ 42 + 2) := by ring
  have h' : ¬ 3 ∣ (1 * 3 ^ 66 + (1 * 3 ^ 42 + 2)).choose z := fun hd => h (e ▸ hd)
  have hr66 : 1 * 3 ^ 42 + 2 < 3 ^ 66 := by norm_num
  have hr42 : 2 < 3 ^ 42 := by norm_num
  obtain ⟨ha, hb⟩ := lucas_split3 1 66 (1 * 3 ^ 42 + 2) z hr66 h'
  obtain ⟨hc, hd⟩ := lucas_split3 1 42 2 (z % 3 ^ 66) hr42 hb
  refine ⟨z / 3 ^ 66, z % 3 ^ 66 / 3 ^ 42, z % 3 ^ 66 % 3 ^ 42,
    le_of_not_three_dvd_choose _ _ ha, le_of_not_three_dvd_choose _ _ hc,
    le_of_not_three_dvd_choose _ _ hd, ?_⟩
  have h1 : z / 3 ^ 66 * 3 ^ 66 + z % 3 ^ 66 = z := Nat.div_add_mod' z (3 ^ 66)
  have h2 : z % 3 ^ 66 / 3 ^ 42 * 3 ^ 42 + z % 3 ^ 66 % 3 ^ 42 = z % 3 ^ 66 :=
    Nat.div_add_mod' (z % 3 ^ 66) (3 ^ 42)
  rw [Nat.add_assoc, h2, h1]

/-- The 36 dangerous lower indices `j` for the upper index `2 * 3^L + (3^66 + 3^42 + 2)`. -/
theorem dangerous_form (L j : ℕ) (hL : 67 ≤ L)
    (h : ¬ 3 ∣ (2 * 3 ^ L + (3 ^ 66 + 3 ^ 42 + 2)).choose j) :
    ∃ t e2 e1 y0 : ℕ, t ≤ 2 ∧ e2 ≤ 1 ∧ e1 ≤ 1 ∧ y0 ≤ 2 ∧
      j = t * 3 ^ L + e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 := by
  have h67 : (3 : ℕ) ^ 66 + 3 ^ 42 + 2 < 3 ^ 67 := by norm_num
  have hpow : (3 : ℕ) ^ 67 ≤ 3 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have hr : 3 ^ 66 + 3 ^ 42 + 2 < 3 ^ L := lt_of_lt_of_le h67 hpow
  obtain ⟨ha, hb⟩ := lucas_split3 2 L (3 ^ 66 + 3 ^ 42 + 2) j hr h
  obtain ⟨e2, e1, y0, h2, h1, h0, hz⟩ := low_form (j % 3 ^ L) hb
  refine ⟨j / 3 ^ L, e2, e1, y0, le_of_not_three_dvd_choose _ _ ha, h2, h1, h0, ?_⟩
  have h3 : j / 3 ^ L * 3 ^ L + j % 3 ^ L = j := Nat.div_add_mod' j (3 ^ L)
  calc j = j / 3 ^ L * 3 ^ L + j % 3 ^ L := h3.symm
    _ = j / 3 ^ L * 3 ^ L + (e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0) := by rw [← hz]
    _ = j / 3 ^ L * 3 ^ L + e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 := by
        simp only [Nat.add_assoc]

/-! ## Binomial identity, band, gcd -/

/-- Helper: if `3` is coprime to `c` and `9 ∣ a * c` then `9 ∣ a`. -/
theorem pk2_nine_dvd_of_dvd_mul (a c : ℕ) (hc : Nat.Coprime 3 c) (h : 9 ∣ a * c) : 9 ∣ a := by
  have hc9 : Nat.Coprime (3 * 3) c := Nat.Coprime.mul_left hc hc
  have h' : 3 * 3 ∣ a * c := h
  have hd : 3 * 3 ∣ a := Nat.Coprime.dvd_of_dvd_mul_right hc9 h'
  exact hd

/-- Helper: the absorption identity `n * C(n-1, k-1) = C(n, k) * k` for positive `n`, `k`. -/
theorem pk2_absorb (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    n * (n - 1).choose (k - 1) = n.choose k * k := by
  have h0 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hn), Nat.sub_add_cancel (Nat.succ_le_of_lt hk)] at h0
  exact h0

/-- Helper: unfolding of `b`. -/
theorem pk2_b_eq (n : ℕ) : b n = n - pe n := rfl

/-- Helper: membership in `B₁ n`. -/
theorem pk2_mem_B₁ (n x : ℕ) :
    x ∈ B₁ n ↔ ∃ k, (k ∈ Finset.Ioo (b n) (n - b n) ∧ Nat.Coprime n k) ∧ n.choose k = x := by
  unfold B₁
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, Finset.mem_filter.mp hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, Finset.mem_filter.mpr hk, hx⟩

/-- From `k * C(n,k) = n * C(n-1,k-1)`: one more factor 3. -/
theorem nine_dvd_choose (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (h3n : 3 ∣ n) (hcop : Nat.Coprime n k)
    (h : 3 ∣ (n - 1).choose (k - 1)) : 9 ∣ n.choose k := by
  have hid : n * (n - 1).choose (k - 1) = n.choose k * k := pk2_absorb n k hn hk
  have h33 : 3 * 3 ∣ n * (n - 1).choose (k - 1) := Nat.mul_dvd_mul h3n h
  have h9 : 9 ∣ n.choose k * k := by
    rw [← hid]
    exact h33
  have hc3 : Nat.Coprime 3 k := Nat.Coprime.coprime_dvd_left h3n hcop
  exact pk2_nine_dvd_of_dvd_mul (n.choose k) k hc3 h9

/-- The band lies strictly inside `[3, n - 3]` once `pe n ≤ n - 2`. -/
theorem band_bounds (n k : ℕ) (hn : 2 ≤ n) (hpe : pe n ≤ n - 2)
    (hk : k ∈ Finset.Ioo (b n) (n - b n)) : 2 < k ∧ k + 2 < n := by
  rw [Finset.mem_Ioo, pk2_b_eq] at hk
  obtain ⟨h1, h2⟩ := hk
  constructor
  · omega
  · omega

/-- A common divisor of all band binomials divides the gcd of `B₁ n`. -/
theorem nine_dvd_gcd_of_band (n : ℕ)
    (h : ∀ k ∈ Finset.Ioo (b n) (n - b n), Nat.Coprime n k → 9 ∣ n.choose k) :
    9 ∣ (B₁ n).gcd id := by
  apply Finset.dvd_gcd
  intro x hx
  obtain ⟨k, ⟨hk, hcop⟩, hkx⟩ := (pk2_mem_B₁ n x).mp hx
  have h9 : 9 ∣ n.choose k := h k hk hcop
  rw [hkx] at h9
  exact h9

/-- If `9 ∣ gcd` but `3` divides `n` exactly once and `p n` is a prime other than 3, the gcd is not `n * p n`. -/
theorem gcd_ne_of_nine_dvd (n : ℕ) (hn9 : n % 9 = 3) (hp : (p n).Prime) (hp3 : p n ≠ 3)
    (h9 : 9 ∣ (B₁ n).gcd id) : (B₁ n).gcd id ≠ n * p n := by
  intro heq
  have h9' : 9 ∣ n * p n := by
    rw [← heq]
    exact h9
  have hc3 : Nat.Coprime 3 (p n) := (Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)
  have hd : 9 ∣ n := pk2_nine_dvd_of_dvd_mul n (p n) hc3 h9'
  omega

/-! ## `pe` (findGreatest bookkeeping, Bertrand) -/

theorem pe_le_self (n : ℕ) : pe n ≤ n := by
  unfold pe
  exact Nat.findGreatest_le n

theorem isPrimePow_pe (n : ℕ) (hn : 2 ≤ n) : IsPrimePow (pe n) := by
  unfold pe
  exact Nat.findGreatest_spec hn Nat.prime_two.isPrimePow

/-- Helper: one step of `Nat.findGreatest` when the top value fails the predicate. -/
theorem pk3_pe_succ_of_not (m : ℕ) (h : ¬ IsPrimePow (m + 1)) : pe (m + 1) = pe m := by
  unfold pe
  exact Nat.findGreatest_of_not h

/-- If neither `n` nor `n - 1` is a prime power then `pe n ≤ n - 2`. -/
theorem pe_le_sub_two (n : ℕ) (hn : 2 ≤ n) (h1 : ¬ IsPrimePow n) (h2 : ¬ IsPrimePow (n - 1)) :
    pe n ≤ n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have e : m + 1 + 1 - 1 = m + 1 := by omega
  rw [e] at h2
  have e2 : m + 1 + 1 - 2 = m := by omega
  rw [e2, pk3_pe_succ_of_not (m + 1) h1, pk3_pe_succ_of_not m h2]
  exact pe_le_self m

/-- Bertrand: a prime in `(3^L, 2 * 3^L]`, so `pe n` exceeds `3^L`. -/
theorem lt_pe_of_two_mul_le (n L : ℕ) (h : 2 * 3 ^ L ≤ n) : 3 ^ L < pe n := by
  have hpos : 3 ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (3 ^ L) hpos
  have hqn : q ≤ n := le_trans hle h
  have hqpe : q ≤ pe n := by
    unfold pe
    exact Nat.le_findGreatest hqn hq.isPrimePow
  exact lt_of_lt_of_le hlt hqpe

/-! ## Prime powers -/

/-- A prime power `q ^ k` (with `q` prime) divisible by the prime `r` has `q = r`. -/
theorem pk4_base_eq (r q k : ℕ) (hr : r.Prime) (hq : q.Prime) (h : r ∣ q ^ k) : q = r :=
  ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)).symm

/-- If `r < r ^ k` with `0 < k` then `r ^ 2 ∣ r ^ k`. -/
theorem pk4_sq_dvd (r k : ℕ) (hk : 0 < k) (hlt : r < r ^ k) : r ^ 2 ∣ r ^ k := by
  have hk2 : 2 ≤ k := by
    by_contra hcon
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at hlt
    exact lt_irrefl r hlt
  exact Nat.pow_dvd_pow r hk2

/-- `n ≡ 3 (mod 9)` and `n > 3` : not a prime power. -/
theorem not_isPrimePow_of_mod9 (n : ℕ) (h : n % 9 = 3) (hn : 3 < n) : ¬ IsPrimePow n := by
  intro hpp
  obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff n).mp hpp
  have h3 : 3 ∣ q ^ k := by
    rw [hqk]
    omega
  have hq3 : q = 3 := pk4_base_eq 3 q k Nat.prime_three hq h3
  rw [hq3] at hqk
  have h9 : 3 ^ 2 ∣ 3 ^ k := pk4_sq_dvd 3 k hk (by rw [hqk]; exact hn)
  rw [hqk] at h9
  have h9' : 9 ∣ n := by
    have he : (3 : ℕ) ^ 2 = 9 := by norm_num
    rw [he] at h9
    exact h9
  omega

/-- `m ≡ 2 (mod 4)` and `m > 2` : not a prime power. -/
theorem not_isPrimePow_of_mod4 (m : ℕ) (h : m % 4 = 2) (hm : 2 < m) : ¬ IsPrimePow m := by
  intro hpp
  obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff m).mp hpp
  have h2 : 2 ∣ q ^ k := by
    rw [hqk]
    omega
  have hq2 : q = 2 := pk4_base_eq 2 q k Nat.prime_two hq h2
  rw [hq2] at hqk
  have h4 : 2 ^ 2 ∣ 2 ^ k := pk4_sq_dvd 2 k hk (by rw [hqk]; exact hm)
  rw [hqk] at h4
  have h4' : 4 ∣ m := by
    have he : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [he] at h4
    exact h4
  omega

/-- A prime power strictly between `3^L` and `3^(L+1)` is a power of a prime other than 3. -/
theorem minFac_of_between (m L : ℕ) (hm : IsPrimePow m) (h1 : 3 ^ L < m) (h2 : m < 3 ^ (L + 1)) :
    m.minFac.Prime ∧ m.minFac ≠ 3 := by
  obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff m).mp hm
  have hmin : m.minFac = q := by
    rw [← hqk]
    exact hq.pow_minFac (Nat.pos_iff_ne_zero.mp hk)
  rw [hmin]
  refine ⟨hq, ?_⟩
  intro hq3
  rw [hq3] at hqk
  rw [← hqk] at h1 h2
  have ha : L < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp h1
  have hb : k < L + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp h2
  omega

/-! ## Family arithmetic: residues of `3 ^ Lx s` and of `N s` -/

/-- Residue of `3 ^ (L0 + M * s)` from the order of 3. -/
theorem pow_mod_of_order (l o r L0 M s : ℕ) (h1 : 3 ^ o % l = 1) (h2 : o ∣ M) (h3 : L0 % o = r) :
    3 ^ (L0 + M * s) % l = 3 ^ r % l := by
  obtain ⟨q, rfl⟩ := h2
  have : L0 + o * q * s = r + o * (L0 / o + q * s) := by
    rw [← h3]; have := Nat.mod_add_div L0 o; nlinarith [this]
  rw [this, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ o), h1]
  simp

theorem Lx_ge (s : ℕ) : 67 ≤ Lx s := by
  unfold Lx; omega

theorem pow3_mod3 (s : ℕ) : 3 ^ Lx s % 3 = 0 := by
  have h : 1 ≤ Lx s := le_trans (by norm_num) (Lx_ge s)
  exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))

theorem pow3_mod9 (s : ℕ) : 3 ^ Lx s % 9 = 0 := by
  have h : 2 ≤ Lx s := le_trans (by norm_num) (Lx_ge s)
  exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 h)

theorem pow3_mod4 (s : ℕ) : 3 ^ Lx s % 4 = 3 := by
  unfold Lx
  rw [pow_mod_of_order 4 2 1 212427 5887440 s (by decide +kernel) (by norm_num) (by norm_num)]
  decide +kernel

theorem pow3_mod5 (s : ℕ) : 3 ^ Lx s % 5 = 2 := by
  unfold Lx
  rw [pow_mod_of_order 5 4 3 212427 5887440 s (by decide +kernel) (by norm_num) (by norm_num)]
  decide +kernel

theorem pow3_mod11 (s : ℕ) : 3 ^ Lx s % 11 = 9 := by
  unfold Lx
  rw [pow_mod_of_order 11 5 2 212427 5887440 s (by decide +kernel) (by norm_num) (by norm_num)]
  decide +kernel

theorem pow3_mod17 (s : ℕ) : 3 ^ Lx s % 17 = 7 := by
  unfold Lx
  rw [pow_mod_of_order 17 16 11 212427 5887440 s (by decide +kernel) (by norm_num) (by norm_num)]
  decide +kernel

theorem pow3_mod19 (s : ℕ) : 3 ^ Lx s % 19 = 18 := by
  unfold Lx
  rw [pow_mod_of_order 19 18 9 212427 5887440 s (by decide +kernel) (by norm_num) (by norm_num)]
  decide +kernel

theorem pow3_mod53 (s : ℕ) : 3 ^ Lx s % 53 = 14 := by
  unfold Lx
  rw [pow_mod_of_order 53 52 7 212427 5887440 s (by decide +kernel) (by norm_num) (by norm_num)]
  decide +kernel

theorem pow3_mod1259 (s : ℕ) : 3 ^ Lx s % 1259 = 984 := by
  unfold Lx
  rw [pow_mod_of_order 1259 629 454 212427 5887440 s (by decide +kernel) (by norm_num) (by norm_num)]
  decide +kernel

theorem N_mod9 (s : ℕ) : N s % 9 = 3 := by
  have h := pow3_mod9 s
  rw [N_eq]
  norm_num
  omega

theorem N_mod4 (s : ℕ) : N s % 4 = 3 := by
  have h := pow3_mod4 s
  rw [N_eq]
  norm_num
  omega

theorem N_big (s : ℕ) : 5 < N s := by
  rw [N_eq]
  norm_num

theorem N_lt (s : ℕ) : N s < 3 ^ (Lx s + 1) := by
  have h1 : 3 ^ 67 ≤ 3 ^ Lx s := Nat.pow_le_pow_right (by norm_num) (Lx_ge s)
  rw [N_eq, pow_succ]
  norm_num at h1 ⊢
  omega

theorem N_injective : Function.Injective N := by
  intro a b h
  rw [N_eq, N_eq] at h
  have h2 : 3 ^ Lx a = 3 ^ Lx b := by omega
  have h3 : Lx a = Lx b := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h2
  unfold Lx at h3
  omega

/-! ## Exclusion table (36 cases) -/

/-- If `P ≡ v (mod l)`, `n = 2 P + C`, `k = t P + x` and both residues vanish, then `l` divides `n` and `k`. -/
theorem not_coprime_of_res (l v P n k C t x : ℕ) (hl : 1 < l) (hP : P % l = v)
    (hn : n = 2 * P + C) (hk : k = t * P + x)
    (h1 : (2 * v + C) % l = 0) (h2 : (t * v + x) % l = 0) : ¬ Nat.Coprime n k := by
  have hPv : P ≡ v [MOD l] := by
    rw [← hP]; exact (Nat.mod_modEq P l).symm
  have e1 : n % l = 0 := by
    rw [hn, ← h1]; exact (hPv.mul_left 2).add_right C
  have e2 : k % l = 0 := by
    rw [hk, ← h2]; exact (hPv.mul_left t).add_right x
  exact Nat.not_coprime_of_dvd_of_dvd hl (Nat.dvd_of_mod_eq_zero e1) (Nat.dvd_of_mod_eq_zero e2)

/-- Row `t = 0` of the table (`x = 1, 2` are excluded by `2 < k`). -/
theorem excl_t0 (P n k e2 e1 y0 : ℕ)
    (h3 : P % 3 = 0) (h5 : P % 5 = 2) (h11 : P % 11 = 9) (h19 : P % 19 = 18)
    (h1259 : P % 1259 = 984)
    (hn : n = 2 * P + (3 ^ 66 + 3 ^ 42 + 3))
    (he2 : e2 ≤ 1) (he1 : e1 ≤ 1) (hy0 : y0 ≤ 2)
    (hk : k = e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 + 1)
    (hlow : 2 < k) : ¬ Nat.Coprime n k := by
  have hk' : k = 0 * P + (e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 + 1) := by rw [hk]; ring
  interval_cases e2 <;> interval_cases e1 <;> interval_cases y0
  · exact absurd hlow (by rw [hk]; norm_num)
  · exact absurd hlow (by rw [hk]; norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 0 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 5 2 P n k _ 0 _ (by norm_num) h5 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 11 9 P n k _ 0 _ (by norm_num) h11 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 0 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 5 2 P n k _ 0 _ (by norm_num) h5 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 1259 984 P n k _ 0 _ (by norm_num) h1259 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 0 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 19 18 P n k _ 0 _ (by norm_num) h19 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 5 2 P n k _ 0 _ (by norm_num) h5 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 0 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)

/-- Row `t = 1` of the table. -/
theorem excl_t1 (P n k e2 e1 y0 : ℕ)
    (h3 : P % 3 = 0) (h11 : P % 11 = 9) (h17 : P % 17 = 7) (h19 : P % 19 = 18)
    (h53 : P % 53 = 14)
    (hn : n = 2 * P + (3 ^ 66 + 3 ^ 42 + 3))
    (he2 : e2 ≤ 1) (he1 : e1 ≤ 1) (hy0 : y0 ≤ 2)
    (hk : k = P + e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 + 1) : ¬ Nat.Coprime n k := by
  have hk' : k = 1 * P + (e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 + 1) := by rw [hk]; ring
  interval_cases e2 <;> interval_cases e1 <;> interval_cases y0
  · exact not_coprime_of_res 19 18 P n k _ 1 _ (by norm_num) h19 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 11 9 P n k _ 1 _ (by norm_num) h11 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 1 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 53 14 P n k _ 1 _ (by norm_num) h53 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 17 7 P n k _ 1 _ (by norm_num) h17 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 1 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 17 7 P n k _ 1 _ (by norm_num) h17 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 53 14 P n k _ 1 _ (by norm_num) h53 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 1 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 11 9 P n k _ 1 _ (by norm_num) h11 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 19 18 P n k _ 1 _ (by norm_num) h19 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 1 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)

/-- Row `t = 2` of the table (`k = n - 2, n - 1` are excluded by `k + 2 < n`). -/
theorem excl_t2 (P n k e2 e1 y0 : ℕ)
    (h3 : P % 3 = 0) (h5 : P % 5 = 2) (h11 : P % 11 = 9) (h19 : P % 19 = 18)
    (h1259 : P % 1259 = 984)
    (hn : n = 2 * P + (3 ^ 66 + 3 ^ 42 + 3))
    (he2 : e2 ≤ 1) (he1 : e1 ≤ 1) (hy0 : y0 ≤ 2)
    (hk : k = 2 * P + e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 + 1)
    (hhigh : k + 2 < n) : ¬ Nat.Coprime n k := by
  have hk' : k = 2 * P + (e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 + 1) := by rw [hk]; ring
  interval_cases e2 <;> interval_cases e1 <;> interval_cases y0
  · exact not_coprime_of_res 5 2 P n k _ 2 _ (by norm_num) h5 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 19 18 P n k _ 2 _ (by norm_num) h19 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 2 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 1259 984 P n k _ 2 _ (by norm_num) h1259 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 5 2 P n k _ 2 _ (by norm_num) h5 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 2 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 11 9 P n k _ 2 _ (by norm_num) h11 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 5 2 P n k _ 2 _ (by norm_num) h5 hn hk' (by norm_num) (by norm_num)
  · exact not_coprime_of_res 3 0 P n k _ 2 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)
  · exfalso; clear h3 h5 h11 h19 h1259 hk'; norm_num at hk hn; omega
  · exfalso; clear h3 h5 h11 h19 h1259 hk'; norm_num at hk hn; omega
  · exact not_coprime_of_res 3 0 P n k _ 2 _ (by norm_num) h3 hn hk' (by norm_num) (by norm_num)

/-! ## Assembly -/

theorem excl (P n k t e2 e1 y0 : ℕ)
    (h3 : P % 3 = 0) (h5 : P % 5 = 2) (h11 : P % 11 = 9) (h17 : P % 17 = 7) (h19 : P % 19 = 18)
    (h53 : P % 53 = 14) (h1259 : P % 1259 = 984)
    (hn : n = 2 * P + (3 ^ 66 + 3 ^ 42 + 3))
    (ht : t ≤ 2) (he2 : e2 ≤ 1) (he1 : e1 ≤ 1) (hy0 : y0 ≤ 2)
    (hk : k = t * P + e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 + 1)
    (hlow : 2 < k) (hhigh : k + 2 < n) : ¬ Nat.Coprime n k := by
  interval_cases t
  · exact excl_t0 P n k e2 e1 y0 h3 h5 h11 h19 h1259 hn he2 he1 hy0
      (by rw [hk, Nat.zero_mul, Nat.zero_add]) hlow
  · exact excl_t1 P n k e2 e1 y0 h3 h11 h17 h19 h53 hn he2 he1 hy0
      (by rw [hk, Nat.one_mul])
  · exact excl_t2 P n k e2 e1 y0 h3 h5 h11 h19 h1259 hn he2 he1 hy0 hk hhigh

theorem N_pred (s : ℕ) : N s - 1 = 2 * 3 ^ Lx s + (3 ^ 66 + 3 ^ 42 + 2) := by
  rw [N_eq]; omega

theorem three_dvd_N (s : ℕ) : 3 ∣ N s := by
  have := N_mod9 s
  omega

theorem N_odd (s : ℕ) : Odd (N s) := by
  have := N_mod4 s
  exact Nat.odd_iff.mpr (by omega)

theorem N_ge (s : ℕ) : 2 * 3 ^ Lx s ≤ N s := Nat.le_add_right _ _

/-- The key fact: for `k` in `[3, N s - 3]` coprime to `N s`, `3 ∣ C(N s - 1, k - 1)`. -/
theorem three_dvd_choose_pred (s k : ℕ) (hlow : 2 < k) (hhigh : k + 2 < N s)
    (hcop : Nat.Coprime (N s) k) : 3 ∣ (N s - 1).choose (k - 1) := by
  by_contra h
  rw [N_pred] at h
  obtain ⟨t, e2, e1, y0, ht, he2, he1, hy0, hj⟩ := dangerous_form (Lx s) (k - 1) (Lx_ge s) h
  have hk : k = t * 3 ^ Lx s + e2 * 3 ^ 66 + e1 * 3 ^ 42 + y0 + 1 := by
    rw [← hj]; omega
  exact excl (3 ^ Lx s) (N s) k t e2 e1 y0 (pow3_mod3 s) (pow3_mod5 s) (pow3_mod11 s) (pow3_mod17 s)
    (pow3_mod19 s) (pow3_mod53 s) (pow3_mod1259 s) (N_eq s) ht he2 he1 hy0 hk hlow hhigh hcop

theorem nine_dvd_band (s k : ℕ) (hlow : 2 < k) (hhigh : k + 2 < N s)
    (hcop : Nat.Coprime (N s) k) : 9 ∣ (N s).choose k :=
  nine_dvd_choose (N s) k (by omega) (by omega) (three_dvd_N s) hcop
    (three_dvd_choose_pred s k hlow hhigh hcop)

theorem N_not_isPrimePow (s : ℕ) : ¬ IsPrimePow (N s) :=
  not_isPrimePow_of_mod9 (N s) (N_mod9 s) (by have := N_big s; omega)

theorem N_pred_not_isPrimePow (s : ℕ) : ¬ IsPrimePow (N s - 1) :=
  not_isPrimePow_of_mod4 (N s - 1) (by have := N_mod4 s; have := N_big s; omega)
    (by have := N_big s; omega)

theorem pe_N_le (s : ℕ) : pe (N s) ≤ N s - 2 :=
  pe_le_sub_two (N s) (by have := N_big s; omega) (N_not_isPrimePow s) (N_pred_not_isPrimePow s)

theorem p_prime_ne_three (n L : ℕ) (h1 : 2 * 3 ^ L ≤ n) (h2 : n < 3 ^ (L + 1)) :
    (p n).Prime ∧ p n ≠ 3 := by
  have hpos : 0 < 3 ^ L := pow_pos (by norm_num) L
  have hn : 2 ≤ n := by omega
  exact minFac_of_between (pe n) L (isPrimePow_pe n hn) (lt_pe_of_two_mul_le n L h1)
    (lt_of_le_of_lt (pe_le_self n) h2)

theorem nine_dvd_gcd (s : ℕ) : 9 ∣ (B₁ (N s)).gcd id := by
  apply nine_dvd_gcd_of_band
  intro k hk hcop
  obtain ⟨hlow, hhigh⟩ := band_bounds (N s) k (by have := N_big s; omega) (pe_N_le s) hk
  exact nine_dvd_band s k hlow hhigh hcop

theorem gcd_ne (s : ℕ) : (B₁ (N s)).gcd id ≠ N s * p (N s) := by
  obtain ⟨hp, hp3⟩ := p_prime_ne_three (N s) (Lx s) (N_ge s) (N_lt s)
  exact gcd_ne_of_nine_dvd (N s) (N_mod9 s) hp hp3 (nine_dvd_gcd s)

theorem N_mem (s : ℕ) :
    N s ∈ {n : ℕ | Odd n ∧ 2 < n ∧ ¬ IsPrimePow n ∧ (B₁ n).gcd id ≠ n * p n} :=
  ⟨N_odd s, by have := N_big s; omega, N_not_isPrimePow s, gcd_ne s⟩

theorem final : type_of% @OMA.S_odd_exceptions_coprime_central_band_binomial_gcd.main :=
  Set.infinite_of_injective_forall_mem N_injective N_mem

end OddExc

theorem OMA.solution : type_of% @OMA.S_odd_exceptions_coprime_central_band_binomial_gcd.main := by
  exact OddExc.final
