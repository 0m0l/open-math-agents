import OMAStatements.S_oeis_a192229

-- Reduction oeis-a192229.R1 of A192229 (record indices of A087669; claim: from 11 on they are prime).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Notation: b n k is the iteration of the statement, a n is A087669 (the least m with b n m an integer,
-- and 0 when there is none), IsRecord n means a n exceeds every earlier term.
--
-- What is proved here, with no gaps (inside main):
-- (a) Closed form. If 2 ^ (2 ^ i - 1) < n for every i < k, then
--       b n k = 2 ^ (2 ^ k) + 2 ^ (2 ^ k - 1) / n,
--     because every floor along the way is exactly 2 ^ (2 ^ i).
-- (b) Powers of two. a (2 ^ j) is at most the least K with j <= 2 ^ K - 1, so a (2 ^ j) <= s + 2
--     whenever j < 2 ^ (s + 2).
-- (c) For every odd s, m = 3 * 2 ^ (2 ^ s - 2) has a m >= s + 2.
-- (d) Hence no power of two 2 ^ j with j >= 2 is a record index.
-- (e) General witness. If m = 3 * 2 ^ e, the closed form holds up to step K (K >= 1, e <= 2 ^ K - 1) and
--     2 ^ (2 ^ K - 1 - e) is 7 or 8 (mod 9), then a m >= K + 1: b m k is not an integer for k <= K
--     (a factor 3 stays in the denominator), and b m (K + 1) is one, because with 2 ^ (2 ^ K) = 3w + 1 and
--     2 ^ (2 ^ K - 1 - e) = 9v + 6 + r (r = 1 or 2) one gets b m K = 3W + r/3 with W = w + v + 1, so
--     b m (K + 1) = (3W + r/3) * 3W = 9W^2 + rW.
-- (f) For every K >= 2 such an m exists with m <= 3 * 2 ^ (2 ^ (K - 1) - 1): take e = 2 ^ (K - 1) - 2 for even K
--     (then 2 ^ (2 ^ K - 1 - e) = 8 mod 9) and e = 2 ^ (K - 1) - 1 for odd K (then it is 7 mod 9).
-- (g) Consequence: if K >= 2, 3 * 2 ^ (2 ^ (K - 1) - 1) < n and a n <= K + 1, then n is not a record index
--     (whether n is even, odd, prime or composite). Since a n >= K + 1 for every n in
--     (2 ^ (2 ^ (K - 1) - 1), 2 ^ (2 ^ K - 1)] that is not a power of two, this settles every such n with the
--     smallest value a n = K + 1 that the closed form allows, once n > 3 * 2 ^ (2 ^ (K - 1) - 1).
--
-- Remaining steps (both carry the extra hypothesis that (g) does not apply):
--   H1: even n >= 11, not a power of two, with a n > K + 1 whenever K >= 2 and 3 * 2 ^ (2 ^ (K - 1) - 1) < n,
--       is not a record index;
--   H2: odd composite n >= 11 with the same property is not a record index.

namespace OMA.R_oeis_a192229_R1

/-- Even indices n ≥ 11 that are not powers of two, and whose value a n exceeds K + 1 for every K ≥ 2
with 3 * 2 ^ (2 ^ (K - 1) - 1) < n, are never record indices of A087669. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → 2 ∣ n → (∀ j : ℕ, n ≠ 2 ^ j) →
    (∀ K : ℕ, 2 ≤ K → 3 * 2 ^ (2 ^ (K - 1) - 1) < n → K + 1 < S_oeis_a192229.a n) →
    ¬ S_oeis_a192229.IsRecord n

/-- Odd composite indices n ≥ 11 whose value a n exceeds K + 1 for every K ≥ 2 with
3 * 2 ^ (2 ^ (K - 1) - 1) < n are never record indices of A087669. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → ¬ 2 ∣ n → ¬ n.Prime →
    (∀ K : ℕ, 2 ≤ K → 3 * 2 ^ (2 ^ (K - 1) - 1) < n → K + 1 < S_oeis_a192229.a n) →
    ¬ S_oeis_a192229.IsRecord n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192229.main := by
  intro hH1 hH2
  -- (a) closed form
  have closed : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, (∀ i < k, 2 ^ (2 ^ i - 1) < n) →
      S_oeis_a192229.b n k = (2 : ℚ) ^ (2 ^ k) + (2 : ℚ) ^ (2 ^ k - 1) / n := by
    intro n hn k
    induction k with
    | zero =>
      intro _
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [S_oeis_a192229.b]
      field_simp
      norm_num
      ring
    | succ k ih =>
      intro hk
      have hk' : 2 ^ (2 ^ k - 1) < n := hk k (Nat.lt_succ_self k)
      have hb := ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
      have hnpos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
      have hfr0 : (0 : ℚ) ≤ (2 : ℚ) ^ (2 ^ k - 1) / n := by positivity
      have hfr1 : (2 : ℚ) ^ (2 ^ k - 1) / n < 1 := by
        rw [div_lt_one hnpos]; exact_mod_cast hk'
      have hfl : ⌊S_oeis_a192229.b n k⌋ = (2 : ℤ) ^ (2 ^ k) := by
        rw [Int.floor_eq_iff, hb]; push_cast; constructor <;> linarith
      have e1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have e2 : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
        have := Nat.one_le_two_pow (n := k); omega
      show S_oeis_a192229.b n k * ((⌊S_oeis_a192229.b n k⌋ : ℤ) : ℚ) = _
      rw [hfl, hb, e2, e1, pow_add, pow_add]
      push_cast
      ring
  -- (b) powers of two: a (2^j) ≤ s + 2 when j < 2^(s+2)
  have powtwo : ∀ j s : ℕ, j < 2 ^ (s + 2) → S_oeis_a192229.a (2 ^ j) ≤ s + 2 := by
    intro j s hjs
    have hex : ∃ k : ℕ, j ≤ 2 ^ k - 1 := ⟨j, by have := Nat.lt_two_pow_self (n := j); omega⟩
    classical
    have hK := Nat.find_spec hex
    have hmin : ∀ i < Nat.find hex, 2 ^ (2 ^ i - 1) < 2 ^ j := by
      intro i hi
      have := Nat.find_min hex hi
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hcl := closed (2 ^ j) (Nat.one_le_two_pow) (Nat.find hex) hmin
    have hmem : Nat.find hex ∈ {m : ℕ | ∃ z : ℤ, S_oeis_a192229.b (2 ^ j) m = z} := by
      refine ⟨2 ^ (2 ^ Nat.find hex) + 2 ^ (2 ^ Nat.find hex - 1 - j), ?_⟩
      rw [hcl, show (2 : ℚ) ^ (2 ^ Nat.find hex - 1) = 2 ^ (2 ^ Nat.find hex - 1 - j) * 2 ^ j by
        rw [← pow_add]; congr 1; omega]
      push_cast
      field_simp
    have h1 : S_oeis_a192229.a (2 ^ j) ≤ Nat.find hex := Nat.sInf_le hmem
    have h2 : Nat.find hex ≤ s + 2 := Nat.find_min' hex (by omega)
    omega
  -- (c) witness family m = 3 * 2^(2^s - 2), s odd: a m ≥ s + 2
  have wit : ∀ s : ℕ, s % 2 = 1 → s + 2 ≤ S_oeis_a192229.a (3 * 2 ^ (2 ^ s - 2)) := by
    intro s hs
    have hs1 : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    set e := 2 ^ s - 2 with he
    set m := 3 * 2 ^ e with hm
    have hm1 : 1 ≤ m := by have := Nat.one_le_two_pow (n := e); omega
    have hlt : ∀ i < s + 1, 2 ^ (2 ^ i - 1) < m := by
      intro i hi
      have h2i : 2 ^ i ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 ^ (2 ^ i - 1) ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ < m := by rw [pow_succ, hm]; have := Nat.one_le_two_pow (n := e); omega
    have hmq : (m : ℚ) = 3 * 2 ^ e := by rw [hm]; push_cast; ring
    -- non-integrality for k ≤ s + 1
    have nonint : ∀ k ≤ s + 1, ∀ z : ℤ, S_oeis_a192229.b m k ≠ z := by
      intro k hk z hz
      rw [closed m hm1 k (fun i hi => hlt i (by omega)), hmq] at hz
      have hz' : ((2 ^ (2 ^ k - 1) : ℤ) : ℚ) = (((z - 2 ^ (2 ^ k)) * (3 * 2 ^ e) : ℤ) : ℚ) := by
        push_cast
        have h3 : (3 * 2 ^ e : ℚ) ≠ 0 := by positivity
        field_simp at hz
        linarith
      have hz'' := Int.cast_injective hz'
      have hd : (3 : ℤ) ∣ 2 ^ (2 ^ k - 1) := ⟨(z - 2 ^ (2 ^ k)) * 2 ^ e, by rw [hz'']; ring⟩
      have := Int.prime_three.dvd_of_dvd_pow hd
      norm_num at this
    -- integrality at k = s + 2
    set A : ℕ := 2 ^ (2 ^ (s + 1)) with hA
    set c : ℕ := 2 ^ (2 ^ s + 1) with hc
    have hA3 : A % 3 = 1 := by
      rw [hA, show 2 ^ (s + 1) = 2 * 2 ^ s by ring, pow_mul, Nat.pow_mod]; norm_num
    have hc9 : c % 9 = 8 := by
      obtain ⟨u, hu⟩ : ∃ u, s = 2 * u + 1 := ⟨s / 2, by omega⟩
      have h4 : 4 ^ u % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      obtain ⟨v, hv⟩ : ∃ v, 2 ^ s = 6 * v + 2 := by
        refine ⟨(4 ^ u - 1) / 3, ?_⟩
        rw [hu, pow_succ, pow_mul]; norm_num
        omega
      rw [hc, hv, show 6 * v + 2 + 1 = 6 * v + 3 by ring, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    obtain ⟨t, ht⟩ : ∃ t, c = 3 * t + 2 := ⟨c / 3, by omega⟩
    have hb1 : S_oeis_a192229.b m (s + 1) = (A : ℚ) + t + 2 / 3 := by
      rw [closed m hm1 (s + 1) hlt, hmq]
      have ee : 2 ^ (s + 1) - 1 = e + (2 ^ s + 1) := by rw [pow_succ]; omega
      have hc3 : (2 : ℚ) ^ (2 ^ s + 1) = 3 * t + 2 := by
        have : ((2 ^ (2 ^ s + 1) : ℕ) : ℚ) = ((3 * t + 2 : ℕ) : ℚ) := by rw [← hc, ht]
        push_cast at this; exact this
      rw [ee, pow_add (2 : ℚ) e (2 ^ s + 1), hc3, hA]
      push_cast
      field_simp
      ring
    have hfl : ⌊S_oeis_a192229.b m (s + 1)⌋ = (A : ℤ) + t := by
      rw [Int.floor_eq_iff, hb1]; push_cast; constructor <;> linarith
    obtain ⟨w, hw⟩ : ∃ w, A + t = 3 * w := ⟨(A + t) / 3, by omega⟩
    have hmem : s + 2 ∈ {k : ℕ | ∃ z : ℤ, S_oeis_a192229.b m k = z} := by
      refine ⟨(3 * w : ℤ) * (3 * w) + 2 * w, ?_⟩
      show S_oeis_a192229.b m (s + 1) * ((⌊S_oeis_a192229.b m (s + 1)⌋ : ℤ) : ℚ) = _
      have : (A : ℚ) + t = 3 * w := by exact_mod_cast hw
      rw [hfl, hb1]
      push_cast
      rw [this]
      ring
    have hne : ({k : ℕ | ∃ z : ℤ, S_oeis_a192229.b m k = z}).Nonempty := ⟨_, hmem⟩
    by_contra hcon
    have hlt2 : S_oeis_a192229.a m < s + 2 := by omega
    obtain ⟨z, hz⟩ := Nat.sInf_mem hne
    exact nonint (S_oeis_a192229.a m) (by omega) z hz
  -- (d) powers of two are not records
  have notrec : ∀ j : ℕ, 2 ≤ j → ¬ S_oeis_a192229.IsRecord (2 ^ j) := by
    intro j hj hrec
    have hL1 : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
    have hL2 : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
    have hL0 : 1 ≤ Nat.log 2 j := by
      by_contra h0
      have : Nat.log 2 j = 0 := by omega
      rw [this] at hL2; norm_num at hL2; omega
    obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℕ, s % 2 = 1 ∧ 2 ^ s ≤ j ∧ j < 2 ^ (s + 2) := by
      rcases Nat.mod_two_eq_zero_or_one (Nat.log 2 j) with h | h
      · refine ⟨Nat.log 2 j - 1, by omega, ?_, ?_⟩
        · exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hL1
        · rw [show Nat.log 2 j - 1 + 2 = Nat.log 2 j + 1 by omega]; exact hL2
      · refine ⟨Nat.log 2 j, h, hL1, ?_⟩
        exact lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hs2' : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm1 : 1 ≤ 3 * 2 ^ (2 ^ s - 2) := by have := Nat.one_le_two_pow (n := 2 ^ s - 2); omega
    have hmlt : 3 * 2 ^ (2 ^ s - 2) < 2 ^ j := by
      calc 3 * 2 ^ (2 ^ s - 2) < 2 ^ (2 ^ s - 2 + 2) := by
            rw [pow_add]; have := Nat.one_le_two_pow (n := 2 ^ s - 2); omega
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := hrec.2 _ hm1 hmlt
    have h2 := wit s hs
    have h3 := powtwo j s hs2
    omega
  -- (e) a general witness: m = 3 * 2 ^ e, closed form valid up to step K, 2 ^ (2 ^ K - 1 - e) = 7 or 8 (mod 9)
  have wit3 : ∀ K e : ℕ, 1 ≤ K → e ≤ 2 ^ K - 1 → (∀ i < K, 2 ^ (2 ^ i - 1) < 3 * 2 ^ e) →
      (2 ^ (2 ^ K - 1 - e) % 9 = 7 ∨ 2 ^ (2 ^ K - 1 - e) % 9 = 8) →
      K + 1 ≤ S_oeis_a192229.a (3 * 2 ^ e) := by
    intro K e hK he hlt h9
    have hm1 : 1 ≤ 3 * 2 ^ e := by have := Nat.one_le_two_pow (n := e); omega
    have hmq : ((3 * 2 ^ e : ℕ) : ℚ) = 3 * 2 ^ e := by push_cast; ring
    have nonint : ∀ k ≤ K, ∀ z : ℤ, S_oeis_a192229.b (3 * 2 ^ e) k ≠ z := by
      intro k hk z hz
      rw [closed _ hm1 k (fun i hi => hlt i (by omega)), hmq] at hz
      have hz' : ((2 ^ (2 ^ k - 1) : ℤ) : ℚ) = (((z - 2 ^ (2 ^ k)) * (3 * 2 ^ e) : ℤ) : ℚ) := by
        push_cast
        have h3 : (3 * 2 ^ e : ℚ) ≠ 0 := by positivity
        field_simp at hz
        linarith
      have hz'' := Int.cast_injective hz'
      have hd : (3 : ℤ) ∣ 2 ^ (2 ^ k - 1) := ⟨(z - 2 ^ (2 ^ k)) * 2 ^ e, by rw [hz'']; ring⟩
      have := Int.prime_three.dvd_of_dvd_pow hd
      norm_num at this
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ (2 ^ K) = 3 * w + 1 := by
      have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : 2 ^ (2 ^ K) % 3 = 1 := by rw [h2K, pow_mul, Nat.pow_mod]; norm_num
      exact ⟨2 ^ (2 ^ K) / 3, by omega⟩
    obtain ⟨v, r, hr, hv⟩ : ∃ v r : ℕ, (r = 1 ∨ r = 2) ∧ 2 ^ (2 ^ K - 1 - e) = 9 * v + 6 + r := by
      rcases h9 with h | h
      · exact ⟨2 ^ (2 ^ K - 1 - e) / 9, 1, Or.inl rfl, by omega⟩
      · exact ⟨2 ^ (2 ^ K - 1 - e) / 9, 2, Or.inr rfl, by omega⟩
    have hb1 : S_oeis_a192229.b (3 * 2 ^ e) K = (3 * ((w + v + 1 : ℕ) : ℚ)) + r / 3 := by
      rw [closed _ hm1 K hlt, hmq]
      have ee : 2 ^ K - 1 = (2 ^ K - 1 - e) + e := by omega
      have hwq : (2 : ℚ) ^ (2 ^ K) = 3 * w + 1 := by exact_mod_cast hw
      have hvq : (2 : ℚ) ^ (2 ^ K - 1 - e) = 9 * v + 6 + r := by exact_mod_cast hv
      rw [ee, pow_add, hwq, hvq]
      push_cast
      field_simp
      ring
    have hr0 : (0 : ℚ) < r := by rcases hr with h | h <;> rw [h] <;> norm_num
    have hr3 : (r : ℚ) < 3 := by rcases hr with h | h <;> rw [h] <;> norm_num
    have hfl : ⌊S_oeis_a192229.b (3 * 2 ^ e) K⌋ = 3 * ((w + v + 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff, hb1]; push_cast
      constructor <;> linarith
    have hmem : K + 1 ∈ {k : ℕ | ∃ z : ℤ, S_oeis_a192229.b (3 * 2 ^ e) k = z} := by
      refine ⟨9 * ((w + v + 1 : ℕ) : ℤ) * ((w + v + 1 : ℕ) : ℤ) + r * ((w + v + 1 : ℕ) : ℤ), ?_⟩
      show S_oeis_a192229.b (3 * 2 ^ e) K * ((⌊S_oeis_a192229.b (3 * 2 ^ e) K⌋ : ℤ) : ℚ) = _
      rw [hfl, hb1]
      push_cast
      ring
    have hne : ({k : ℕ | ∃ z : ℤ, S_oeis_a192229.b (3 * 2 ^ e) k = z}).Nonempty := ⟨_, hmem⟩
    by_contra hcon
    obtain ⟨z, hz⟩ := Nat.sInf_mem hne
    exact nonint (S_oeis_a192229.a (3 * 2 ^ e)) (by omega) z hz
  -- (f) for every K ≥ 2 there is m ≤ 3 * 2 ^ (2 ^ (K - 1) - 1) with a m ≥ K + 1
  have witK : ∀ K : ℕ, 2 ≤ K → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 * 2 ^ (2 ^ (K - 1) - 1) ∧
      K + 1 ≤ S_oeis_a192229.a m := by
    intro K hK
    have pm9 : ∀ x : ℕ, 2 ^ x % 9 = 2 ^ (x % 6) % 9 := by
      intro x
      conv_lhs => rw [← Nat.div_add_mod x 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have pm6 : ∀ y : ℕ, 2 ^ (2 * y + 1) % 6 = 2 ∧ 2 ^ (2 * y + 2) % 6 = 4 := by
      intro y
      induction y with
      | zero => norm_num
      | succ y ih =>
        constructor
        · rw [show 2 * (y + 1) + 1 = 2 * y + 1 + 2 by ring, pow_add]; omega
        · rw [show 2 * (y + 1) + 2 = 2 * y + 2 + 2 by ring, pow_add]; omega
    have hK1 : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
    have hx2 : 2 ≤ 2 ^ (K - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : ∀ e, 2 ^ (K - 1) - 2 ≤ e → ∀ i < K, 2 ^ (2 ^ i - 1) < 3 * 2 ^ e := by
      intro e he i hi
      have h2i : 2 ^ i ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 ^ (2 ^ i - 1) ≤ 2 ^ (2 ^ (K - 1) - 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ < 3 * 2 ^ (2 ^ (K - 1) - 2) := by
            rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ (K - 1) - 2); omega
        _ ≤ 3 * 2 ^ e := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) he)
    rcases Nat.even_or_odd K with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine ⟨3 * 2 ^ (2 ^ (K - 1) - 2), ?_, ?_, ?_⟩
      · have := Nat.one_le_two_pow (n := 2 ^ (K - 1) - 2); omega
      · exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) (by omega))
      · apply wit3 K _ (by omega) (by omega) (hlt _ le_rfl)
        right
        have ht : 2 ^ K - 1 - (2 ^ (K - 1) - 2) = 2 ^ (K - 1) + 1 := by omega
        have h6 : 2 ^ (K - 1) % 6 = 2 := by
          have := (pm6 (y - 1)).1
          rwa [show 2 * (y - 1) + 1 = K - 1 by omega] at this
        rw [ht, pm9, show (2 ^ (K - 1) + 1) % 6 = 3 by omega]; norm_num
    · refine ⟨3 * 2 ^ (2 ^ (K - 1) - 1), ?_, le_rfl, ?_⟩
      · have := Nat.one_le_two_pow (n := 2 ^ (K - 1) - 1); omega
      · apply wit3 K _ (by omega) (by omega) (hlt _ (by omega))
        left
        have ht : 2 ^ K - 1 - (2 ^ (K - 1) - 1) = 2 ^ (K - 1) := by omega
        have h6 : 2 ^ (K - 1) % 6 = 4 := by
          have := (pm6 (y - 1)).2
          rwa [show 2 * (y - 1) + 2 = K - 1 by omega] at this
        rw [ht, pm9, h6]; norm_num
  -- (g) consequence: if 3 * 2 ^ (2 ^ (K - 1) - 1) < n and a n ≤ K + 1 (K ≥ 2), n is not a record index
  have notrecB : ∀ n K : ℕ, 2 ≤ K → 3 * 2 ^ (2 ^ (K - 1) - 1) < n → S_oeis_a192229.a n ≤ K + 1 →
      ¬ S_oeis_a192229.IsRecord n := by
    intro n K hK hn ha hrec
    obtain ⟨m, hm1, hm2, hm3⟩ := witK K hK
    have := hrec.2 m hm1 (by omega)
    omega
  intro n hn hrec
  by_contra hp
  by_cases hB : ∀ K : ℕ, 2 ≤ K → 3 * 2 ^ (2 ^ (K - 1) - 1) < n → K + 1 < S_oeis_a192229.a n
  · by_cases h2 : 2 ∣ n
    · by_cases hpow : ∃ j : ℕ, n = 2 ^ j
      · obtain ⟨j, rfl⟩ := hpow
        have hj : 2 ≤ j := by
          by_contra hj
          interval_cases j <;> norm_num at hn
        exact notrec j hj hrec
      · exact hH1 n hn h2 (fun j hj => hpow ⟨j, hj⟩) hB hrec
    · exact hH2 n hn h2 hp hB hrec
  · obtain ⟨K, hK, hKn, hKa⟩ : ∃ K : ℕ, 2 ≤ K ∧ 3 * 2 ^ (2 ^ (K - 1) - 1) < n ∧
        S_oeis_a192229.a n ≤ K + 1 := by
      by_contra hc
      exact hB (fun K hK hKn => by
        by_contra h
        exact hc ⟨K, hK, hKn, by omega⟩)
    exact notrecB n K hK hKn hKa hrec

end OMA.R_oeis_a192229_R1
