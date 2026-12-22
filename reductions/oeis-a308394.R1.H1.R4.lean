import OMAReductions.R_oeis_a308394_R1


/-
# A308394 `R1.H1`: the residue branches that survive, and everything else deleted

Informal target (Bennett): the only positive integers with two representations `m^k - m` over prime
`m` are `6 = 2^3-2 = 3^2-3` and `2184 = 3^7-3 = 13^3-13`.  `OMA.S_oeis_a308394.main` states this;
`reductions/oeis-a308394.R1.lean` reduces it to two open steps, and the base-two one is

  `R1.H1`:  no prime `q ≡ 3 (mod 8)` admits `r, s, h` with `h > 1`, `r > 0`, `s > 0`,
            `2^r = q h + 1` and `q^s = 2 h + 1`.

**`R1.H1` is open** (a Pillai-type equation; Bennett, Canad. J. Math. 53 (2001) 897-922).  This file
does not prove it: it reduces it to the **two residue branches that survive** an exhaustive
elementary case analysis, and decides these families outright:

  1. `q = 3`                                   -- `q_three_case`
  2. `r` odd                                   -- `r_odd_case`
  3. `s = 1`                                   -- `s_ne_one`
  4. `s = 3`                                   -- `s_ne_three`
  5. every `(q mod 24, r mod 4, s mod 4)` class except two  -- `q_cases` + `five_cases`

The two survivors are

  * `H1` -- `q ≡ 91 (mod 120)`, `r ≡ 0 (mod 4)`, `5 ∣ h`, `s` odd `≥ 5`;
  * `H2` -- `q ≡ 43 (mod 120)`, `r ≡ 2 (mod 4)`, `s ≡ 1 (mod 4)` (so `s ≥ 5`).

`H1` and `H2` are the two hypotheses of this reduction: they are *assumed*, not proved here.  Both are
stated with the further *derived* invariants `s < r`, `q - 2 ∣ 2^(r-s) - 1` and
`q ∣ 2^(r/2) - 1 ∨ q ∣ 2^(r/2) + 1` (`invariants`), so each hypothesis is strictly narrower than the
corresponding branch of `R1.H1`: neither is a restatement of it.  `main` recovers `R1.H1` from them.

The infinite family `q = c^2 + 2` is **not** decided here; it is decided by
`reductions/oeis-a308394.R1.H1.R2.lean` (lemma `square_gap` / `square_gap_mod_four`) and carried in
`.R3.lean`, neither of which has an `olean` on this box, and neither is needed for the split below.

Provenance of the reused proofs (same problem, this swarm's earlier teams; restated here verbatim
because those modules have no `olean` on this box, so their lemmas cannot be imported):
  * odd `r` -- `reductions/oeis-a308394.R1.H1.R2.lean`, lemma `r_odd_case`;
  * `s = 1` -- `reductions/oeis-a308394.R1.H1.R3.lean`, lemma `s_ne_one` (also in
    `proofs/oeis-a308394.R1.H1.lean` of 2026-12-06, namespace `A308394H1`);
  * `q = 3` -- the difference-of-squares argument recorded in the problem brief on 2026-12-01
    (`.oma/briefs/oeis-a308394.txt`, note of the release that first found it);
  * `q_cases` and the modulo-five split `five_cases` -- `proofs/oeis-a308394.R1.H1.lean` of
    2026-12-06 (namespaces `A308394H1`), which is the merged form of that team's scratch files
    `lean/QCases.lean` and `lean/FiveCases.lean`;
  * `s ≠ 3` -- same file, namespace `A308394H1Three`;
  * the invariants `s < r`, `q - 2 ∣ 2^(r-s) - 1`, `q ∣ 2^(r/2) - 1 ∨ q ∣ 2^(r/2) + 1` -- same file,
    namespace `A308394H1Inv`; the team's notes are `/home/bimrose2/oma-swarm/notes/oeis-a308394.R1.H1.md`.

References: M. Bennett, Canad. J. Math. 53 (2001) 897-922 (at most one nontrivial solution of
`q^b - 2^a = q - 2` per `q`, a counting statement only); Mackenzie, INTEGERS 18 (2018) A33
(`s in {3,...,13}` is impossible when `s | r` and `gcd(q-1,s) <= 2`); the Euler/Nagell/Skinner
literature on `q^2 - 2^a = q - 2` behind the `s = 1` case.
-/

/- Residual base-two case of Bennett's A308394 statement.  The elementary
parity argument below is adapted from
`reductions/oeis-a308394.R1.H1.R2.lean` (same repository, 2026-12-06). -/

namespace OMA.R_oeis_a308394_R1_H1_R4

theorem r_odd_case {q r s h : ℕ} (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r) (hs : 0 < s)
    (hro : r % 2 = 1) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : False := by
  have hq3 : 3 ≤ q := by omega
  have hq2 : q % 2 = 1 := by omega
  have hq4 : q % 4 = 3 := by omega
  obtain ⟨aa, hqeq⟩ : ∃ aa, q = 2 * aa + 1 := ⟨q / 2, by omega⟩
  have h2even : 2 ^ r % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hqh : q * h = 2 ^ r - 1 := by omega
  have hhpar : h % 2 = 1 := by
    have hexp : q * h = 2 * (aa * h) + h := by rw [hqeq]; ring
    omega
  obtain ⟨b, hb⟩ : ∃ b, h = 2 * b + 1 := ⟨h / 2, by omega⟩
  have hqs4 : q ^ s % 4 = 3 := by
    have hexp : q ^ s = 4 * b + 3 := by omega
    rw [hexp]; omega
  have hq2sq : q ^ 2 % 4 = 1 := by
    have hexp : q ^ 2 = 4 * (aa * aa) + 4 * aa + 1 := by rw [hqeq]; ring
    rw [hexp]; omega
  have hspar : s % 2 = 1 := by
    by_contra hcon
    have hse : s % 2 = 0 := by omega
    obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
    have h1 : q ^ s % 4 = 1 := by
      rw [hu, pow_mul, Nat.pow_mod, hq2sq]; norm_num
    omega
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t := ⟨(s + 1) / 2, by omega⟩
  have ht1 : 1 ≤ t := by omega
  have hmain : q ^ (s + 1) = 2 ^ (r + 1) + q - 2 := by
    have h1 : q ^ (s + 1) = q * q ^ s := by rw [pow_succ']
    have h2 : q * q ^ s = q * (2 * h + 1) := by rw [e']
    have h3 : q * (2 * h + 1) = 2 * (q * h) + q := by ring
    have h4 : 2 * (2 ^ r - 1) = 2 ^ (r + 1) - 2 := by rw [pow_succ]; omega
    rw [h1, h2, h3, hqh, h4]; omega
  -- `r` odd makes `r + 1` even, so the power of two is a square
  obtain ⟨m, hm⟩ : ∃ m, r + 1 = 2 * m := ⟨(r + 1) / 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have ht2 : t * 2 = s + 1 := by omega
  have hm2 : m * 2 = r + 1 := by omega
  have hsq : (q ^ t) ^ 2 - (2 ^ m) ^ 2 = q - 2 := by
    rw [← pow_mul, ← pow_mul, ht2, hm2, hmain]
    omega
  have hfac : (q ^ t - 2 ^ m) * (q ^ t + 2 ^ m) = q - 2 := by
    rw [Nat.mul_comm (q ^ t - 2 ^ m) (q ^ t + 2 ^ m), ← Nat.sq_sub_sq (q ^ t) (2 ^ m)]
    exact hsq
  have hqpos2 : 0 < q - 2 := by omega
  have hdiv : q ^ t + 2 ^ m ∣ q - 2 := ⟨q ^ t - 2 ^ m, by rw [Nat.mul_comm]; exact hfac.symm⟩
  have hle : q ^ t + 2 ^ m ≤ q - 2 := Nat.le_of_dvd hqpos2 hdiv
  have hbig : q + 2 ≤ q ^ t + 2 ^ m := by
    have h1 : q ≤ q ^ t := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  omega

/-- `r % 2 = 0`: the exponent `r` is even (from `r_odd_case`). -/

lemma r_even {q r s h : ℕ} (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r)
    (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : r % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one r with h2 | h2
  · exact h2
  · exact (r_odd_case hq8 hh hr hs h2 e e').elim

/-! ### Small power-modulo tools -/

/-- `16 ^ k ≡ 1 (mod 5)`: the engine behind "the order of `2` modulo `5` is `4`". -/
lemma sixteen_pow_mod_five (k : ℕ) : 16 ^ k % 5 = 1 := by
  induction k with
  | zero => norm_num
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

/-- `9 ^ k ≡ 1 (mod 8)`: the engine behind "the order of `3` modulo `8` is `2`". -/
lemma nine_pow_mod_eight (k : ℕ) : 9 ^ k % 8 = 1 := by
  induction k with
  | zero => norm_num
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

/-- `4 ∣ r` implies `2 ^ r ≡ 1 (mod 5)`. -/
lemma two_pow_mod_five {r : ℕ} (hr4 : r % 4 = 0) : 2 ^ r % 5 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, r = 4 * k := ⟨r / 4, by omega⟩
  rw [hk, pow_mul]
  simpa using sixteen_pow_mod_five k

/-- `3 ≤ r` implies `2 ^ r ≡ 0 (mod 8)`. -/
lemma two_pow_mod_eight {r : ℕ} (hr3 : 3 ≤ r) : 2 ^ r % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  rw [hk, pow_add, Nat.mul_mod, show (2 : ℕ) ^ 3 = 8 by norm_num]
  norm_num

/-- `2 ^ a ≡ 1 (mod 5)` forces `4 ∣ a`. -/
lemma four_dvd_of_two_pow_mod_five {a : ℕ} (h : 2 ^ a % 5 = 1) : a % 4 = 0 := by
  have hdec : 2 ^ a = 2 ^ (4 * (a / 4) + a % 4) := by rw [Nat.div_add_mod]
  rw [hdec, pow_add, pow_mul, Nat.mul_mod, show (2 : ℕ) ^ 4 = 16 by norm_num,
    sixteen_pow_mod_five, one_mul, Nat.mod_mod] at h
  have hlt : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hcases : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact h0
  · rw [h1] at h; norm_num at h
  · rw [h2] at h; norm_num at h
  · rw [h3] at h; norm_num at h

/-- `3 ^ a ≡ 3 (mod 8)` forces `a` odd. -/
lemma odd_of_three_pow_mod_eight {a : ℕ} (h : 3 ^ a % 8 = 3) : a % 2 = 1 := by
  have hdec : 3 ^ a = 3 ^ (2 * (a / 2) + a % 2) := by rw [Nat.div_add_mod]
  rw [hdec, pow_add, pow_mul, Nat.mul_mod, show (3 : ℕ) ^ 2 = 9 by norm_num,
    nine_pow_mod_eight, one_mul, Nat.mod_mod] at h
  have hlt : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hcases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0] at h; norm_num at h
  · exact h1

/-! ### Constraints valid for the whole `H1` problem -/

/-- In `H1` one always has `r ≥ 3`: `r = 1` gives `q * h = 1` and `r = 2` gives `q * h = 3`,
both impossible for `q ≥ 2`, `h ≥ 2`. -/
lemma three_le_r {q r h : ℕ} (hq : q.Prime) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) : 3 ≤ r := by
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · have hq2 : 2 ≤ q := hq.two_le
    have hh2 : 2 ≤ h := by omega
    have h4 : 4 ≤ q * h := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ q * h := Nat.mul_le_mul hq2 hh2
    interval_cases r <;> norm_num at e <;> omega
  · exact h3

/-- In `H1`, `h ≡ 5 (mod 8)`. -/
lemma h_mod_eight {q r h : ℕ} (hq8 : q % 8 = 3) (hr3 : 3 ≤ r)
    (e : 2 ^ r = q * h + 1) : h % 8 = 5 := by
  have h2r : 2 ^ r % 8 = 0 := two_pow_mod_eight hr3
  have hqh : q * h % 8 = 7 := by
    have h1 : (q * h + 1) % 8 = 0 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq8] at hqh
  have hlt : h % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hcases : h % 8 = 0 ∨ h % 8 = 1 ∨ h % 8 = 2 ∨ h % 8 = 3 ∨
      h % 8 = 4 ∨ h % 8 = 5 ∨ h % 8 = 6 ∨ h % 8 = 7 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [h0] at hqh; norm_num at hqh
  · rw [h1] at hqh; norm_num at hqh
  · rw [h2] at hqh; norm_num at hqh
  · rw [h3] at hqh; norm_num at hqh
  · rw [h4] at hqh; norm_num at hqh
  · exact h5
  · rw [h6] at hqh; norm_num at hqh
  · rw [h7] at hqh; norm_num at hqh

/-- **`s` is odd throughout `H1`.**  This is the constraint that removes the
`q ≡ 2 (mod 5), r ≡ 0 (mod 4)` residual family. -/
lemma s_odd {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : s % 2 = 1 := by
  have hr3 : 3 ≤ r := three_le_r hq hh hr e
  have hh8 : h % 8 = 5 := h_mod_eight hq8 hr3 e
  have hrhs : (2 * h + 1) % 8 = 3 := by omega
  have hqs : q ^ s % 8 = 3 := by rw [e']; exact hrhs
  rw [Nat.pow_mod, hq8] at hqs
  exact odd_of_three_pow_mod_eight hqs

/-! ### The corrected residual `r0` constraint -/

/-- **Residual `r0` (`q ≡ 1 (mod 5)`, `r ≡ 0 (mod 4)`) forces `5 ∣ h`.**  `r ≡ 0 (mod 4)`
gives `2 ^ r ≡ 1 (mod 5)`; `2 ^ r = q * h + 1` then gives `q * h ≡ 0 (mod 5)`, and `q ≡ 1` is
invertible modulo `5`. -/
lemma residual_r0_five {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1)
    (hq24 : q % 24 = 19) (hq5 : q % 5 = 1) (hr4 : r % 4 = 0) : 5 ∣ h := by
  have h2r : 2 ^ r % 5 = 1 := two_pow_mod_five hr4
  have hqh : q * h % 5 = 0 := by
    have h1 : (q * h + 1) % 5 = 1 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq5, one_mul, Nat.mod_mod] at hqh
  exact ⟨h / 5, by omega⟩

/-- The case `q = 3`. -/
lemma q_three_case {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1)
    (hq3 : q = 3) : False := by
  subst hq3
  -- ## Step 1: `h` is odd (since `2 ^ r` is even and `r > 0`).
  have hhodd : Odd h := by
    have h2even : Even (2 ^ r) := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ]
      exact ⟨2 ^ k, by ring⟩
    rw [e] at h2even
    have h3h : Odd (3 * h) := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h2even)
    exact (Nat.odd_mul.mp h3h).2
  -- ## Step 2: `s` is odd (`3 ^ s = 2 * h + 1 ≡ 3 (mod 4)`).
  have hso : Odd s := by
    have h3s : 3 ^ s % 4 = 3 := by
      obtain ⟨k, hk⟩ := hhodd
      rw [e', hk]
      omega
    by_contra hcon
    have hse : Even s := Nat.not_odd_iff_even.mp hcon
    obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hse
    have hsub : 3 ^ s = 9 ^ m := by
      rw [hm, pow_mul]
      norm_num
    rw [hsub] at h3s
    have h9 : 9 ≡ 1 [MOD 4] := by decide
    have h9m : 9 ^ m ≡ 1 ^ m [MOD 4] := Nat.ModEq.pow m h9
    have hone : 9 ^ m % 4 = 1 := by simpa [Nat.ModEq] using h9m
    omega
  -- ## Step 3: write `s + 1 = 2 * t` and clear denominators.
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t := by
    obtain ⟨k, hk⟩ := hso
    exact ⟨k + 1, by omega⟩
  have htpos : 0 < t := by omega
  have hmain : 3 ^ (s + 1) = 2 ^ (r + 1) + 1 := by
    have h3h : 3 * h = 2 ^ r - 1 := by omega
    have h1 : 3 ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
    have h2 : 3 * (2 * h + 1) = 2 * (3 * h) + 3 := by ring
    have h4 : 2 * (2 ^ r - 1) + 3 = 2 ^ (r + 1) + 1 := by rw [pow_succ]; omega
    rw [h1, e', h2, h3h, h4]
  have hts : t + t = s + 1 := by omega
  have hsq : (3 ^ t) ^ 2 = 2 ^ (r + 1) + 1 := by
    rw [pow_two, ← pow_add, hts, hmain]
  -- ## Step 4: difference of squares.
  have hx : (3 ^ t) ^ 2 - 1 = 2 ^ (r + 1) := by omega
  have hfac : (3 ^ t + 1) * (3 ^ t - 1) = 2 ^ (r + 1) := by
    rw [← sq_tsub_sq (3 ^ t) 1]
    simpa using hx
  have htodd : Odd (3 ^ t) := (Nat.odd_pow_iff (by omega : t ≠ 0)).mpr (by norm_num)
  have hone_odd : Odd (1 : ℕ) := by norm_num
  have ha_even : Even (3 ^ t - 1) := htodd.tsub_odd hone_odd
  have hb_even : Even (3 ^ t + 1) := htodd.add_odd hone_odd
  have hpa : 3 ^ t - 1 ∣ 2 ^ (r + 1) := ⟨3 ^ t + 1, by rw [mul_comm]; exact hfac.symm⟩
  have hpb : 3 ^ t + 1 ∣ 2 ^ (r + 1) := ⟨3 ^ t - 1, hfac.symm⟩
  -- ## Step 5: both factors are powers of two, and the smaller one is `2`.
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp hpa
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp hpb
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with hi0 | hip
    · exfalso
      rw [hi0, pow_zero] at hi
      have hnot : ¬ Even (1 : ℕ) := by simp
      rw [hi] at ha_even
      exact hnot ha_even
    · exact hip
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · exfalso
      rw [hj0, pow_zero] at hj
      have hnot : ¬ Even (1 : ℕ) := by simp
      rw [hj] at hb_even
      exact hnot hb_even
    · exact hjp
  have hlt : 3 ^ t - 1 < 3 ^ t + 1 :=
    (Nat.sub_le (3 ^ t) 1).trans_lt (Nat.lt_add_of_pos_right (by norm_num : 0 < 1))
  have hji : i < j := by
    have h' : 2 ^ i < 2 ^ j := by rw [← hi, ← hj]; exact hlt
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h'
  have hieq1 : i = 1 := by
    by_contra hne
    have hge : 2 ≤ i := by omega
    have hgej : 3 ≤ j := by omega
    have h2j : 2 ^ j % 4 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [hk, pow_add]
      norm_num
    have h2i : 2 ^ i % 4 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      rw [hk, pow_add]
      norm_num
    have h2i_eq : 2 ^ j = 2 ^ i + 2 := by omega
    have hcontra : (2 ^ i + 2) % 4 = 2 := by omega
    rw [← h2i_eq] at hcontra
    omega
  -- ## Step 6: collapse to `t = 1`, `s = 1`, `h = 1`.
  have h3t : 3 ^ t = 3 := by
    have h2 : 3 ^ t - 1 = 2 := by rw [hi, hieq1]; norm_num
    omega
  have ht1 : t = 1 := by
    by_contra hne
    have hge : 2 ≤ t := by omega
    have hle : 3 ^ 2 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) hge
    rw [h3t] at hle
    norm_num at hle
  have hs1 : s = 1 := by omega
  have hh1 : 2 * h + 1 = 3 := by
    rw [← e', hs1]
    norm_num
  omega

/-- Modulo three, the prime is either three or `19 (mod 24)`. -/
lemma q_cases {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) :
    q = 3 ∨ q % 24 = 19 := by
  have hq2 : q % 2 = 1 := by omega
  have hq4 : q % 4 = 3 := by omega
  have hr2 : r % 2 = 0 := r_even hq8 hh hr hs e e'
  have h24 : q % 24 = 3 ∨ q % 24 = 11 ∨ q % 24 = 19 := by omega
  rcases h24 with h3 | h11 | h19
  · -- `3 ∣ q`, so primality forces `q = 3`
    left
    have h3dvd : 3 ∣ q := by omega
    exact (Nat.Prime.dvd_iff_eq hq (by norm_num)).mp h3dvd
  · -- `q ≡ 11 (mod 24)`: `3 ∣ h` from `r` even, and `s` odd from `q ^ s ≡ 3 (mod 4)`
    exfalso
    have hq3 : q % 3 = 2 := by omega
    -- `q` is odd, hence `h` is odd since `q * h = 2 ^ r - 1`
    obtain ⟨aa, hqeq⟩ : ∃ aa, q = 2 * aa + 1 := ⟨q / 2, by omega⟩
    have hqh : q * h = 2 ^ r - 1 := by omega
    have h2even : 2 ^ r % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ]; omega
    have hhpar : h % 2 = 1 := by
      have hexp : q * h = 2 * (aa * h) + h := by rw [hqeq]; ring
      omega
    -- `r` even and positive gives `2 ^ r ≡ 1 (mod 3)`, hence `3 ∣ h`
    have h2r3 : 2 ^ r % 3 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
      rw [hk, pow_mul, Nat.pow_mod]
      norm_num
    have hqh3 : (q * h) % 3 = 0 := by omega
    have h3h : 3 ∣ h := by
      have h3qh : 3 ∣ q * h := Nat.dvd_of_mod_eq_zero hqh3
      rcases (Nat.prime_three.dvd_mul).mp h3qh with h3q | h3h
      · exfalso
        have hq3zero : q % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3q
        omega
      · exact h3h
    have hh3 : h % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3h
    -- `s` is odd, because `q ^ s = 2 * h + 1 ≡ 3 (mod 4)` while `q ≡ 3 (mod 4)`
    have hqs4 : q ^ s % 4 = 3 := by
      have hexp : q ^ s = 2 * h + 1 := e'
      omega
    have hq2sq : q ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod, hq4]
    have hspar : s % 2 = 1 := by
      by_contra hcon
      have hse : s % 2 = 0 := by omega
      obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
      have h1 : q ^ s % 4 = 1 := by
        rw [hu, pow_mul, Nat.pow_mod, hq2sq]; norm_num
      omega
    -- `q ^ s ≡ 2 (mod 3)`, contradicting `q ^ s = 2 * h + 1 ≡ 1 (mod 3)`
    obtain ⟨u, hu⟩ : ∃ u, s = 2 * u + 1 := ⟨s / 2, by omega⟩
    have hqsq3 : q ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, hq3]
    have hqs3 : q ^ s % 3 = 2 := by
      have h1 : q ^ s = (q ^ 2) ^ u * q := by
        rw [hu, pow_add, pow_mul]; simp
      have h2q : (q ^ 2) ^ u % 3 = 1 := by
        rw [Nat.pow_mod, hqsq3]
        simp
      calc q ^ s % 3 = ((q ^ 2) ^ u * q) % 3 := by rw [h1]
        _ = ((q ^ 2) ^ u % 3) * (q % 3) % 3 := by rw [Nat.mul_mod]
        _ = 2 := by rw [h2q, hq3]
    have hqs3' : (2 * h + 1) % 3 = 1 := by omega
    omega
  · right
    exact h19
/-- A modulo-five refinement on the branch `q % 24 = 19`. -/
lemma five_cases {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3)
    (hh : 1 < h) (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) (hq24 : q % 24 = 19) (hr2 : r % 2 = 0) :
    (q % 5 = 1 ∧ r % 4 = 0) ∨ (q % 5 = 3 ∧ r % 4 = 2 ∧ s % 4 = 1) := by
  have hq4 : q % 4 = 3 := by omega
  -- `2 ^ r` is even, hence `h` is odd.
  obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h2r_mod2 : 2 ^ r % 2 = 0 := by
    rw [hk, pow_succ]
    omega
  have hqh : q * h = 2 ^ r - 1 := by omega
  obtain ⟨aa, hqeq⟩ : ∃ aa, q = 2 * aa + 1 := ⟨q / 2, by omega⟩
  have hhpar : h % 2 = 1 := by
    have hexp : q * h = 2 * (aa * h) + h := by rw [hqeq]; ring
    omega
  obtain ⟨b, hb⟩ : ∃ b, h = 2 * b + 1 := ⟨h / 2, by omega⟩
  -- `q ^ s = 2 * h + 1 ≡ 3 (mod 4)` and `q ≡ 3 (mod 4)`, so `s` is odd.
  have hqs4 : q ^ s % 4 = 3 := by
    have hexp : q ^ s = 4 * b + 3 := by rw [e', hb]; ring
    rw [hexp]; omega
  have hq2sq : q ^ 2 % 4 = 1 := by
    have hexp : q ^ 2 = 4 * (aa * aa) + 4 * aa + 1 := by rw [hqeq]; ring
    rw [hexp]; omega
  have hspar : s % 2 = 1 := by
    by_contra hcon
    have hse : s % 2 = 0 := by omega
    obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
    have h1 : q ^ s % 4 = 1 := by
      rw [hu, pow_mul, Nat.pow_mod, hq2sq]
      norm_num
    omega
  -- Combined equation.
  have hmain : q ^ (s + 1) + 2 = 2 ^ (r + 1) + q := by
    have h1 : q ^ (s + 1) = q * q ^ s := by rw [pow_succ']
    have h2 : q * q ^ s = q * (2 * h + 1) := by rw [e']
    have h3 : q * (2 * h + 1) = 2 * (q * h) + q := by ring
    have h4 : 2 * (2 ^ r - 1) = 2 ^ (r + 1) - 2 := by rw [pow_succ]; omega
    rw [h1, h2, h3, hqh, h4]
    omega
  -- Move the combined equation to `ZMod 5`.
  have hmainZ : (q : ZMod 5) ^ (s + 1) + 2 = (2 : ZMod 5) ^ (r + 1) + (q : ZMod 5) := by
    have := congrArg (fun x : ℕ => (x : ZMod 5)) hmain
    push_cast at this
    simpa using this
  have h2order : (2 : ZMod 5) ^ 4 = 1 := by decide
  have h2pow (n : ℕ) : (2 : ZMod 5) ^ n = (2 : ZMod 5) ^ (n % 4) :=
    pow_eq_pow_mod n h2order
  -- Parity restrictions.
  have hr4cases : r % 4 = 0 ∨ r % 4 = 2 := by omega
  have hs4cases : s % 4 = 1 ∨ s % 4 = 3 := by omega
  have hq5cases : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases hq5cases with h0 | h1 | h2 | h3 | h4
  · -- `q % 5 = 0` is impossible for a prime `q` with `q % 24 = 19`.
    have h5dvd : 5 ∣ q := (Nat.dvd_iff_mod_eq_zero).mpr h0
    have hqeq5 : q = 5 := (hq.dvd_iff_eq (by norm_num : 5 ≠ 1)).mp h5dvd
    omega
  · -- `q % 5 = 1` gives `r % 4 = 0`.
    have hqcast : (q : ZMod 5) = 1 := by
      change (q : ZMod 5) = ((1 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff' q 1 5]
      omega
    rw [hqcast] at hmainZ
    simp only [one_pow] at hmainZ
    have hr4 : r % 4 = 0 := by
      rcases hr4cases with h | h
      · exact h
      · exfalso
        have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
          rw [h2pow, show (r + 1) % 4 = 3 by omega]
          decide
        rw [h2r] at hmainZ
        exact absurd hmainZ (by decide)
    exact Or.inl ⟨h1, hr4⟩
  · -- `q % 5 = 2` contradicts `r % 2 = 0` (because `s` is odd).
    exfalso
    have hqcast : (q : ZMod 5) = 2 := by
      change (q : ZMod 5) = ((2 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff' q 2 5]
      omega
    rw [hqcast] at hmainZ
    rcases hr4cases with hr4 | hr4 <;> rcases hs4cases with hs4 | hs4
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
        rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
      have h2s : (2 : ZMod 5) ^ (s + 1) = 4 := by
        rw [h2pow, show (s + 1) % 4 = 2 by omega]; decide
      rw [h2r, h2s] at hmainZ
      exact absurd hmainZ (by decide)
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
        rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
      have h2s : (2 : ZMod 5) ^ (s + 1) = 1 := by
        rw [h2pow, show (s + 1) % 4 = 0 by omega]; decide
      rw [h2r, h2s] at hmainZ
      exact absurd hmainZ (by decide)
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
        rw [h2pow, show (r + 1) % 4 = 3 by omega]; decide
      have h2s : (2 : ZMod 5) ^ (s + 1) = 4 := by
        rw [h2pow, show (s + 1) % 4 = 2 by omega]; decide
      rw [h2r, h2s] at hmainZ
      exact absurd hmainZ (by decide)
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
        rw [h2pow, show (r + 1) % 4 = 3 by omega]; decide
      have h2s : (2 : ZMod 5) ^ (s + 1) = 1 := by
        rw [h2pow, show (s + 1) % 4 = 0 by omega]; decide
      rw [h2r, h2s] at hmainZ
      exact absurd hmainZ (by decide)
  · -- `q % 5 = 3` forces `s % 4 = 1` and `r % 4 = 2`.
    have hqcast : (q : ZMod 5) = 3 := by
      change (q : ZMod 5) = ((3 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff' q 3 5]
      omega
    have h3order : (3 : ZMod 5) ^ 4 = 1 := by decide
    have h3pow (n : ℕ) : (3 : ZMod 5) ^ n = (3 : ZMod 5) ^ (n % 4) :=
      pow_eq_pow_mod n h3order
    rw [hqcast] at hmainZ
    have hs4 : s % 4 = 1 := by
      rcases hs4cases with h | h
      · exact h
      · exfalso
        have h3s : (3 : ZMod 5) ^ (s + 1) = 1 := by
          rw [h3pow, show (s + 1) % 4 = 0 by omega]
          decide
        rcases hr4cases with hr4 | hr4
        · have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
            rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
          rw [h3s, h2r] at hmainZ
          exact absurd hmainZ (by decide)
        · have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
            rw [h2pow, show (r + 1) % 4 = 3 by omega]; decide
          rw [h3s, h2r] at hmainZ
          exact absurd hmainZ (by decide)
    have hr4 : r % 4 = 2 := by
      rcases hr4cases with h | h
      · exfalso
        have h3s : (3 : ZMod 5) ^ (s + 1) = 4 := by
          rw [h3pow, show (s + 1) % 4 = 2 by omega]
          decide
        have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
          rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
        rw [h3s, h2r] at hmainZ
        exact absurd hmainZ (by decide)
      · exact h
    exact Or.inr ⟨h3, hr4, hs4⟩
  · -- `q % 5 = 4` forces `r % 4 = 1`, contradicting `r` even.
    exfalso
    have hqcast : (q : ZMod 5) = 4 := by
      change (q : ZMod 5) = ((4 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff' q 4 5]
      omega
    have h4order : (4 : ZMod 5) ^ 2 = 1 := by decide
    have h4pow (n : ℕ) : (4 : ZMod 5) ^ n = (4 : ZMod 5) ^ (n % 2) :=
      pow_eq_pow_mod n h4order
    rw [hqcast] at hmainZ
    have h4s : (4 : ZMod 5) ^ (s + 1) = 1 := by
      rw [h4pow, show (s + 1) % 2 = 0 by omega]
      decide
    rcases hr4cases with hr4 | hr4
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
        rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
      rw [h4s, h2r] at hmainZ
      exact absurd hmainZ (by decide)
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
        rw [h2pow, show (r + 1) % 4 = 3 by omega]; decide
      rw [h4s, h2r] at hmainZ
      exact absurd hmainZ (by decide)

/-- **The exponent `s` is never `1`** (all primes `q ≡ 3 (mod 8)`, `r` even).

With `s = 1` and `q = 2h+1` one has `q * (q-1) + 2 = 2 ^ (r+1)`.  Writing `r = 2u` and
`Y = 2^u` this is `2 * Y^2 = q * (q-1) + 2`, hence `q ∣ Y^2 - 1 = (Y-1)(Y+1)`.  Also
`2 * Y^2 = q * (q-1) + 2 < 2 * q^2` gives `Y < q`, and `r ≥ 4` gives `Y ≥ 4`.  So `q` prime
forces `q = Y + 1`, and then `2 * Y^2 = (Y+1) * Y + 2`, i.e. `Y^2 = Y + 2`, contradicting
`Y ≥ 4`. -/
lemma s_ne_one {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (hr2 : r % 2 = 0) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) : s ≠ 1 := by
  intro hs1
  have hq3 : 3 ≤ q := by omega
  have h6 : 6 ≤ q * h := Nat.mul_le_mul hq3 hh
  have h7 : 7 ≤ 2 ^ r := by omega
  have hqeq : q = 2 * h + 1 := by simpa [hs1] using e'
  have hkey : 2 ^ (r + 1) = q * (q - 1) + 2 := by
    have hq1 : q - 1 = 2 * h := by omega
    rw [hq1, pow_succ, e]
    ring
  have hr4 : 4 ≤ r := by
    have hr2' : 2 ≤ r := by omega
    have hrne2 : r ≠ 2 := by
      intro h2r
      rw [h2r] at h7
      norm_num at h7
    omega
  obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  have hu2 : 2 ≤ u := by omega
  have hYs : (2 ^ u) ^ 2 = 2 ^ r := by
    rw [pow_two, ← pow_add, hu, two_mul]
  have hYeq : 2 * (2 ^ u) ^ 2 = q * (q - 1) + 2 := by
    rw [hYs, ← hkey, pow_succ]
    ring
  have hY4 : 4 ≤ 2 ^ u := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu2
  have hYq : 2 ^ u < q := by
    have hsq : (2 ^ u) ^ 2 < q ^ 2 := by nlinarith [hYeq, hq3]
    by_contra hcon
    push_neg at hcon
    nlinarith [hsq, hcon]
  have hdvd2 : q ∣ 2 * ((2 ^ u) ^ 2 - 1) := by
    refine ⟨q - 1, ?_⟩
    rw [Nat.mul_sub_left_distrib, mul_one, hYeq, Nat.add_sub_cancel]
  have hfac : q ∣ (2 ^ u - 1) * (2 ^ u + 1) := by
    have hmul : (2 ^ u - 1) * (2 ^ u + 1) = (2 ^ u) ^ 2 - 1 := by
      have h := Nat.sq_sub_sq (2 ^ u) 1
      rw [one_pow] at h
      rw [mul_comm]
      exact h.symm
    rw [hmul]
    rcases hq.dvd_mul.mp hdvd2 with h | h
    · have hq2 : q ≤ 2 := Nat.le_of_dvd (show 0 < 2 by norm_num) h
      omega
    · exact h
  rcases hq.dvd_mul.mp hfac with hA | hB
  · have h0 := Nat.eq_zero_of_dvd_of_lt hA (by omega)
    omega
  · have hle : q ≤ 2 ^ u + 1 := Nat.le_of_dvd (show 0 < 2 ^ u + 1 by omega) hB
    have hqY : q = 2 ^ u + 1 := by omega
    rw [hqY, Nat.add_sub_cancel] at hYeq
    nlinarith [hYeq, hY4]


/-- Branch `r0`: `q ≡ 91 (mod 120)`, `r ≡ 0 (mod 4)`, `5 ∣ h`, `s` odd with `s ≠ 1`, `s ≠ 3`.
These are exactly the hypotheses left by the case analysis; every one of them is derived from
the two equations (see `invariants`, `s_ne_one`, `s_ne_three`, `residual_r0_five`, `five_cases`). -/
def H1 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s →
    2^r = q*h+1 → q^s = 2*h+1 → q % 24 = 19 → q % 5 = 1 → r % 4 = 0 → s ≠ 1 → s < r →
    q - 2 ∣ 2^(r-s) - 1 → (q ∣ 2^(r/2) - 1 ∨ q ∣ 2^(r/2) + 1) → s ≠ 3 → False

/-- Branch `r2`: `q ≡ 43 (mod 120)`, `r ≡ 2 (mod 4)`, `s ≡ 1 (mod 4)` (so `s ≥ 5`), `s` odd.
As for `H1`, every hypothesis is derived from the two equations. -/
def H2 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s →
    2^r = q*h+1 → q^s = 2*h+1 → q % 24 = 19 → q % 5 = 3 → r % 4 = 2 → s % 4 = 1 → s ≠ 1 →
    s < r → q - 2 ∣ 2^(r-s) - 1 → (q ∣ 2^(r/2) - 1 ∨ q ∣ 2^(r/2) + 1) → s ≠ 3 → False

end OMA.R_oeis_a308394_R1_H1_R4

namespace OMA.R_oeis_a308394_R1_H1_R4.Inv

/-! ## Small power-modulo tools (copied from `proofs/oeis-a308394.R1.H1.lean`) -/

/-- `9 ^ k ≡ 1 (mod 8)`: the engine behind "the order of `3` modulo `8` is `2`". -/
lemma nine_pow_mod_eight (k : ℕ) : 9 ^ k % 8 = 1 := by
  induction k with
  | zero => norm_num
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]


/-- `3 ≤ r` implies `2 ^ r ≡ 0 (mod 8)`. -/
lemma two_pow_mod_eight {r : ℕ} (hr3 : 3 ≤ r) : 2 ^ r % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  rw [hk, pow_add, Nat.mul_mod, show (2 : ℕ) ^ 3 = 8 by norm_num]
  norm_num


/-- `3 ^ a ≡ 3 (mod 8)` forces `a` odd. -/
lemma odd_of_three_pow_mod_eight {a : ℕ} (h : 3 ^ a % 8 = 3) : a % 2 = 1 := by
  have hdec : 3 ^ a = 3 ^ (2 * (a / 2) + a % 2) := by rw [Nat.div_add_mod]
  rw [hdec, pow_add, pow_mul, Nat.mul_mod, show (3 : ℕ) ^ 2 = 9 by norm_num,
    nine_pow_mod_eight, one_mul, Nat.mod_mod] at h
  have hlt : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hcases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0] at h; norm_num at h
  · exact h1

/-! ### Constraints valid for the whole `H1` problem -/

/-- In `H1` one always has `r ≥ 3`: `r = 1` gives `q * h = 1` and `r = 2` gives `q * h = 3`,
both impossible for `q ≥ 2`, `h ≥ 2`. -/
lemma three_le_r {q r h : ℕ} (hq : q.Prime) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) : 3 ≤ r := by
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · have hq2 : 2 ≤ q := hq.two_le
    have hh2 : 2 ≤ h := by omega
    have h4 : 4 ≤ q * h := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ q * h := Nat.mul_le_mul hq2 hh2
    interval_cases r <;> norm_num at e <;> omega
  · exact h3


/-- In `H1`, `h ≡ 5 (mod 8)`. -/
lemma h_mod_eight {q r h : ℕ} (hq8 : q % 8 = 3) (hr3 : 3 ≤ r)
    (e : 2 ^ r = q * h + 1) : h % 8 = 5 := by
  have h2r : 2 ^ r % 8 = 0 := two_pow_mod_eight hr3
  have hqh : q * h % 8 = 7 := by
    have h1 : (q * h + 1) % 8 = 0 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq8] at hqh
  have hlt : h % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hcases : h % 8 = 0 ∨ h % 8 = 1 ∨ h % 8 = 2 ∨ h % 8 = 3 ∨
      h % 8 = 4 ∨ h % 8 = 5 ∨ h % 8 = 6 ∨ h % 8 = 7 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [h0] at hqh; norm_num at hqh
  · rw [h1] at hqh; norm_num at hqh
  · rw [h2] at hqh; norm_num at hqh
  · rw [h3] at hqh; norm_num at hqh
  · rw [h4] at hqh; norm_num at hqh
  · exact h5
  · rw [h6] at hqh; norm_num at hqh
  · rw [h7] at hqh; norm_num at hqh


/-- **`s` is odd throughout `H1`.**  This is the constraint that removes the
`q ≡ 2 (mod 5), r ≡ 0 (mod 4)` residual family. -/
lemma s_odd {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : s % 2 = 1 := by
  have hr3 : 3 ≤ r := three_le_r hq hh hr e
  have hh8 : h % 8 = 5 := h_mod_eight hq8 hr3 e
  have hrhs : (2 * h + 1) % 8 = 3 := by omega
  have hqs : q ^ s % 8 = 3 := by rw [e']; exact hrhs
  rw [Nat.pow_mod, hq8] at hqs
  exact odd_of_three_pow_mod_eight hqs

/-! ### The corrected residual `r0` constraint -/


/-! ## `s > 1`: the exponent `s` is never `1` (copied verbatim) -/

/-- **The exponent `s` is never `1`** (all primes `q ≡ 3 (mod 8)`, `r` even).

With `s = 1` and `q = 2h+1` one has `q * (q-1) + 2 = 2 ^ (r+1)`.  Writing `r = 2u` and
`Y = 2^u` this is `2 * Y^2 = q * (q-1) + 2`, hence `q ∣ Y^2 - 1 = (Y-1)(Y+1)`.  Also
`2 * Y^2 = q * (q-1) + 2 < 2 * q^2` gives `Y < q`, and `r ≥ 4` gives `Y ≥ 4`.  So `q` prime
forces `q = Y + 1`, and then `2 * Y^2 = (Y+1) * Y + 2`, i.e. `Y^2 = Y + 2`, contradicting
`Y ≥ 4`. -/
lemma s_ne_one {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (hr2 : r % 2 = 0) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) : s ≠ 1 := by
  intro hs1
  have hq3 : 3 ≤ q := by omega
  have h6 : 6 ≤ q * h := Nat.mul_le_mul hq3 hh
  have h7 : 7 ≤ 2 ^ r := by omega
  have hqeq : q = 2 * h + 1 := by simpa [hs1] using e'
  have hkey : 2 ^ (r + 1) = q * (q - 1) + 2 := by
    have hq1 : q - 1 = 2 * h := by omega
    rw [hq1, pow_succ, e]
    ring
  have hr4 : 4 ≤ r := by
    have hr2' : 2 ≤ r := by omega
    have hrne2 : r ≠ 2 := by
      intro h2r
      rw [h2r] at h7
      norm_num at h7
    omega
  obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  have hu2 : 2 ≤ u := by omega
  have hYs : (2 ^ u) ^ 2 = 2 ^ r := by
    rw [pow_two, ← pow_add, hu, two_mul]
  have hYeq : 2 * (2 ^ u) ^ 2 = q * (q - 1) + 2 := by
    rw [hYs, ← hkey, pow_succ]
    ring
  have hY4 : 4 ≤ 2 ^ u := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu2
  have hYq : 2 ^ u < q := by
    have hsq : (2 ^ u) ^ 2 < q ^ 2 := by nlinarith [hYeq, hq3]
    by_contra hcon
    push_neg at hcon
    nlinarith [hsq, hcon]
  have hdvd2 : q ∣ 2 * ((2 ^ u) ^ 2 - 1) := by
    refine ⟨q - 1, ?_⟩
    rw [Nat.mul_sub_left_distrib, mul_one, hYeq, Nat.add_sub_cancel]
  have hfac : q ∣ (2 ^ u - 1) * (2 ^ u + 1) := by
    have hmul : (2 ^ u - 1) * (2 ^ u + 1) = (2 ^ u) ^ 2 - 1 := by
      have h := Nat.sq_sub_sq (2 ^ u) 1
      rw [one_pow] at h
      rw [mul_comm]
      exact h.symm
    rw [hmul]
    rcases hq.dvd_mul.mp hdvd2 with h | h
    · have hq2 : q ≤ 2 := Nat.le_of_dvd (show 0 < 2 by norm_num) h
      omega
    · exact h
  rcases hq.dvd_mul.mp hfac with hA | hB
  · have h0 := Nat.eq_zero_of_dvd_of_lt hA (by omega)
    omega
  · have hle : q ≤ 2 ^ u + 1 := Nat.le_of_dvd (show 0 < 2 ^ u + 1 by omega) hB
    have hqY : q = 2 ^ u + 1 := by omega
    rw [hqY, Nat.add_sub_cancel] at hYeq
    nlinarith [hYeq, hY4]


/-! ## `s < r` and the `q - 2` divisibility (restated from the 2026-12-06 team's file (see the header)) -/

/-- In the A308394 H1 setup (`2^r = q*h + 1`, `q^s = 2*h + 1`, `q` prime with `q % 8 = 3`,
`h > 1`), necessarily `s < r`. -/
lemma r_gt_s {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : s < r := by
  have hq3 : 3 ≤ q := by
    have h2 := hq.two_le
    omega
  have hh2 : 2 ≤ h := hh
  -- q < 2^r
  have hqr : q < 2 ^ r := by
    have hm : q * 2 ≤ q * h := Nat.mul_le_mul_left q hh2
    omega
  -- q^(s+1) + 2 = 2^(r+1) + q
  have step1 : q ^ (s + 1) + 2 = 2 ^ (r + 1) + q := by
    have h1 : q ^ (s + 1) = (2 * h + 1) * q := by rw [pow_succ, e']
    have h2 : 2 ^ (r + 1) = (q * h + 1) * 2 := by rw [pow_succ, e]
    rw [h1, h2]
    ring
  by_contra hcon
  have hsle : r ≤ s := not_lt.mp hcon
  -- monotonicity steps
  have key : q ^ (r + 1) ≤ q ^ (s + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < q) (by omega : r + 1 ≤ s + 1)
  have h3 : 3 * 2 ^ r ≤ 3 ^ (r + 1) := by
    have h23 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) r
    have hm : 3 * 2 ^ r ≤ 3 * 3 ^ r := Nat.mul_le_mul_left 3 h23
    have hp : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ]; ring
    omega
  have h4 : 3 ^ (r + 1) ≤ q ^ (r + 1) := Nat.pow_le_pow_left hq3 (r + 1)
  have h5 : 2 ^ (r + 1) + 2 ^ r = 3 * 2 ^ r := by
    rw [pow_succ]
    ring
  omega

/-- In the A308394 H1 setup, `q - 2` divides `2^(r-s) - 1`. -/
lemma q_sub_two_dvd {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) :
    q - 2 ∣ 2 ^ (r - s) - 1 := by
  have hqge2 : 2 ≤ q := hq.two_le
  have hslt : s < r := r_gt_s hq hq8 hh hr hs e e'
  -- `q ≡ 2 [MOD q - 2]`
  have hd : q ≡ 2 [MOD q - 2] :=
    ((Nat.modEq_iff_dvd' (by omega : 2 ≤ q)).mpr (dvd_refl (q - 2))).symm
  -- `2^r ≡ q^s [MOD q - 2]`
  have h1 : 2 ^ r ≡ q ^ s [MOD q - 2] := by
    have hm : q * h ≡ 2 * h [MOD q - 2] :=
      Nat.ModEq.mul hd (Nat.ModEq.refl h)
    have ha : q * h + 1 ≡ 2 * h + 1 [MOD q - 2] :=
      Nat.ModEq.add hm (Nat.ModEq.refl 1)
    rw [← e, ← e'] at ha
    exact ha
  have h2 : q ^ s ≡ 2 ^ s [MOD q - 2] := Nat.ModEq.pow s hd
  -- `2^s ≡ 2^r [MOD q - 2]`, hence `q - 2 ∣ 2^r - 2^s`
  have h3 : 2 ^ s ≡ 2 ^ r [MOD q - 2] := h2.symm.trans h1.symm
  have hle : 2 ^ s ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num : 0 < 2) hslt.le
  have hdiv : (q - 2) ∣ 2 ^ r - 2 ^ s := (Nat.modEq_iff_dvd' hle).mp h3
  -- factor out `2^s`
  have hfac : 2 ^ r - 2 ^ s = 2 ^ s * (2 ^ (r - s) - 1) := by
    have hpow : 2 ^ r = 2 ^ s * 2 ^ (r - s) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hmul : 2 ^ s * (2 ^ (r - s) - 1) = 2 ^ s * 2 ^ (r - s) - 2 ^ s := by
      have h := Nat.mul_sub_left_distrib (2 ^ s) (2 ^ (r - s)) 1
      rw [mul_one] at h
      exact h
    rw [hpow, hmul]
  rw [hfac] at hdiv
  -- `q - 2` is odd, so coprime to `2^s`; cancel it
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h2q | ho
    · rw [h2q] at hq8
      exact absurd hq8 (by norm_num)
    · exact ho
  have hq2odd : Odd (q - 2) := by
    obtain ⟨k, hk⟩ := hqodd
    exact ⟨k - 1, by omega⟩
  have hcop : Nat.Coprime (q - 2) (2 ^ s) :=
    Nat.Coprime.pow_right s (Odd.coprime_two_right hq2odd)
  exact hcop.dvd_of_dvd_mul_left hdiv

/-! ## The half-power divisibility (restated from the 2026-12-06 team's file (see the header)) -/

/-- **Half-power divisibility.**  In A308394 `R1.H1` data (`2 ^ r = q * h + 1`, `r` even),
`q` divides one of `2 ^ (r / 2) - 1`, `2 ^ (r / 2) + 1`. -/
lemma q_dvd_half_pow {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (hr2 : r % 2 = 0) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) :
    q ∣ 2 ^ (r / 2) - 1 ∨ q ∣ 2 ^ (r / 2) + 1 := by
  obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  have hru : r / 2 = u := by omega
  -- `2 ^ r = (2 ^ u) ^ 2`
  have hsq : (2 ^ u) ^ 2 = 2 ^ r := by
    rw [pow_two, ← pow_add, show u + u = r by omega]
  -- `q ∣ (2 ^ u) ^ 2 - 1`
  have hdvd : q ∣ (2 ^ u) ^ 2 - 1 := by
    rw [hsq]
    exact ⟨h, by omega⟩
  -- factor a difference of squares: `Nat.sq_sub_sq a b : a ^ 2 - b ^ 2 = (a + b) * (a - b)`
  -- FIXED: earlier text used the reversed orientation.
  have hfac : (2 ^ u) ^ 2 - 1 = (2 ^ u + 1) * (2 ^ u - 1) := by
    simpa using Nat.sq_sub_sq (2 ^ u) 1
  have hdvd' : q ∣ (2 ^ u + 1) * (2 ^ u - 1) := by
    rw [← hfac]
    exact hdvd
  rcases hq.dvd_mul.mp hdvd' with h | h
  · right; rwa [hru]
  · left; rwa [hru]


/-! ## The invariant packages -/

/-- `a ≡ 0 (mod k)` written without `%`: `a = k * (a / k)`.  (`omega` does not reduce
`%`/`/`, so the corollaries below rewrite with this first.) -/
lemma eq_of_mod_eq_zero {a k : ℕ} (h : a % k = 0) : a = k * (a / k) := by
  have hh := Nat.div_add_mod a k
  rw [h, Nat.add_zero] at hh
  omega

/-- `a ≡ c (mod k)` written without `%`: `a = k * (a / k) + c`. -/
lemma eq_of_mod_eq {a k c : ℕ} (h : a % k = c) : a = k * (a / k) + c := by
  have hh := Nat.div_add_mod a k
  rw [h] at hh
  omega

/-- **Invariant package (all residues).**  In the `R1.H1` data: `s < r`, `q - 2` divides
`2 ^ (r - s) - 1`, and `q` divides one of `2 ^ (r / 2) - 1`, `2 ^ (r / 2) + 1`. -/
lemma invariants {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (hr2 : r % 2 = 0) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) :
    s < r ∧ (q - 2 ∣ 2 ^ (r - s) - 1) ∧ (q ∣ 2 ^ (r / 2) - 1 ∨ q ∣ 2 ^ (r / 2) + 1) :=
  ⟨r_gt_s hq hq8 hh hr hs e e', q_sub_two_dvd hq hq8 hh hr hs e e',
    q_dvd_half_pow hq hq8 hh hr hs hr2 e e'⟩

end OMA.R_oeis_a308394_R1_H1_R4.Inv

namespace OMA.R_oeis_a308394_R1_H1_R4.Three

set_option maxHeartbeats 1000000 in
lemma s_ne_three {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (hr2 : r % 2 = 0) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) : s ≠ 3 := by
  rintro rfl
  have hq3 : 3 ≤ q := by omega
  have hqodd : q % 2 = 1 := by omega
  have hq4 : q % 4 = 3 := by omega
  have hqpos : 0 < q := by omega
  -- r = 2u with u >= 1, Y = 2^u
  obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  have hu1 : 1 ≤ u := by omega
  set Y : ℕ := 2 ^ u with hYdef
  have hY2 : 2 ≤ Y := by
    rw [hYdef]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu1
  have hYr : 2 ^ r = Y * Y := by
    rw [hu, show 2 * u = u * 2 by ring, pow_mul, pow_two, hYdef]
  -- the two key identities
  have hqh : q * h + 1 = Y * Y := by rw [← e, hYr]
  have hkey : 2 * (Y * Y) + q = q ^ 4 + 2 := by
    have hq4e : q ^ 4 = q * q ^ 3 := by ring
    rw [hq4e, e', ← hqh]
    ring
  have hYlt : Y * Y < q ^ 4 := by
    have h1 : 0 < q ^ 4 := pow_pos hqpos 4
    omega
  have hYlt2 : Y < q ^ 2 := by
    rcases Nat.lt_or_ge Y (q ^ 2) with h | h
    · exact h
    · exfalso
      have h1 : q ^ 2 * q ^ 2 ≤ Y * Y := Nat.mul_le_mul h h
      have h2 : q ^ 2 * q ^ 2 = q ^ 4 := by ring
      omega
  -- q divides Y^2 - 1 = (Y-1)(Y+1)
  have hdvd : q ∣ Y * Y - 1 := ⟨h, by omega⟩
  have hfac : Y * Y - 1 = (Y - 1) * (Y + 1) := by
    rw [mul_self_tsub_one, Nat.mul_comm]
  have hdvd2 : q ∣ (Y - 1) * (Y + 1) := hfac ▸ hdvd
  rcases (Nat.Prime.dvd_mul hq).mp hdvd2 with hd | hd
  · -- Case A: Y = q*c + 1
    obtain ⟨c, hc⟩ := hd
    have hYc : Y = q * c + 1 := by omega
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.mul_zero, Nat.add_zero] at hYc
        omega
      · exact h0
    have hsq : Y * Y = q * h + 1 := hqh.symm
    have hceq : q * c ^ 2 + 2 * c = h := by
      have h1 : (q * c + 1) * (q * c + 1) = q * h + 1 := by rw [← hYc]; exact hsq
      have h2 : q * (q * c ^ 2 + 2 * c) = q * h := by
        have h3 : (q * c + 1) * (q * c + 1) = q * (q * c ^ 2 + 2 * c) + 1 := by ring
        rw [h3] at h1
        omega
      exact Nat.mul_left_cancel hqpos h2
    have hmain : 2 * q * c ^ 2 + 4 * c + 1 = q ^ 3 := by
      nlinarith [hceq, e']
    have hc_lt : c < q := by
      rcases Nat.lt_or_ge c q with h | h
      · exact h
      · exfalso
        have hp : q ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left h 2
        have h1 : q * q ^ 2 ≤ q * c ^ 2 := Nat.mul_le_mul_left q hp
        have h2 : 2 * q * q ^ 2 ≤ 2 * q * c ^ 2 := by
          calc 2 * q * q ^ 2 = 2 * (q * q ^ 2) := by ring
            _ ≤ 2 * (q * c ^ 2) := Nat.mul_le_mul_left 2 h1
            _ = 2 * q * c ^ 2 := by ring
        have h4 : 2 * q ^ 3 ≤ q ^ 3 := by
          calc 2 * q ^ 3 = 2 * q * q ^ 2 := by ring
            _ ≤ 2 * q * c ^ 2 := h2
            _ ≤ 2 * q * c ^ 2 + 4 * c + 1 := by omega
            _ = q ^ 3 := hmain
        have h5 : 0 < q ^ 3 := pow_pos hqpos 3
        omega
    -- q divides 4c+1
    have hdvd4 : q ∣ 4 * c + 1 := by
      have h2 : q ∣ 2 * q * c ^ 2 := ⟨2 * c ^ 2, by ring⟩
      have h3 : q ∣ q ^ 3 := ⟨q ^ 2, by ring⟩
      have h6 : q ∣ q ^ 3 - 2 * q * c ^ 2 := Nat.dvd_sub h3 h2
      have h7 : q ^ 3 - 2 * q * c ^ 2 = 4 * c + 1 := by omega
      rwa [h7] at h6
    obtain ⟨m, hm⟩ := hdvd4
    have hm1 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, Nat.mul_zero] at hm
        omega
      · exact h0
    have hmlt : m < 4 := by
      have h1 : 4 * c + 1 < 4 * q := by omega
      have h2 : q * m < q * 4 := by
        rw [← hm]
        omega
      exact (Nat.mul_lt_mul_left hqpos).mp h2
    have hm3 : m = 3 := by
      have h1 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases h1 with h | h | h
      · exfalso; subst h; omega
      · exfalso; subst h; omega
      · exact h
    -- final contradiction, in Z
    have h4c : 4 * (c : ℤ) = 3 * (q : ℤ) - 1 := by
      have h : 4 * c + 1 = 3 * q := by rw [hm, hm3]; ring
      have hZ : (4 * (c : ℤ) + 1) = 3 * (q : ℤ) := by exact_mod_cast h
      linarith
    have hmainZ : 2 * (q : ℤ) * (c : ℤ) ^ 2 + 4 * (c : ℤ) + 1 = (q : ℤ) ^ 3 := by
      exact_mod_cast hmain
    have h16 : (16 : ℤ) * (c : ℤ) ^ 2 = (3 * (q : ℤ) - 1) ^ 2 := by
      rw [show (16 : ℤ) * (c : ℤ) ^ 2 = (4 * (c : ℤ)) ^ 2 by ring, h4c]
    have hmult : (q : ℤ) * (16 * (c : ℤ) ^ 2) + 8 * (4 * (c : ℤ)) + 8 = 8 * (q : ℤ) ^ 3 := by
      linear_combination 8 * hmainZ
    rw [h16, h4c] at hmult
    have hexp : (q : ℤ) ^ 3 - 6 * (q : ℤ) ^ 2 + 25 * (q : ℤ) = 0 := by
      have := hmult
      ring_nf at this
      linarith
    have hprod : (q : ℤ) * ((q : ℤ) ^ 2 - 6 * (q : ℤ) + 25) = 0 := by
      have hfac' : (q : ℤ) * ((q : ℤ) ^ 2 - 6 * (q : ℤ) + 25) =
          (q : ℤ) ^ 3 - 6 * (q : ℤ) ^ 2 + 25 * (q : ℤ) := by ring
      rw [hfac']
      exact hexp
    have hX : (0 : ℤ) < (q : ℤ) ^ 2 - 6 * (q : ℤ) + 25 := by
      nlinarith [sq_nonneg ((q : ℤ) - 3)]
    have hqposZ : (0 : ℤ) < (q : ℤ) := by
      have h3Z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
      linarith
    have hpos := mul_pos hqposZ hX
    linarith
  · -- Case B: Y + 1 = q*c
    obtain ⟨c, hc⟩ := hd
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.mul_zero] at hc
        omega
      · exact h0
    have hsq : Y * Y = q * h + 1 := hqh.symm
    have hceq : q * c ^ 2 = h + 2 * c := by
      have h3 : (Y + 1) * (Y + 1) = q * c * (q * c) := by rw [hc]
      have h4 : (Y + 1) * (Y + 1) = Y * Y + 2 * Y + 1 := by ring
      have h5 : q * c * (q * c) = q * h + 2 * (q * c) := by
        have h7 : q * c * (q * c) = (q * h + 1) + (2 * Y + 1) := by
          rw [← h3, h4, hsq]
          ring
        have h6 : (q * h + 1) + (2 * Y + 1) = q * h + 2 * (q * c) := by
          have h2Y : 2 * (q * c) = 2 * Y + 2 := by rw [← hc]; ring
          rw [h2Y]; ring
        linarith
      have h8 : q * (q * c ^ 2) = q * (h + 2 * c) := by
        rw [show q * (q * c ^ 2) = q * c * (q * c) by ring,
          show q * (h + 2 * c) = q * h + 2 * (q * c) by ring, h5]
      exact Nat.mul_left_cancel hqpos h8
    have hmain : 2 * q * c ^ 2 + 1 = q ^ 3 + 4 * c := by
      nlinarith [hceq, e']
    have hcq : c ≤ q := by
      rw [pow_two] at hYlt2
      have h2 : q * c ≤ q * q := by omega
      exact Nat.le_of_mul_le_mul_left h2 hqpos
    -- q divides 4c-1
    have hdvd4 : q ∣ 4 * c - 1 := by
      have h3 : q ∣ q ^ 3 := ⟨q ^ 2, by ring⟩
      have h4 : q ∣ 2 * q * c ^ 2 := ⟨2 * c ^ 2, by ring⟩
      have h6 : q ∣ 2 * q * c ^ 2 - q ^ 3 := Nat.dvd_sub h4 h3
      have h7 : 2 * q * c ^ 2 - q ^ 3 = 4 * c - 1 := by omega
      rwa [h7] at h6
    obtain ⟨m, hm⟩ := hdvd4
    have hm1 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, Nat.mul_zero] at hm
        omega
      · exact h0
    have hmlt : m < 4 := by
      have h1 : 4 * c - 1 < 4 * q := by omega
      have h2 : q * m < q * 4 := by
        rw [← hm]
        omega
      exact (Nat.mul_lt_mul_left hqpos).mp h2
    have hm3 : m = 1 := by
      have h1 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases h1 with h | h | h
      · exact h
      · exfalso; subst h; omega
      · exfalso; subst h; omega
    -- final contradiction, in Z
    have h4c : 4 * (c : ℤ) = (q : ℤ) + 1 := by
      have h2 : 4 * c = q + 1 := by
        rw [hm3] at hm
        omega
      exact_mod_cast h2
    have hmainZ : 2 * (q : ℤ) * (c : ℤ) ^ 2 + 1 = (q : ℤ) ^ 3 + 4 * (c : ℤ) := by
      exact_mod_cast hmain
    have h16 : (16 : ℤ) * (c : ℤ) ^ 2 = ((q : ℤ) + 1) ^ 2 := by
      rw [show (16 : ℤ) * (c : ℤ) ^ 2 = (4 * (c : ℤ)) ^ 2 by ring, h4c]
    have hmult : (q : ℤ) * (16 * (c : ℤ) ^ 2) + 8 = 8 * (q : ℤ) ^ 3 + 8 * (4 * (c : ℤ)) := by
      linear_combination 8 * hmainZ
    rw [h16, h4c] at hmult
    have hexp : 7 * (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 7 * (q : ℤ) = 0 := by
      have := hmult
      ring_nf at this
      linarith
    have hprod : (q : ℤ) * (7 * (q : ℤ) ^ 2 - 2 * (q : ℤ) + 7) = 0 := by
      have hfac' : (q : ℤ) * (7 * (q : ℤ) ^ 2 - 2 * (q : ℤ) + 7) =
          7 * (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 7 * (q : ℤ) := by ring
      rw [hfac']
      exact hexp
    have hX : (0 : ℤ) < 7 * (q : ℤ) ^ 2 - 2 * (q : ℤ) + 7 := by
      nlinarith [sq_nonneg ((q : ℤ) - 1)]
    have hqposZ : (0 : ℤ) < (q : ℤ) := by
      have h3Z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
      linarith
    have hpos := mul_pos hqposZ hX
    linarith

end OMA.R_oeis_a308394_R1_H1_R4.Three

namespace OMA.R_oeis_a308394_R1_H1_R4

/-- `R1.H1` from the two surviving branches: `q = 3` is impossible (`q_three_case`), `r` is even
(`r_even`), `s ≠ 1` (`s_ne_one`), `s ≠ 3` (`s_ne_three`), the invariants `s < r`,
`q - 2 ∣ 2^(r-s) - 1` and the half-power disjunction hold (`invariants`), and `five_cases`
leaves only the two residues `q % 5 = 1, r % 4 = 0` and `q % 5 = 3, r % 4 = 2, s % 4 = 1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a308394_R1.H1 := by
  intro h1 h2 q r s h hq hq8 hh hr hs e e'
  rcases q_cases hq hq8 hh hr hs e e' with hq3 | hq24
  · exact q_three_case hq hq8 hh hr hs e e' hq3
  · have hr2 := r_even hq8 hh hr hs e e'
    have hinv := Inv.invariants hq hq8 hh hr hs hr2 e e'
    have hs3 := Three.s_ne_three hq hq8 hh hr hs hr2 e e'
    have hs1 := s_ne_one hq hq8 hh hr hs hr2 e e'
    rcases five_cases hq hq8 hh hr hs e e' hq24 hr2 with ⟨hq5, hr4⟩ | ⟨hq5, hr4, hs4⟩
    · exact h1 q r s h hq hq8 hh hr hs e e' hq24 hq5 hr4 hs1 hinv.1 hinv.2.1 hinv.2.2 hs3
    · exact h2 q r s h hq hq8 hh hr hs e e' hq24 hq5 hr4 hs4 hs1 hinv.1 hinv.2.1 hinv.2.2 hs3

end OMA.R_oeis_a308394_R1_H1_R4
