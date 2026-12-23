import OMAStatements.S_oeis_a164901

/-!
# Reduction oeis-a164901.R1 of A164901 (terms coprime to all pairwise sums of earlier terms)

Credit: @perturbedmuffin

Conjecture (Rick L. Shepherd): no two consecutive primes are absent from A164901, except 3 and 5.

`main` proves it from two statements about composite terms:

* `H1`: a term `t ≠ 1` with `t + 2` prime is itself prime;
* `H2`: a term `t ≠ 1` with `t + 4` prime is itself prime.

Both follow from Robert G. Wilson v's observation in the entry (every term except 1 and 4 is
prime). That observation is open, but it holds below 10^8 (4979309 terms): every odd prime `r`
up to 10^4 divides the sum of two distinct terms below `r^2`, which excludes every composite
candidate.

Proved here:
* `a_three`, `a_four`: `a 3 = 4`, `a 4 = 7`. Hence the sums `3 = 1 + 2`, `5 = 1 + 4` and
  `8 = 1 + 7` occur, so no term is a multiple of 3 (`not_three_dvd`) and the only even
  terms are 2 and 4 (`even_term`).
* `absent_prime`: a prime `q ≥ 11` that is not a term is `2` or `4` plus a term. At the step
  that passes `q`, the greedy rule rejects `q`, so `q` divides the sum of two earlier terms. Both
  are below `q`, so the sum is `q` itself, and one summand is an even term.
* `gap_contra`: for consecutive absent primes `7 ≤ p < q`, `q - 2` or `q - 4` is a term.
  By `H1` or `H2` it is prime, so it equals `p`, which is absent, or lies strictly between
  `p` and `q`. The one remaining case is `q - 4 < p`: then `p - 2`, `p`, `p + 2` would all be
  prime, and one of them is a multiple of 3.
-/

namespace OMA.R_oeis_a164901_R1

open OMA.S_oeis_a164901

/-- A term two below a prime is prime (the term `1` aside). -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA164901 a → ∀ t : ℕ, IsTerm a t → t ≠ 1 → (t + 2).Prime → t.Prime

/-- A term four below a prime is prime (the term `1` aside). -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA164901 a → ∀ t : ℕ, IsTerm a t → t ≠ 1 → (t + 4).Prime → t.Prime

theorem succ_gt {a : ℕ → ℕ} (ha : IsA164901 a) (n : ℕ) (hn : 1 ≤ n) : a n < a (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := ha
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [h1, h2]
    norm_num
  · have := (h3 (n + 1) (by omega)).1.1
    simpa using this

theorem lt_of_idx_lt {a : ℕ → ℕ} (ha : IsA164901 a) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    a i < a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge i j with h | h
    · exact lt_trans (ih h) (succ_gt ha j (by omega))
    · obtain rfl : i = j := by omega
      exact succ_gt ha i hi

theorem le_of_idx_le {a : ℕ → ℕ} (ha : IsA164901 a) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    a i ≤ a j := by
  rcases Nat.lt_or_ge i j with h | h
  · exact (lt_of_idx_lt ha hi h).le
  · obtain rfl : i = j := by omega
    exact le_rfl

theorem ge_self {a : ℕ → ℕ} (ha : IsA164901 a) (n : ℕ) (hn : 1 ≤ n) : n ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with h | h
    · obtain rfl : n = 0 := by omega
      rw [ha.1]
    · have h' := succ_gt ha n h
      have h'' := ih h
      omega

/-- For `n ≥ 3`, `a n` is coprime to the sum of any two distinct earlier terms. -/
theorem cop {a : ℕ → ℕ} (ha : IsA164901 a) {n i j : ℕ} (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j)
    (hj : j < n) : Nat.Coprime (a n) (a i + a j) :=
  (ha.2.2 n hn).1.2 i j hi hij hj

theorem a_three {a : ℕ → ℕ} (ha : IsA164901 a) : a 3 = 4 := by
  have h1 := ha.1
  have h2 := ha.2.1
  have hl := ha.2.2 3 le_rfl
  have hmem : (4 : ℕ) ∈ {m : ℕ | a (3 - 1) < m ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → j < 3 → Nat.Coprime m (a i + a j)} := by
    refine ⟨by simp [h2], ?_⟩
    intro i j hi hij hj
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 2 := by omega
    rw [h1, h2]
    norm_num
  have hle := hl.2 hmem
  have hgt : 2 < a 3 := by simpa [h2] using hl.1.1
  have hc : Nat.Coprime (a 3) (a 1 + a 2) := cop ha le_rfl le_rfl (by norm_num) (by norm_num)
  rw [h1, h2] at hc
  have hne : a 3 ≠ 3 := by
    intro h
    rw [h] at hc
    norm_num at hc
  omega

theorem a_four {a : ℕ → ℕ} (ha : IsA164901 a) : a 4 = 7 := by
  have h1 := ha.1
  have h2 := ha.2.1
  have h3 := a_three ha
  have hl := ha.2.2 4 (by norm_num)
  have hmem : (7 : ℕ) ∈ {m : ℕ | a (4 - 1) < m ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → j < 4 → Nat.Coprime m (a i + a j)} := by
    refine ⟨by simp [h3], ?_⟩
    intro i j hi hij hj
    rcases (show (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [h1, h2, h3] <;> norm_num
  have hle := hl.2 hmem
  have hgt : 4 < a 4 := by simpa [h3] using hl.1.1
  have hc5 : Nat.Coprime (a 4) (a 1 + a 3) := cop ha (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hc3 : Nat.Coprime (a 4) (a 1 + a 2) := cop ha (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [h1, h3] at hc5
  rw [h1, h2] at hc3
  have hne5 : a 4 ≠ 5 := by
    intro h
    rw [h] at hc5
    norm_num at hc5
  have hne6 : a 4 ≠ 6 := by
    intro h
    rw [h] at hc3
    norm_num at hc3
  omega

/-- No term is a multiple of `3`. -/
theorem not_three_dvd {a : ℕ → ℕ} (ha : IsA164901 a) (n : ℕ) (hn : 1 ≤ n) : ¬ 3 ∣ a n := by
  intro hd
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · rw [ha.1] at hd
    norm_num at hd
  · rw [ha.2.1] at hd
    norm_num at hd
  · have hc : Nat.Coprime (a n) (a 1 + a 2) := cop ha h le_rfl (by norm_num) (by omega)
    rw [ha.1, ha.2.1] at hc
    have := Nat.Coprime.coprime_dvd_left hd hc
    norm_num at this

/-- The only even terms are `a 2 = 2` and `a 3 = 4`. -/
theorem even_term {a : ℕ → ℕ} (ha : IsA164901 a) (n : ℕ) (hn : 1 ≤ n) (he : 2 ∣ a n) :
    a n = 2 ∨ a n = 4 := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | rfl | h
  · rw [ha.1] at he
    norm_num at he
  · exact Or.inl ha.2.1
  · exact Or.inr (a_three ha)
  · rw [a_four ha] at he
    norm_num at he
  · have hc : Nat.Coprime (a n) (a 1 + a 4) := cop ha (by omega) le_rfl (by norm_num) (by omega)
    rw [ha.1, a_four ha] at hc
    have := Nat.Coprime.coprime_dvd_left he hc
    norm_num at this

/-- A prime `q ≥ 11` that is not a term is `2` or `4` plus a term: at the step that passes `q`,
the greedy rule rejects `q`, so `q` divides a sum of two earlier terms, both below `q`; that sum
is `q` itself, and one summand is an even term. -/
theorem absent_prime {a : ℕ → ℕ} (ha : IsA164901 a) (q : ℕ) (hq : q.Prime) (hq11 : 11 ≤ q)
    (hnot : ¬ IsTerm a q) : IsTerm a (q - 2) ∨ IsTerm a (q - 4) := by
  classical
  have hex : ∃ n, q < a (n + 1) := ⟨q, by have := ge_self ha (q + 1) (by omega); omega⟩
  have hspec : q < a (Nat.find hex + 1) := Nat.find_spec hex
  have hn0ge : 2 ≤ Nat.find hex := by
    by_contra hlt
    rcases (show Nat.find hex = 0 ∨ Nat.find hex = 1 by omega) with h | h
    · rw [h, ha.1] at hspec
      omega
    · rw [h, ha.2.1] at hspec
      omega
  have hprev : ¬ q < a (Nat.find hex - 1 + 1) := Nat.find_min hex (by omega)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hprev
  have hne : a (Nat.find hex) ≠ q := fun h => hnot ⟨Nat.find hex, by omega, h⟩
  have hlt : a (Nat.find hex) < q := by omega
  have hl := ha.2.2 (Nat.find hex + 1) (by omega)
  have hbad : ¬ ∀ i j : ℕ, 1 ≤ i → i < j → j < Nat.find hex + 1 → Nat.Coprime q (a i + a j) := by
    intro hall
    have hmem : q ∈ {m : ℕ | a (Nat.find hex + 1 - 1) < m ∧
        ∀ i j : ℕ, 1 ≤ i → i < j → j < Nat.find hex + 1 → Nat.Coprime m (a i + a j)} :=
      ⟨by simpa using hlt, hall⟩
    have := hl.2 hmem
    omega
  push_neg at hbad
  obtain ⟨i, j, hi, hij, hj, hnc⟩ := hbad
  have hdvd : q ∣ a i + a j := (Nat.Prime.dvd_iff_not_coprime hq).2 hnc
  have hai : a i ≤ a (Nat.find hex) := le_of_idx_le ha hi (by omega)
  have haj : a j ≤ a (Nat.find hex) := le_of_idx_le ha (by omega) (by omega)
  have hai1 : 1 ≤ a i := le_trans hi (ge_self ha i hi)
  have hsum : a i + a j = q := by
    obtain ⟨c, hc⟩ := hdvd
    rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | h2
    · omega
    · omega
    · have : q * 2 ≤ q * c := Nat.mul_le_mul_left q h2
      omega
  have hodd : ¬ 2 ∣ q := by
    intro h2
    have := (Nat.Prime.eq_one_or_self_of_dvd hq 2 h2)
    omega
  have hj1 : 1 ≤ j := by omega
  by_cases hie : 2 ∣ a i
  · rcases even_term ha i hi hie with h | h
    · exact Or.inl ⟨j, hj1, by omega⟩
    · exact Or.inr ⟨j, hj1, by omega⟩
  · have hje : 2 ∣ a j := by omega
    rcases even_term ha j hj1 hje with h | h
    · exact Or.inl ⟨i, hi, by omega⟩
    · exact Or.inr ⟨i, hi, by omega⟩

/-- No prime lies strictly between two consecutive primes. -/
theorem no_prime_between (k r : ℕ) (hr : r.Prime) (h1 : Nat.nth Nat.Prime k < r)
    (h2 : r < Nat.nth Nat.Prime (k + 1)) : False := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hr' : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
  rw [← hr'] at h1 h2
  have := hmono.lt_iff_lt.1 h1
  have := hmono.lt_iff_lt.1 h2
  omega

/-- The final case analysis on two consecutive primes `p < q` that are both absent. -/
theorem gap_contra {a : ℕ → ℕ} (ha : IsA164901 a) (hH1 : H1) (hH2 : H2) (p q : ℕ)
    (hpp : p.Prime) (hqp : q.Prime) (hp7 : 7 ≤ p) (hq11 : 11 ≤ q) (hpq : p < q)
    (hbetween : ∀ r : ℕ, r.Prime → p < r → r < q → False)
    (hp : ¬ IsTerm a p) (hq : ¬ IsTerm a q) : False := by
  have hodd : ∀ r : ℕ, r.Prime → 3 ≤ r → r % 2 = 1 := by
    intro r hr h3
    rcases Nat.even_or_odd r with he | ho
    · have := Nat.Prime.eq_one_or_self_of_dvd hr 2 (even_iff_two_dvd.mp he)
      omega
    · exact Nat.odd_iff.mp ho
  have hnot3 : ∀ r : ℕ, r.Prime → 5 ≤ r → r % 3 ≠ 0 := by
    intro r hr h5 h0
    have := Nat.Prime.eq_one_or_self_of_dvd hr 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hp2 := hodd p hpp (by omega)
  have hq2 := hodd q hqp (by omega)
  have hp3 := hnot3 p hpp (by omega)
  have hq3 := hnot3 q hqp (by omega)
  rcases absent_prime ha q hqp hq11 hq with ht | ht
  · have htp : (q - 2).Prime :=
      hH1 a ha (q - 2) ht (by omega) (by rw [show q - 2 + 2 = q by omega]; exact hqp)
    rcases (show q - 2 = p ∨ p < q - 2 by omega) with h | h
    · exact hp (h ▸ ht)
    · exact hbetween (q - 2) htp h (by omega)
  · have htp : (q - 4).Prime :=
      hH2 a ha (q - 4) ht (by omega) (by rw [show q - 4 + 4 = q by omega]; exact hqp)
    rcases (show q - 4 = p ∨ p < q - 4 ∨ q - 4 < p by omega) with h | h | h
    · exact hp (h ▸ ht)
    · exact hbetween (q - 4) htp h (by omega)
    · -- `q = p + 2` and `p - 2 = q - 4` is a prime term: one of the three is a multiple of `3`
      have h43 := hnot3 (q - 4) htp (by omega)
      have htwin : q = p + 2 := by omega
      subst htwin
      have hsub : p + 2 - 4 = p - 2 := by omega
      rw [hsub] at h43
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with hm | hm
      · exact hq3 (by omega)
      · exact h43 (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164901.main := by
  intro hH1 hH2 a ha k hp hq
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk
  · exact absurd ⟨2, by norm_num, by rw [ha.2.1, Nat.nth_prime_zero_eq_two]⟩ hp
  · exact ⟨Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five⟩
  · exact absurd ⟨4, by norm_num, by rw [a_four ha, Nat.nth_prime_three_eq_seven]⟩ hq
  · exfalso
    have hp7 : 7 ≤ Nat.nth Nat.Prime k := by
      have := hmono.monotone hk
      rwa [Nat.nth_prime_three_eq_seven] at this
    have hq11 : 11 ≤ Nat.nth Nat.Prime (k + 1) := by
      have := hmono.monotone (show 4 ≤ k + 1 by omega)
      rwa [Nat.nth_prime_four_eq_eleven] at this
    exact gap_contra ha hH1 hH2 _ _ (Nat.prime_nth_prime k) (Nat.prime_nth_prime (k + 1)) hp7 hq11
      (hmono (Nat.lt_succ_self k)) (fun r hr h1 h2 => no_prime_between k r hr h1 h2) hp hq

end OMA.R_oeis_a164901_R1
