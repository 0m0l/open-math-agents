import OMAStatements.S_oeis_a154723

-- Reduction oeis-a154723.R1 of A154723: Triangle read by rows in which row n lists all the pairs
-- of noncomposite numbers that are equidistant from n, or only n if there are no such pairs.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a154723: a kernel-checked initial range and the Goldbach-type rest

The target says: for every `n ≥ 2` there are noncomposite `a < n < b` with `a + b = 2 n`.

What is proved here, in the Lean kernel:

* the whole finite range `2 ≤ n ≤ 2001`, by a verified trial-division search for the smaller
  member (`1` or a prime) and for the larger one (necessarily a prime, being `> n ≥ 2`);
* the infinite family where `2 n - 1` is prime, with the pair `(1, 2 n - 1)`;
* the infinite family where `2 n - 3` is prime, with the pair `(3, 2 n - 3)`.

What remains is `H1` and `H2` below, an infinite split of the tail by the residue of `n` mod 3.
The split is not cosmetic: for `n ≡ 2 (mod 3)` we have `3 ∣ 2 n - 1` and `2 n - 1 > 3`, so
`2 n - 1` is never prime; in that class the witness `1` is impossible and only genuine
prime-pair representations of the even number `2 n` remain. Dually, for `n ≡ 0 (mod 3)` we have
`3 ∣ 2 n - 3` and `2 n - 3 > 3`, so the witness `3` is impossible in `H2`'s class `n ≡ 0`.
In both classes the content is the Goldbach-type statement that the even number `2 n` is a sum of
two primes (the smaller one below `n`), which is what the OEIS comment calls on.
-/

namespace OMA.R_oeis_a154723_R1

open OMA.S_oeis_a154723

/-- Trial division with fuel: `q` has no divisor `m` with `d ≤ m` and `m * m ≤ q`. -/
private def tdiv : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, q => if q < d * d then true else if q % d = 0 then false else tdiv f (d + 1) q

private theorem tdiv_spec : ∀ (f d q : ℕ), tdiv f d q = true → 2 ≤ q →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ q) → q.Prime := by
  intro f
  induction f with
  | zero =>
    intro d q h
    simp [tdiv] at h
  | succ f ih =>
    intro d q h hq hm
    rw [tdiv] at h
    split_ifs at h with h1 h2
    · rw [Nat.prime_def_le_sqrt]
      refine ⟨hq, fun m hm1 hm2 => hm m hm1 ?_⟩
      have h3 : m * m ≤ q := Nat.le_sqrt.mp hm2
      by_contra hc
      have hc' : d ≤ m := Nat.le_of_not_lt hc
      have h4 : d * d ≤ m * m := Nat.mul_le_mul hc' hc'
      omega
    · refine ih (d + 1) q h hq (fun m hm1 hm2 => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | rfl
      · exact hm m hm1 hlt
      · intro hdvd
        exact h2 (Nat.mod_eq_zero_of_dvd hdvd)

/-- A kernel-friendly primality test. -/
private def isP (q : ℕ) : Bool := decide (2 ≤ q) && tdiv q 2 q

private theorem isP_spec (q : ℕ) (h : isP q = true) : q.Prime := by
  rw [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  exact tdiv_spec q 2 q h.2 h.1 (fun m h1 h2 => by omega)

/-- `1` or a prime, decided. -/
private def isNc (q : ℕ) : Bool := decide (q = 1) || isP q

private theorem isNc_spec (q : ℕ) (h : isNc q = true) : IsNoncomposite q := by
  rw [isNc, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (isP_spec q h)

/-- Search for a noncomposite `a` with `a < n` and `2 n - a` noncomposite, starting at `a`
and using `fuel` steps. -/
private def gold : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, a, n => (decide (a < n) && isNc a && isNc (2 * n - a)) || gold f (a + 1) n

private theorem gold_spec : ∀ (f a n : ℕ), gold f a n = true →
    ∃ x y, IsNoncomposite x ∧ IsNoncomposite y ∧ x < n ∧ n < y ∧ x + y = 2 * n := by
  intro f
  induction f with
  | zero =>
    intro a n h
    simp [gold] at h
  | succ f ih =>
    intro a n h
    rw [gold, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hlt, hna⟩, hnb⟩ := h
      exact ⟨a, 2 * n - a, isNc_spec a hna, isNc_spec (2 * n - a) hnb,
        hlt, by omega, by omega⟩
    · exact ih (a + 1) n h

/-- All of `n, n + 1, ..., n + c - 1` pass the search. -/
private def goldAll : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => gold n 1 n && goldAll c (n + 1)

private theorem goldAll_spec : ∀ (c n : ℕ), goldAll c n = true → ∀ i, i < c →
    ∃ x y, IsNoncomposite x ∧ IsNoncomposite y ∧ x < n + i ∧ n + i < y ∧ x + y = 2 * (n + i) := by
  intro c
  induction c with
  | zero =>
    intro n _ i hi
    omega
  | succ c ih =>
    intro n h i hi
    rw [goldAll, Bool.and_eq_true] at h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact gold_spec n 1 n h.1
    · obtain ⟨x, y, hx, hy, h1, h2, h3⟩ := ih (n + 1) h.2 (i - 1) (by omega)
      refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
private theorem t0 : goldAll 500 2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem t1 : goldAll 500 502 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem t2 : goldAll 500 1002 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem t3 : goldAll 500 1502 = true := by decide +kernel

/-- The target for `2 ≤ n ≤ 2001`. -/
private theorem finite (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 2001) :
    ∃ a b, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 + i := ⟨n - 2, by omega⟩
  by_cases h0 : i < 500
  · exact goldAll_spec 500 2 t0 i h0
  by_cases h01 : i < 1000
  · obtain ⟨x, y, hx, hy, h1, h2, h3⟩ := goldAll_spec 500 502 t1 (i - 500) (by omega)
    refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩ <;> omega
  by_cases h02 : i < 1500
  · obtain ⟨x, y, hx, hy, h1, h2, h3⟩ := goldAll_spec 500 1002 t2 (i - 1000) (by omega)
    refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩ <;> omega
  · obtain ⟨x, y, hx, hy, h1, h2, h3⟩ := goldAll_spec 500 1502 t3 (i - 1500) (by omega)
    refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩ <;> omega

/-- A pair supplied by a prime on the far side: `a + (2 n - a) = 2 n` with `a < n < 2 n - a`. -/
private theorem pair_of_prime (a n : ℕ) (ha : IsNoncomposite a) (hn : a < n)
    (hp : (2 * n - a).Prime) :
    ∃ x y, IsNoncomposite x ∧ IsNoncomposite y ∧ x < n ∧ n < y ∧ x + y = 2 * n :=
  ⟨a, 2 * n - a, ha, Or.inr hp, hn, by omega, by omega⟩

/-- The tail on the residue class `n ≡ 2 (mod 3)`. Here `3 ∣ 2 n - 1` and `2 n - 1 > 3`,
so `2 n - 1` is never prime: the pair cannot use the noncomposite number `1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2001 < n → n % 3 = 2 →
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

/-- The tail on the other residue classes `n ≡ 0` or `n ≡ 1 (mod 3)`. For `n ≡ 0 (mod 3)` we
have `3 ∣ 2 n - 3` and `2 n - 3 > 3`, so `2 n - 3` is never prime there. -/
def H2 : Prop :=
  ∀ n : ℕ, 2001 < n → n % 3 ≠ 2 →
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154723.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 2001
  · exact finite n hn hN
  have hn' : 2001 < n := by omega
  by_cases hp : (2 * n - 1).Prime
  · exact pair_of_prime 1 n (Or.inl rfl) (by omega) hp
  by_cases hq : (2 * n - 3).Prime
  · exact pair_of_prime 3 n (Or.inr (by norm_num)) (by omega) hq
  by_cases hc : n % 3 = 2
  · exact h1 n hn' hc
  · exact h2 n hn' hc

end OMA.R_oeis_a154723_R1
