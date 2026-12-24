import OMAReductions.R_oeis_a221211_R1

/-!
# Reduction oeis-a221211.R1.H2.R1: a four-prime sieve on `2^(2^m) - 3`

The step `H2` asks that only finitely many `m` make both `2^(2^m) - 3` and the Fermat number
`2^(2^m) + 1` prime. We sieve `2^(2^m) - 3` with four primes. In each case the order of `2`
modulo `p` is `o`, and `2^m mod o` is eventually periodic in `m`:

* `13`: `ord = 12`. For even `m ≥ 2`, `2^m ≡ 4 (mod 12)`, so `2^(2^m) ≡ 2^4 ≡ 3 (mod 13)`.
* `11`: `ord = 10`. For `m ≡ 3 (mod 4)`, `2^m ≡ 8 (mod 10)`, so `2^(2^m) ≡ 2^8 ≡ 3 (mod 11)`.
* `23`: `ord = 11`. For `m ≡ 3 (mod 10)`, `2^m ≡ 8 (mod 11)`, so `2^(2^m) ≡ 2^8 ≡ 3 (mod 23)`.
* `59`: `ord = 58`. For `m ≡ 17 (mod 28)`, `2^m ≡ 50 (mod 58)`, so `2^(2^m) ≡ 2^50 ≡ 3 (mod 59)`.

So for `m ≥ 3`, `2^(2^m) - 3` is composite unless `m ≡ 1 (mod 4)`, `m ≢ 3 (mod 5)` and
`m ≢ 3 (mod 7)`. This rules out `83%` of all `m`. The exponents `m ≤ 2` are set aside
(`m = 2` gives the pair `13, 17`). The rest is split by `m mod 20 ∈ {1, 5, 9, 17}`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a221211_R1_H2_R1

/-- Exponents `m ≡ 1 (mod 20)`, `m ≢ 3 (mod 7)`. -/
def H1 : Prop :=
  {m : ℕ | (m % 20 = 1 ∧ m % 7 ≠ 3) ∧ (2 ^ 2 ^ m - 3).Prime ∧ (2 ^ 2 ^ m + 1).Prime}.Finite

/-- Exponents `m ≡ 5 (mod 20)`, `m ≢ 3 (mod 7)`. -/
def H2 : Prop :=
  {m : ℕ | (m % 20 = 5 ∧ m % 7 ≠ 3) ∧ (2 ^ 2 ^ m - 3).Prime ∧ (2 ^ 2 ^ m + 1).Prime}.Finite

/-- Exponents `m ≡ 9 (mod 20)`, `m ≢ 3 (mod 7)`. -/
def H3 : Prop :=
  {m : ℕ | (m % 20 = 9 ∧ m % 7 ≠ 3) ∧ (2 ^ 2 ^ m - 3).Prime ∧ (2 ^ 2 ^ m + 1).Prime}.Finite

/-- Exponents `m ≡ 17 (mod 20)`, `m ≢ 3 (mod 7)`. -/
def H4 : Prop :=
  {m : ℕ | (m % 20 = 17 ∧ m % 7 ≠ 3) ∧ (2 ^ 2 ^ m - 3).Prime ∧ (2 ^ 2 ^ m + 1).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h1 : 2 ^ (o * (k / o)) * 2 ^ (k % o) ≡ 1 ^ (k / o) * 2 ^ (k % o) [MOD p] := by
    rw [pow_mul]; exact (h0.pow _).mul_right _
  rw [← pow_add, Nat.div_add_mod, one_pow, one_mul] at h1
  exact h1

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

/-- If `2^(2^m) ≡ 3 (mod p)` with `p` small, `2^(2^m) - 3` is not prime. -/
lemma kill {m p : ℕ} (hm : 3 ≤ m) (hp : 1 < p) (hp2 : p < 253)
    (h : 2 ^ 2 ^ m % p = 3) (hP : (2 ^ 2 ^ m - 3).Prime) : False := by
  have h8 : 8 ≤ 2 ^ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hZ : 256 ≤ 2 ^ 2 ^ m := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h8
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = 2 ^ 2 ^ m := ⟨_, rfl⟩
  rw [← hZd] at h hZ hP
  refine not_prime_of_dvd hP (p := p) ?_ hp (by omega)
  have hd := Nat.div_add_mod Z p
  rw [h] at hd
  refine ⟨Z / p, ?_⟩
  generalize p * (Z / p) = q at hd ⊢
  omega

/-- `13` kills even `m ≥ 3`. -/
lemma kill13 {m : ℕ} (hm : 3 ≤ m) (he : m % 2 = 0) (hP : (2 ^ 2 ^ m - 3).Prime) : False := by
  have h3m : 2 ^ (m - 2) % 3 = 1 := by
    rw [pow_mod_of (p := 3) (o := 2) (by decide), show (m - 2) % 2 = 0 by omega]; norm_num
  have hsplit : 2 ^ m = 4 * 2 ^ (m - 2) := by
    rw [show m = 2 + (m - 2) by omega, pow_add]; simp
  have h12 : 2 ^ m % 12 = 4 := by omega
  apply kill hm (p := 13) (by norm_num) (by norm_num) _ hP
  rw [pow_mod_of (p := 13) (o := 12) (by decide), h12]; norm_num

/-- `11` kills `m ≡ 3 (mod 4)`. -/
lemma kill11 {m : ℕ} (hm : 3 ≤ m) (h3 : m % 4 = 3) (hP : (2 ^ 2 ^ m - 3).Prime) : False := by
  have h5 : 2 ^ m % 5 = 3 := by
    rw [pow_mod_of (p := 5) (o := 4) (by decide), h3]; norm_num
  have hYe : 2 ^ m % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have h10 : 2 ^ m % 10 = 8 := by omega
  apply kill hm (p := 11) (by norm_num) (by norm_num) _ hP
  rw [pow_mod_of (p := 11) (o := 10) (by decide), h10]; norm_num

lemma sieve (m : ℕ) (hm : 3 ≤ m) (hP : (2 ^ 2 ^ m - 3).Prime) :
    m % 4 = 1 ∧ m % 5 ≠ 3 ∧ m % 7 ≠ 3 := by
  have h4 : m % 4 = 1 := by
    by_contra hne
    rcases (by omega : m % 2 = 0 ∨ m % 4 = 3) with he | h3
    · exact kill13 hm he hP
    · exact kill11 hm h3 hP
  refine ⟨h4, ?_, ?_⟩
  · intro h53
    have h11 : 2 ^ m % 11 = 8 := by
      rw [pow_mod_of (p := 11) (o := 10) (by decide), show m % 10 = 3 by omega]; norm_num
    apply kill hm (p := 23) (by norm_num) (by norm_num) _ hP
    rw [pow_mod_of (p := 23) (o := 11) (by decide), h11]; norm_num
  · intro h73
    have h29 : 2 ^ m % 29 = 21 := by
      rw [pow_mod_of (p := 29) (o := 28) (by decide), show m % 28 = 17 by omega]; norm_num
    have hYe : 2 ^ m % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have h58 : 2 ^ m % 58 = 50 := by omega
    apply kill hm (p := 59) (by norm_num) (by norm_num) _ hP
    rw [pow_mod_of (p := 59) (o := 58) (by decide), h58]; norm_num

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a221211_R1.H2 := by
  intro h1 h2 h3 h4
  refine ((Set.finite_le_nat 2).union (h1.union (h2.union (h3.union h4)))).subset ?_
  intro m hm
  obtain ⟨hP, hF⟩ := hm
  by_cases hs : m ≤ 2
  · exact Or.inl hs
  right
  obtain ⟨-, -, c⟩ := sieve m (by omega) hP
  have h4 := (sieve m (by omega) hP).1
  have h5 := (sieve m (by omega) hP).2.1
  have : m % 20 = 1 ∨ m % 20 = 5 ∨ m % 20 = 9 ∨ m % 20 = 17 := by omega
  rcases this with h | h | h | h
  · exact Or.inl ⟨⟨h, c⟩, hP, hF⟩
  · exact Or.inr (Or.inl ⟨⟨h, c⟩, hP, hF⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h, c⟩, hP, hF⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨h, c⟩, hP, hF⟩))

end OMA.R_oeis_a221211_R1_H2_R1
