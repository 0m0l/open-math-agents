import OMAStatements.S_oeis_a325658

-- Reduction oeis-a325658.R1 of A325658 (no composite number is a repunit with at least three
-- digits in two different bases; a consequence of Goormaghtigh's conjecture).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write R_k(b) = 1 + b + ... + b^(k-1). What is proved here, with no gaps:
-- * two repunits of the same length in different bases differ, and if R_k(b) = R_l(c) with
--   c < b then k < l (`len_lt_of_eq`), so the target reduces to the normalised case c < b, k < l;
-- * the identity b - c = c^l (b - 1) - b^k (c - 1) for any coincidence (`key_identity`), hence
--   gcd(b, c)^k divides b - c (`gcd_pow_dvd_sub`); as a corollary no repunit in base c^t (t >= 2)
--   is a repunit in base c with at least as many digits (`not_power_base`);
-- * both steps are necessary: the target implies H1 and H2 (`target_implies`), so
--   H1 ∧ H2 is equivalent to the target;
-- * Goormaghtigh's conjecture in its usual form (only 31 and 8191) implies H1 and H2
--   (`of_goormaghtigh`), and both known coincidences 31 = R_3(5) = R_5(2),
--   8191 = R_3(90) = R_13(2) satisfy every hypothesis of H1 (`known_31`, `known_8191`), so H1
--   cannot be sharpened to "no solution".
-- What is left: H1 (the shorter representation has three digits) and H2 (both have at least four).

namespace OMA.R_oeis_a325658_R1

/-- Shortest representation has exactly three digits (a "Brazilian" `b^2 + b + 1`). Normalised:
the three-digit base `b` is the larger base, and `gcd(b, c)^3` divides `b - c` (proved necessary
below). Conclusion: the common value is prime. Implied by the target (`target_implies`). -/
def H1 : Prop :=
  ∀ b c l : ℕ, 2 ≤ c → c < b → 4 ≤ l → (Nat.gcd b c) ^ 3 ∣ b - c →
    ∑ i ∈ Finset.range 3, b ^ i = ∑ i ∈ Finset.range l, c ^ i →
    (∑ i ∈ Finset.range 3, b ^ i).Prime

/-- Both representations have at least four digits, normalised in the same way. Implied by the
target (`target_implies`). Goormaghtigh's conjecture predicts that the equation has no solution
at all in this range. -/
def H2 : Prop :=
  ∀ b c k l : ℕ, 2 ≤ c → c < b → 4 ≤ k → k < l → (Nat.gcd b c) ^ k ∣ b - c →
    ∑ i ∈ Finset.range k, b ^ i = ∑ i ∈ Finset.range l, c ^ i →
    (∑ i ∈ Finset.range k, b ^ i).Prime

/-- A repunit with at least two digits grows strictly with the base. -/
theorem repunit_lt_of_base {b b' k : ℕ} (hk : 2 ≤ k) (hb : b < b') :
    ∑ i ∈ Finset.range k, b ^ i < ∑ i ∈ Finset.range k, b' ^ i := by
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.pow_le_pow_left hb.le i
  · exact ⟨1, Finset.mem_range.2 (by omega), by simpa using hb⟩

/-- A repunit does not decrease when digits are added. -/
theorem repunit_le_of_len {c k l : ℕ} (h : k ≤ l) :
    ∑ i ∈ Finset.range k, c ^ i ≤ ∑ i ∈ Finset.range l, c ^ i :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- In a coincidence `R_k(b) = R_l(c)` with `c < b` and `k ≥ 2`, the smaller base has more
digits: `k < l`. In particular two repunits of the same length in different bases never agree. -/
theorem len_lt_of_eq {b c k l : ℕ} (hk : 2 ≤ k) (hcb : c < b)
    (h : ∑ i ∈ Finset.range k, b ^ i = ∑ i ∈ Finset.range l, c ^ i) : k < l := by
  by_contra hlk'
  have hlk : l ≤ k := Nat.le_of_not_lt hlk'
  have h1 := repunit_le_of_len (c := c) hlk
  have h2 := repunit_lt_of_base (k := k) hk hcb
  omega

/-- The key identity: if `R_k(b) = R_l(c)` then `b - c = c^l (b - 1) - b^k (c - 1)` in `ℤ`. -/
theorem key_identity {b c k l : ℕ} (h : ∑ i ∈ Finset.range k, b ^ i = ∑ i ∈ Finset.range l, c ^ i) :
    (b : ℤ) - c = (c : ℤ) ^ l * ((b : ℤ) - 1) - (b : ℤ) ^ k * ((c : ℤ) - 1) := by
  have e1 := geom_sum_mul (b : ℤ) k
  have e2 := geom_sum_mul (c : ℤ) l
  have hN : (∑ i ∈ Finset.range k, (b : ℤ) ^ i) = ∑ i ∈ Finset.range l, (c : ℤ) ^ i := by exact_mod_cast h
  rw [hN] at e1
  have hb : (b : ℤ) ^ k = (∑ i ∈ Finset.range l, (c : ℤ) ^ i) * ((b : ℤ) - 1) + 1 := by linarith
  have hc : (c : ℤ) ^ l = (∑ i ∈ Finset.range l, (c : ℤ) ^ i) * ((c : ℤ) - 1) + 1 := by linarith
  rw [hb, hc]
  ring

/-- Structural lemma: in a coincidence `R_k(b) = R_l(c)` with `k ≤ l`, `gcd(b, c)^k` divides
`b - c` (in `ℤ`). -/
theorem gcd_pow_dvd_sub {b c k l : ℕ} (hkl : k ≤ l)
    (h : ∑ i ∈ Finset.range k, b ^ i = ∑ i ∈ Finset.range l, c ^ i) :
    ((Nat.gcd b c : ℤ) ^ k) ∣ (b : ℤ) - c := by
  rw [key_identity h]
  apply dvd_sub
  · apply Dvd.dvd.mul_right
    have hg : (Nat.gcd b c : ℤ) ∣ (c : ℤ) := by exact_mod_cast Nat.gcd_dvd_right b c
    exact (pow_dvd_pow_of_dvd hg k).trans (pow_dvd_pow _ hkl)
  · apply Dvd.dvd.mul_right
    have hg : (Nat.gcd b c : ℤ) ∣ (b : ℤ) := by exact_mod_cast Nat.gcd_dvd_left b c
    exact pow_dvd_pow_of_dvd hg k

/-- The same divisibility read in `ℕ`, when `c < b`. -/
theorem gcd_pow_dvd_sub_nat {b c k l : ℕ} (hcb : c < b) (hkl : k ≤ l)
    (h : ∑ i ∈ Finset.range k, b ^ i = ∑ i ∈ Finset.range l, c ^ i) :
    (Nat.gcd b c) ^ k ∣ b - c := by
  have := gcd_pow_dvd_sub hkl h
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub hcb.le]
  exact this

/-- Corollary (an infinite family): a repunit with at least two digits in base `c^t` (`t ≥ 2`)
is never a repunit in base `c` with at least as many digits. -/
theorem not_power_base {c t k l : ℕ} (hc : 2 ≤ c) (ht : 2 ≤ t) (hk : 2 ≤ k) (hkl : k ≤ l) :
    ∑ i ∈ Finset.range k, (c ^ t) ^ i ≠ ∑ i ∈ Finset.range l, c ^ i := by
  intro h
  have hd := gcd_pow_dvd_sub hkl h
  have hg : Nat.gcd (c ^ t) c = c := Nat.gcd_eq_right (dvd_pow_self c (by omega))
  rw [hg] at hd
  have h2 : ((c : ℤ) ^ 2) ∣ ((c ^ t : ℕ) : ℤ) - c := (pow_dvd_pow _ hk).trans hd
  have h3 : ((c : ℤ) ^ 2) ∣ ((c ^ t : ℕ) : ℤ) := by
    push_cast
    exact pow_dvd_pow _ ht
  have h4 : ((c : ℤ) ^ 2) ∣ (c : ℤ) := by
    have := dvd_sub h3 h2
    simpa using this
  have h5 := Int.le_of_dvd (by positivity) h4
  have : (c : ℤ) * 2 ≤ (c : ℤ) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
  have : (2 : ℤ) ≤ c := by exact_mod_cast hc
  nlinarith

/-- The two known coincidences (Goormaghtigh): `31 = R_3(5) = R_5(2)` and
`8191 = R_3(90) = R_13(2)`. Both values are prime, so `H1` cannot conclude `False`. -/
theorem known_31 : ∑ i ∈ Finset.range 3, 5 ^ i = 31 ∧ ∑ i ∈ Finset.range 5, 2 ^ i = 31 ∧ Nat.Prime 31 ∧
    (Nat.gcd 5 2) ^ 3 ∣ 5 - 2 := by
  refine ⟨by decide, by decide, by norm_num, by decide⟩

theorem known_8191 : ∑ i ∈ Finset.range 3, 90 ^ i = 8191 ∧ ∑ i ∈ Finset.range 13, 2 ^ i = 8191 ∧
    Nat.Prime 8191 ∧ (Nat.gcd 90 2) ^ 3 ∣ 90 - 2 := by
  refine ⟨by decide, by decide, by norm_num, by decide⟩

/-- Normalised core: with `c < b` and both lengths at least 3, `H1` and `H2` give primality. -/
theorem core (h1 : H1) (h2 : H2) {b c k l : ℕ} (hc : 2 ≤ c) (hcb : c < b) (hk : 3 ≤ k)
    (h : ∑ i ∈ Finset.range k, b ^ i = ∑ i ∈ Finset.range l, c ^ i) : (∑ i ∈ Finset.range k, b ^ i).Prime := by
  have hkl := len_lt_of_eq (by omega) hcb h
  have hg := gcd_pow_dvd_sub_nat hcb hkl.le h
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · have : k = 3 := by omega
    subst this
    exact h1 b c l hc hcb (by omega) hg h
  · exact h2 b c k l hc hcb hk4 hkl hg h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a325658.main := by
  intro h1 h2 n b c k l _ hnp hb hc hbc hk hl hnb hnc
  rcases Nat.lt_or_gt_of_ne hbc with hlt | hgt
  · exact hnp (hnc ▸ core h1 h2 hb hlt hl (hnb ▸ hnc).symm)
  · exact hnp (hnb ▸ core h1 h2 hc hgt hk (hnb ▸ hnc))

/-- Each step is necessary: the target implies `H1` and `H2`. -/
theorem target_implies : type_of% @OMA.S_oeis_a325658.main → H1 ∧ H2 := by
  intro T
  have big : ∀ b k : ℕ, 2 ≤ b → 2 ≤ k → 1 < ∑ i ∈ Finset.range k, b ^ i := by
    intro b k hb hk
    have := repunit_le_of_len (c := b) hk
    simp [Finset.sum_range_succ] at this
    omega
  refine ⟨?_, ?_⟩
  · intro b c l hc hcb hl _ h
    by_contra hp
    exact T _ b c 3 l (big b 3 (by omega) (by omega)) hp (by omega) hc (by omega) le_rfl
      (by omega) rfl h
  · intro b c k l hc hcb hk hkl _ h
    by_contra hp
    exact T _ b c k l (big b k (by omega) (by omega)) hp (by omega) hc (by omega) (by omega)
      (by omega) rfl h

/-- Goormaghtigh's conjecture in its usual form (the only coincidences of repunits with at least
three digits in two different bases are 31 and 8191) implies `H1` and `H2`. -/
theorem of_goormaghtigh
    (G : ∀ b c k l : ℕ, 2 ≤ c → c < b → 3 ≤ k → k < l →
      ∑ i ∈ Finset.range k, b ^ i = ∑ i ∈ Finset.range l, c ^ i →
      ∑ i ∈ Finset.range k, b ^ i = 31 ∨ ∑ i ∈ Finset.range k, b ^ i = 8191) : H1 ∧ H2 := by
  have p31 : Nat.Prime 31 := by norm_num
  have p8191 : Nat.Prime 8191 := by norm_num
  refine ⟨?_, ?_⟩
  · intro b c l hc hcb hl _ h
    rcases G b c 3 l hc hcb le_rfl (by omega) h with e | e <;> rw [e] <;> assumption
  · intro b c k l hc hcb hk hkl _ h
    rcases G b c k l hc hcb (by omega) hkl h with e | e <;> rw [e] <;> assumption

end OMA.R_oeis_a325658_R1
