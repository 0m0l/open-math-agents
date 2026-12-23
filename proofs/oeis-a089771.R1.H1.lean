import OMAReductions.R_oeis_a089771_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-!
For most lengths we use a prime of the form `A * 10^l + 1`. Its proper suffixes
are either one or composite multiples of three. Other blocks are identified
by their units digit. For primality, we exhibit an element of order `5^l`
modulo every prime divisor of the candidate. This exceeds its square root.
-/

namespace PrimeBlocks

/-- Repeated powering with reduction after each step. -/
def raiseMod (p u : ℕ) : ℕ → ℕ
  | 0 => u
  | e + 1 => raiseMod p u e ^ 5 % p

theorem cast_raiseMod {p q : ℕ} (h : q ∣ p) (u e : ℕ) :
    (raiseMod p u e : ZMod q) = (u : ZMod q) ^ (5 ^ e) := by
  induction e with
  | zero => simp [raiseMod]
  | succ e ih =>
    rw [raiseMod, (ZMod.natCast_eq_natCast_iff _ _ q).mpr ((Nat.mod_modEq _ p).of_dvd h),
      Nat.cast_pow, ih, ← pow_mul, pow_succ]

theorem prime_of_five_order {p e u : ℕ} (hp : 1 < p)
    (bound : p < (5 ^ (e + 1)) ^ 2)
    (top : (raiseMod p u e) ^ 5 % p = 1)
    (cop : Nat.Coprime (raiseMod p u e - 1) p) : p.Prime := by
  by_contra hn
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ p := Nat.minFac_dvd p
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let y := raiseMod p u e
  have hy : (y : ZMod q) = (u : ZMod q) ^ (5 ^ e) := cast_raiseMod hd u e
  have htop : (y : ZMod q) ^ 5 = 1 := by
    have hc := (ZMod.natCast_eq_natCast_iff _ _ q).mpr ((Nat.mod_modEq (y ^ 5) p).of_dvd hd)
    change y ^ 5 % p = 1 at top
    simpa [top] using hc.symm
  have hne : (y : ZMod q) ≠ 1 := by
    intro he
    have hm : 1 ≡ y [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he.symm)
    have hdiv := Nat.dvd_gcd hm.dvd' hd
    change q ∣ (raiseMod p u e - 1).gcd p at hdiv
    rw [cop.gcd_eq_one] at hdiv
    exact hq.not_dvd_one hdiv
  have hu : (u : ZMod q) ^ (5 ^ (e + 1)) = 1 := by
    rw [pow_succ, pow_mul, ← hy, htop]
  have hu0 : (u : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity : 5 ^ (e+1) ≠ 0)] at hu
    exact zero_ne_one hu
  have ho : orderOf (u : ZMod q) = 5 ^ (e + 1) :=
    orderOf_eq_prime_pow (hy ▸ hne) hu
  have hdvd := ZMod.orderOf_dvd_card_sub_one hu0
  rw [ho] at hdvd
  have le := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q - 1) hdvd
  have sq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (by omega : 5 ^ (e+1) ≤ q) 2).trans sq)) bound

/-- Tests at each cut. A proper suffix is at most one or has proper factor
three. For other blocks the last digit suffices, except for an isolated
leading one or nine. -/
abbrev digitTests (p n : ℕ) : Prop :=
  ∀ j < n, let v := p % 10 ^ j; let q := p / 10 ^ j
    (v ≤ 1 ∨ v ≠ 3 ∧ 3 ∣ v) ∧ (j = 0 ∨ q = 1 ∨ q = 9 ∨ q % 2 = 0 ∧ q % 10 ≠ 2)

theorem no_prime_block {p n : ℕ} (ok : digitTests p n) {i l : ℕ}
    (hl : 0 < l) (hil : i + l ≤ n) (hs : l < n) :
    ¬ (p / 10 ^ i % 10 ^ l).Prime := by
  intro hp
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [pow_zero, Nat.div_one] at hp
    have := hp.two_le
    rcases (ok l hs).1 with h | ⟨h', h⟩
    · omega
    · rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  · have h := (ok i (by omega)).2
    have hm := Nat.mod_mod_of_dvd (p / 10 ^ i) (dvd_pow_self 10 hl.ne')
    have ht : 10 ≤ 10 ^ l := Nat.le_self_pow hl.ne' 10
    generalize p / 10 ^ i = q at *
    rcases h with h | rfl | rfl | h
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hp
      exact Nat.not_prime_one hp
    · rw [Nat.mod_eq_of_lt (by omega)] at hp
      exact (by decide : ¬ Nat.Prime 9) hp
    · rcases (Nat.dvd_prime hp).mp (by omega : 2 ∣ q % 10 ^ l) with h | h <;> omega

/-- Binary powering computes the initial residue. Soundness only uses the two
independently checked properties of the resulting element. -/
def binaryMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, b, e => binaryMod p f (b * b % p) (e / 2) * b ^ (e % 2) % p

/-- The table entry `a` for length `n` gives the candidate `a * 10^l + 1` with `l` the number of
missing digits; when `l = 0` (stored `a` one less than the prime) the candidate is a small prime
checked directly. Otherwise some base `b < 12` gives the element of order `5^l`. -/
def check (a n : ℕ) : Bool :=
  let l := n - (Nat.toDigits 10 a).length
  let p := a * 10 ^ l + 1
  decide (10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧ digitTests p n ∧ (p = 7 ∨ p = 4000669 ∨ p = 40000669 ∨
    1 < p ∧ p < (5 ^ (l - 1 + 1)) ^ 2 ∧ ∃ b < 12,
      let y := raiseMod p (binaryMod p (4 * n) b (a * 2 ^ l)) (l - 1)
      y ^ 5 % p = 1 ∧ Nat.Coprime (y - 1) p))

/-- One entry per decimal length, starting at length one. -/
def rows : List ℕ := [
  6, 1, 1, 4, 9, 9, 4000668, 40000668, 6, 6, 18, 1068,
  48, 4, 408, 6, 4668, 108, 8068, 88, 6, 868, 9, 1068,
  408, 468, 6, 9, 408, 1068, 808, 88, 80668, 8008, 168, 80668,
  9, 100008, 6, 868, 468, 16608, 1008, 1068, 108, 6, 40068, 80668,
  4008, 808, 1000008, 1000068, 100668, 8008, 1668, 4068, 18, 9, 866008, 1008,
  10668, 1000608, 9, 108, 1600068, 6, 808, 808, 4606068, 868, 40608, 100668,
  460068, 4006008, 46608, 16668, 8000668, 4600668, 9, 4606008, 1608, 800068, 16068, 88,
  8668, 10068, 806668, 466068, 10008, 868, 400008, 166608, 4608, 1066008, 168, 8008,
  800608, 8000068, 1660608, 1600608, 88, 866068, 4666008, 1006608, 40006008, 16008, 88, 88,
  48, 8000668, 1008, 8008, 6, 866668, 460008, 16608, 806668, 400008, 806008, 86008,
  10000668, 800668, 860668, 86006668, 1000668, 800068, 4060668, 10066668, 1006608, 48, 4606608, 1006068,
  46068, 806668, 4068, 80000608, 1660068, 8006008, 106068, 860608, 8000008, 100008, 4000608, 8606608,
  468, 860008, 4000668, 406008, 88, 800608, 10066008, 160668, 1008, 40068, 466068, 4660608,
  46608, 866608, 4606068, 10060668, 4008, 8600068, 8660668, 8606008, 8608, 46068, 8606668, 8008,
  4660608, 868, 4000068, 106668, 46666668, 8008, 1668, 80066068, 16668, 1600668, 806608, 800608,
  40000668, 808, 166008, 866008, 1000008, 8060008, 800066008, 4668, 1600668, 1060608, 40068, 160008,
  466668, 10006608, 1006068, 460608, 8000668, 8066008, 10060008, 46668, 860008, 9, 4660008, 10600068,
  1008, 10668, 86006668, 806008, 8608, 106608, 100006068, 8066008, 86606668, 10600608, 16600008, 8006068,
  16668, 4660068, 1600608, 100008, 4666608, 86066668, 16608, 80668, 406068, 4666668, 4008, 4660068,
  46608, 4, 460066668, 1068, 16600668, 10000008]

set_option maxHeartbeats 8000000 in
theorem table_checked : ∀ n < 235, 0 < n → check (rows.getD (n - 1) 0) n := by
  decide +kernel

end PrimeBlocks

open PrimeBlocks in
theorem OMA.solution : OMA.R_oeis_a089771_R1.H1 := by
  intro n hn hb
  obtain ⟨lo, hi, cuts, h⟩ := of_decide_eq_true (table_checked n (by omega) hn)
  refine ⟨_, ?_, ?_, fun _ _ => no_prime_block cuts⟩
  · rcases h with h | h | h | ⟨hp, hb, b, -, ht, hc⟩ <;>
      first | exact prime_of_five_order hp hb ht hc | rw [h]; norm_num1
  · have := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr lo
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hi
    omega
