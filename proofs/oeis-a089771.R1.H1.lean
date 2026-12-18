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
private def raiseMod (p k : ℕ) (u : ℕ) : ℕ → ℕ
  | 0 => u
  | e + 1 => (raiseMod p k u e) ^ k % p

private theorem cast_raiseMod {p q : ℕ} (h : q ∣ p) (u e : ℕ) :
    (raiseMod p 5 u e : ZMod q) = (u : ZMod q) ^ (5 ^ e) := by
  induction e with
  | zero => simp [raiseMod]
  | succ e ih =>
    rw [raiseMod, (ZMod.natCast_eq_natCast_iff _ _ q).mpr ((Nat.mod_modEq _ p).of_dvd h),
      Nat.cast_pow, ih, ← pow_mul, pow_succ]

private theorem prime_of_five_order {p e u : ℕ} (hp : 1 < p)
    (bound : p < (5 ^ (e + 1)) ^ 2)
    (top : (raiseMod p 5 u e) ^ 5 % p = 1)
    (cop : Nat.Coprime (raiseMod p 5 u e - 1) p) : p.Prime := by
  by_contra hn
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ p := Nat.minFac_dvd p
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let y := raiseMod p 5 u e
  have hy : (y : ZMod q) = (u : ZMod q) ^ (5 ^ e) := cast_raiseMod hd u e
  have htop : (y : ZMod q) ^ 5 = 1 := by
    have hc := (ZMod.natCast_eq_natCast_iff _ _ q).mpr ((Nat.mod_modEq (y ^ 5) p).of_dvd hd)
    change y ^ 5 % p = 1 at top
    simpa [top] using hc.symm
  have hne : (y : ZMod q) ≠ 1 := by
    intro he
    have hm : 1 ≡ y [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he.symm)
    have hdiv := Nat.dvd_gcd hm.dvd' hd
    change q ∣ (raiseMod p 5 u e - 1).gcd p at hdiv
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
private def digitTests (p n : ℕ) : Bool :=
  (List.range n).all fun j =>
    let v := p % 10 ^ j
    let q := p / 10 ^ j
    decide ((v ≤ 1 ∨ (v ≠ 3 ∧ 3 ∣ v)) ∧
      (j = 0 ∨ q = 1 ∨ q = 9 ∨ (q % 10 % 2 = 0 ∧ q % 10 ≠ 2)))

private theorem no_prime_block {p n : ℕ} (ok : digitTests p n = true) {i l : ℕ}
    (hl : 0 < l) (hil : i + l ≤ n) (hs : l < n) :
    ¬ (p / 10 ^ i % 10 ^ l).Prime := by
  have cut := List.all_eq_true.mp ok
  have atCut (j : ℕ) (hj : j < n) := of_decide_eq_true (cut j (List.mem_range.mpr hj))
  intro hp
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [pow_zero, Nat.div_one] at hp
    rcases (atCut l hs).1 with small | ⟨hne, hd⟩
    · exact (by have := hp.two_le; omega)
    · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · let q := p / 10 ^ i
    change (q % 10 ^ l).Prime at hp
    have ht : 10 ≤ 10 ^ l := Nat.le_self_pow hl.ne' 10
    rcases (atCut i (by omega)).2 with h | h | h | ⟨he, h2⟩
    · omega
    · change q = 1 at h
      rw [h, Nat.mod_eq_of_lt (by omega)] at hp
      exact Nat.not_prime_one hp
    · change q = 9 at h
      rw [h, Nat.mod_eq_of_lt (by omega)] at hp
      exact (by decide : ¬ Nat.Prime 9) hp
    · change q % 10 % 2 = 0 at he
      change q % 10 ≠ 2 at h2
      have hm := Nat.mod_mod_of_dvd q (dvd_pow_self 10 hl.ne')
      have hd : 2 ∣ q % 10 ^ l := by omega
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

/-- Binary powering computes the initial residue. Soundness only uses the two
independently checked properties of the resulting element. -/
private def binaryMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, base, exponent =>
    if exponent = 0 then 1 else
      let t := binaryMod p fuel (base * base % p) (exponent / 2)
      if exponent % 2 = 0 then t else t * base % p

/-- In a row `(a,l,b)` the candidate is `a * 10^l + 1` and the base is `b`.
When `l = 0` the row instead gives a small prime `a` checked directly. -/
private structure Row where
  a : ℕ
  l : ℕ
  b : ℕ
deriving Inhabited

private def Row.value (c : Row) : ℕ := if c.l = 0 then c.a else c.a * 10 ^ c.l + 1

private def Row.seed (c : Row) : ℕ :=
  raiseMod c.value 2 (binaryMod c.value (c.a.log2 + 1) c.b c.a) c.l

private def Row.checkPrime (c : Row) : Bool :=
  if c.l = 0 then decide (c.a = 7 ∨ c.a = 4000669 ∨ c.a = 40000669) else
    let p := c.value
    let y := raiseMod p 5 c.seed (c.l - 1)
    decide (1 < p ∧ p < (5 ^ c.l) ^ 2 ∧ y ^ 5 % p = 1 ∧ Nat.Coprime (y - 1) p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem Row.prime {c : Row} (ok : c.checkPrime = true) : c.value.Prime := by
  unfold Row.checkPrime at ok
  split at ok
  · rename_i hl
    rw [Row.value, if_pos hl]
    rcases of_decide_eq_true ok with h | h | h <;> rw [h] <;> norm_num1
  · rename_i hl
    obtain ⟨hp, hb, ht, hc⟩ := of_decide_eq_true ok
    apply prime_of_five_order hp _ ht hc
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ c.l)] using hb

private def Row.check (c : Row) (n : ℕ) : Bool :=
  c.checkPrime && decide (10 ^ (n - 1) ≤ c.value ∧ c.value < 10 ^ n) && digitTests c.value n

private theorem Row.sound {c : Row} {n : ℕ} (hn : 0 < n) (ok : c.check n = true) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
      ∀ i l : ℕ, 0 < l → i + l ≤ n → l < n → ¬ (p / 10 ^ i % 10 ^ l).Prime := by
  simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨prime, lo, hi⟩, cuts⟩ := ok
  refine ⟨c.value, c.prime prime, ?_, fun _ _ => no_prime_block cuts⟩
  have lower := (Nat.lt_digits_length_iff (by decide : 1 < 10) c.value).mpr lo
  have upper := (Nat.digits_length_le_iff (by decide : 1 < 10) c.value).mpr hi
  omega

/-- One row per decimal length, starting at length one. -/
private def rows : Array Row :=
  #[
    ⟨7, 0, 0⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨4, 3, 2⟩, ⟨9, 4, 2⟩,
    ⟨9, 5, 2⟩, ⟨4000669, 0, 0⟩, ⟨40000669, 0, 0⟩, ⟨6, 8, 2⟩, ⟨6, 9, 2⟩,
    ⟨18, 9, 2⟩, ⟨1068, 8, 3⟩, ⟨48, 11, 2⟩, ⟨4, 13, 2⟩, ⟨408, 12, 3⟩,
    ⟨6, 15, 2⟩, ⟨4668, 13, 2⟩, ⟨108, 15, 2⟩, ⟨8068, 15, 2⟩, ⟨88, 18, 5⟩,
    ⟨6, 20, 2⟩, ⟨868, 19, 2⟩, ⟨9, 22, 3⟩, ⟨1068, 20, 2⟩, ⟨408, 22, 2⟩,
    ⟨468, 23, 2⟩, ⟨6, 26, 3⟩, ⟨9, 27, 2⟩, ⟨408, 26, 2⟩, ⟨1068, 26, 2⟩,
    ⟨808, 28, 3⟩, ⟨88, 30, 2⟩, ⟨80668, 28, 5⟩, ⟨8008, 30, 2⟩, ⟨168, 32, 2⟩,
    ⟨80668, 31, 2⟩, ⟨9, 36, 2⟩, ⟨100008, 32, 2⟩, ⟨6, 38, 7⟩, ⟨868, 37, 11⟩,
    ⟨468, 38, 3⟩, ⟨16608, 37, 2⟩, ⟨1008, 39, 2⟩, ⟨1068, 40, 3⟩, ⟨108, 42, 7⟩,
    ⟨6, 45, 2⟩, ⟨40068, 42, 2⟩, ⟨80668, 43, 3⟩, ⟨4008, 45, 2⟩, ⟨808, 47, 2⟩,
    ⟨1000008, 44, 2⟩, ⟨1000068, 45, 2⟩, ⟨100668, 47, 2⟩, ⟨8008, 50, 3⟩, ⟨1668, 51, 2⟩,
    ⟨4068, 52, 2⟩, ⟨18, 55, 2⟩, ⟨9, 57, 2⟩, ⟨866008, 53, 2⟩, ⟨1008, 56, 2⟩,
    ⟨10668, 56, 3⟩, ⟨1000608, 55, 2⟩, ⟨9, 62, 2⟩, ⟨108, 61, 2⟩, ⟨1600068, 58, 3⟩,
    ⟨6, 65, 2⟩, ⟨808, 64, 2⟩, ⟨808, 65, 2⟩, ⟨4606068, 62, 2⟩, ⟨868, 67, 2⟩,
    ⟨40608, 66, 2⟩, ⟨100668, 66, 2⟩, ⟨460068, 67, 3⟩, ⟨4006008, 67, 2⟩, ⟨46608, 70, 2⟩,
    ⟨16668, 71, 3⟩, ⟨8000668, 70, 2⟩, ⟨4600668, 71, 3⟩, ⟨9, 78, 3⟩, ⟨4606008, 73, 2⟩,
    ⟨1608, 77, 3⟩, ⟨800068, 76, 2⟩, ⟨16068, 78, 2⟩, ⟨88, 82, 2⟩, ⟨8668, 81, 2⟩,
    ⟨10068, 81, 5⟩, ⟨806668, 81, 2⟩, ⟨466068, 82, 2⟩, ⟨10008, 84, 2⟩, ⟨868, 87, 3⟩,
    ⟨400008, 85, 2⟩, ⟨166608, 86, 2⟩, ⟨4608, 89, 2⟩, ⟨1066008, 87, 2⟩, ⟨168, 92, 2⟩,
    ⟨8008, 92, 3⟩, ⟨800608, 91, 2⟩, ⟨8000068, 91, 2⟩, ⟨1660608, 92, 2⟩, ⟨1600608, 93, 2⟩,
    ⟨88, 99, 2⟩, ⟨866068, 96, 2⟩, ⟨4666008, 96, 2⟩, ⟨1006608, 97, 3⟩, ⟨40006008, 97, 2⟩,
    ⟨16008, 101, 3⟩, ⟨88, 105, 2⟩, ⟨88, 106, 2⟩, ⟨48, 107, 2⟩, ⟨8000668, 103, 2⟩,
    ⟨1008, 107, 2⟩, ⟨8008, 108, 2⟩, ⟨6, 112, 2⟩, ⟨866668, 108, 2⟩, ⟨460008, 109, 2⟩,
    ⟨16608, 111, 2⟩, ⟨806668, 111, 2⟩, ⟨400008, 112, 2⟩, ⟨806008, 113, 2⟩, ⟨86008, 115, 2⟩,
    ⟨10000668, 113, 2⟩, ⟨800668, 116, 2⟩, ⟨860668, 117, 2⟩, ⟨86006668, 116, 2⟩, ⟨1000668, 118, 2⟩,
    ⟨800068, 120, 2⟩, ⟨4060668, 120, 2⟩, ⟨10066668, 120, 2⟩, ⟨1006608, 122, 3⟩, ⟨48, 128, 7⟩,
    ⟨4606608, 124, 3⟩, ⟨1006068, 125, 2⟩, ⟨46068, 128, 2⟩, ⟨806668, 128, 2⟩, ⟨4068, 131, 3⟩,
    ⟨80000608, 128, 2⟩, ⟨1660068, 130, 2⟩, ⟨8006008, 131, 2⟩, ⟨106068, 133, 2⟩, ⟨860608, 134, 2⟩,
    ⟨8000008, 134, 3⟩, ⟨100008, 136, 2⟩, ⟨4000608, 136, 2⟩, ⟨8606608, 137, 2⟩, ⟨468, 142, 2⟩,
    ⟨860008, 140, 2⟩, ⟨4000668, 140, 2⟩, ⟨406008, 142, 3⟩, ⟨88, 147, 2⟩, ⟨800608, 144, 3⟩,
    ⟨10066008, 143, 2⟩, ⟨160668, 146, 2⟩, ⟨1008, 149, 2⟩, ⟨40068, 149, 2⟩, ⟨466068, 149, 2⟩,
    ⟨4660608, 149, 2⟩, ⟨46608, 152, 2⟩, ⟨866608, 152, 2⟩, ⟨4606068, 152, 2⟩, ⟨10060668, 152, 2⟩,
    ⟨4008, 157, 2⟩, ⟨8600068, 155, 2⟩, ⟨8660668, 156, 2⟩, ⟨8606008, 157, 3⟩, ⟨8608, 161, 2⟩,
    ⟨46068, 161, 2⟩, ⟨8606668, 160, 2⟩, ⟨8008, 164, 3⟩, ⟨4660608, 162, 3⟩, ⟨868, 167, 2⟩,
    ⟨4000068, 164, 2⟩, ⟨106668, 166, 2⟩, ⟨46666668, 165, 2⟩, ⟨8008, 170, 2⟩, ⟨1668, 171, 2⟩,
    ⟨80066068, 168, 3⟩, ⟨16668, 172, 2⟩, ⟨1600668, 171, 3⟩, ⟨806608, 173, 2⟩, ⟨800608, 174, 2⟩,
    ⟨40000668, 173, 2⟩, ⟨808, 179, 2⟩, ⟨166008, 177, 3⟩, ⟨866008, 178, 3⟩, ⟨1000008, 178, 3⟩,
    ⟨8060008, 179, 2⟩, ⟨800066008, 178, 2⟩, ⟨4668, 184, 2⟩, ⟨1600668, 182, 3⟩, ⟨1060608, 183, 3⟩,
    ⟨40068, 186, 2⟩, ⟨160008, 186, 2⟩, ⟨466668, 187, 2⟩, ⟨10006608, 186, 2⟩, ⟨1006068, 188, 2⟩,
    ⟨460608, 190, 3⟩, ⟨8000668, 190, 2⟩, ⟨8066008, 191, 2⟩, ⟨10060008, 191, 2⟩, ⟨46668, 195, 2⟩,
    ⟨860008, 195, 5⟩, ⟨9, 201, 2⟩, ⟨4660008, 196, 2⟩, ⟨10600068, 196, 2⟩, ⟨1008, 201, 2⟩,
    ⟨10668, 201, 3⟩, ⟨86006668, 199, 2⟩, ⟨806008, 202, 2⟩, ⟨8608, 205, 2⟩, ⟨106608, 204, 2⟩,
    ⟨100006068, 202, 2⟩, ⟨8066008, 205, 2⟩, ⟨86606668, 205, 3⟩, ⟨10600608, 206, 2⟩, ⟨16600008, 207, 2⟩,
    ⟨8006068, 209, 2⟩, ⟨16668, 212, 3⟩, ⟨4660068, 211, 3⟩, ⟨1600608, 212, 2⟩, ⟨100008, 214, 2⟩,
    ⟨4666608, 214, 2⟩, ⟨86066668, 214, 2⟩, ⟨16608, 218, 3⟩, ⟨80668, 219, 3⟩, ⟨406068, 219, 2⟩,
    ⟨4666668, 219, 2⟩, ⟨4008, 223, 2⟩, ⟨4660068, 221, 2⟩, ⟨46608, 224, 2⟩, ⟨4, 229, 2⟩,
    ⟨460066668, 222, 2⟩, ⟨1068, 228, 2⟩, ⟨16600668, 225, 2⟩, ⟨10000008, 226, 2⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem table_checked :
    (List.range 234).all (fun k => (rows.getD k default).check (k + 1)) = true := by
  decide +kernel

end PrimeBlocks

open PrimeBlocks in
theorem OMA.solution : OMA.R_oeis_a089771_R1.H1 := by
  intro n hn hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Row.sound hn (List.all_eq_true.mp table_checked k (List.mem_range.mpr (by omega)))
