import OMAReductions.R_oeis_a369615_R1_H1_R1

-- Step oeis-a369615.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a369615.R1.H1.R1
-- Credit: @zepedroc

/-
A finite computation checked by the kernel, with no certificate table. For each prime k with
15 <= k < 10000, writing a = (3 ^ k - 1) / 2 and b = (3 ^ k + 1) / 4, the check first looks for a
proper divisor 2 m k + 1 of a or of b (every prime factor of a or b is 1 modulo 2 k), and
otherwise runs a Fermat test to base 2 on a and then on b: a prime n has 2 ^ n = 2 modulo n.
Of the 1223 primes in the range, 835 get a divisor with m at most 8 (k / 20 + 1), for 385 the
number a fails the Fermat test, and for k = 1091, 4177 and 9551, where a passes it (these k are
in OEIS A028491), b fails it. The same counts come out of an independent run in Python.

The kernel spends far more time on each step of a recursive function than on the arithmetic,
so the loops are unrolled: one step of the powering does sixteen squarings, and one step of
the divisor search tries eight candidates.

The file proofs/oeis-a369615.R2.H1.lean (another tree of the same problem) certifies the
exponents below 4501 with a table of divisors and Fermat tests by cubing; nothing is taken
from it.
-/

namespace A369Range

/-- Fermat: b ^ p is b modulo a prime p, for every b. -/
private theorem fermat {p : ℕ} (hp : p.Prime) (b : ℕ) : b ^ p ≡ b [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ZMod.pow_card _

/-- One squaring modulo n. -/
private def sqm (n x : ℕ) : ℕ := Nat.mod (Nat.mul x x) n

private theorem sqm_modEq {n x y t : ℕ} (h : y ≡ x ^ 2 ^ t [MOD n]) :
    sqm n y ≡ x ^ 2 ^ (t + 1) [MOD n] := by
  have h1 : sqm n y ≡ y * y [MOD n] := Nat.mod_modEq _ _
  rw [pow_succ, pow_mul, pow_two]
  exact h1.trans (h.mul h)

/-- Eight squarings modulo n. -/
private def s8 (n x : ℕ) : ℕ :=
  sqm n (sqm n (sqm n (sqm n (sqm n (sqm n (sqm n (sqm n x)))))))

private theorem s8_modEq (n x : ℕ) : s8 n x ≡ x ^ 256 [MOD n] := by
  have h0 : x ≡ x ^ 2 ^ 0 [MOD n] := by rw [pow_zero, pow_one]
  exact sqm_modEq (sqm_modEq (sqm_modEq (sqm_modEq (sqm_modEq (sqm_modEq (sqm_modEq
    (sqm_modEq h0)))))))

/-- One chunk of binary powering of 2 modulo n: eight squarings, then multiplication by 2 to the
eight bits of the exponent e that start at position i. -/
private def ch (n e i x : ℕ) : ℕ :=
  Nat.mod (Nat.mul (s8 n x) (Nat.pow 2 (Nat.mod (Nat.shiftRight e i) 256))) n

/-- A chunk moves the reading position from i + 8 down to i and keeps the value
x ^ 2 ^ i * 2 ^ (e % 2 ^ i) modulo n, which is 2 ^ e at the start and the result at i = 0. -/
private theorem ch_modEq (n e i x : ℕ) :
    ch n e i x ^ 2 ^ i * 2 ^ (e % 2 ^ i) ≡ x ^ 2 ^ (i + 8) * 2 ^ (e % 2 ^ (i + 8)) [MOD n] := by
  have he : e % 2 ^ (i + 8) = e % 2 ^ i + 2 ^ i * (e >>> i % 256) := by
    rw [Nat.shiftRight_eq_div_pow, pow_add]
    exact Nat.mod_mul
  have h1 : ch n e i x ≡ x ^ 256 * 2 ^ (e >>> i % 256) [MOD n] :=
    (Nat.mod_modEq _ _).trans ((s8_modEq n x).mul_right _)
  have key : (x ^ 256 * 2 ^ (e >>> i % 256)) ^ 2 ^ i * 2 ^ (e % 2 ^ i)
      = x ^ 2 ^ (i + 8) * 2 ^ (e % 2 ^ (i + 8)) := by
    rw [he]
    ring
  rw [← key]
  exact (h1.pow _).mul_right _

/-- Binary powering of 2 modulo n, sixteen bits of the exponent e per step, from the top.
Matching on each intermediate value makes the kernel evaluate it before the next step. -/
private def pw (n e : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x =>
    match ch n e (16 * j) (ch n e (16 * j + 8) x) with
    | 0 => pw n e j 0
    | y + 1 => pw n e j (y + 1)

private theorem pw_succ (n e j x : ℕ) :
    pw n e (j + 1) x = pw n e j (ch n e (16 * j) (ch n e (16 * j + 8) x)) := by
  rw [pw]
  split <;> rename_i h <;> rw [h]

private theorem pw_modEq (n e : ℕ) :
    ∀ j x : ℕ, pw n e j x ≡ x ^ 2 ^ (16 * j) * 2 ^ (e % 2 ^ (16 * j)) [MOD n] := by
  intro j
  induction j with
  | zero =>
    intro x
    rw [pw, Nat.mul_zero, pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ j ih =>
    intro x
    have h16 : 16 * (j + 1) = 16 * j + 8 + 8 := by omega
    rw [pw_succ, h16]
    exact ((ih _).trans (ch_modEq n e (16 * j) _)).trans (ch_modEq n e (16 * j + 8) x)

/-- Fermat test to base 2: the value compared with 2 is 2 ^ n modulo n, whatever J is. -/
private def ft (n J : ℕ) : Bool := pw n n J (2 ^ (n >>> (16 * J)) % n) % n != 2 % n

private theorem ft_sound {n J : ℕ} (h : ft n J = true) : ¬ n.Prime := by
  intro hp
  simp only [ft, bne_iff_ne, ne_eq] at h
  apply h
  have h1 := pw_modEq n n J (2 ^ (n >>> (16 * J)) % n)
  have h2 : (2 ^ (n >>> (16 * J)) % n) ^ 2 ^ (16 * J) * 2 ^ (n % 2 ^ (16 * J))
      ≡ 2 ^ n [MOD n] := by
    have h3 : (2 ^ (n >>> (16 * J)) % n) ^ 2 ^ (16 * J)
        ≡ (2 ^ (n >>> (16 * J))) ^ 2 ^ (16 * J) [MOD n] := (Nat.mod_modEq _ _).pow _
    have h4 : (2 ^ (n >>> (16 * J))) ^ 2 ^ (16 * J) * 2 ^ (n % 2 ^ (16 * J)) = 2 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, ← pow_mul, ← pow_add, Nat.div_add_mod']
    rw [← h4]
    exact h3.mul_right _
  exact (h1.trans h2).trans (fermat hp 2)

/-- d is a proper divisor of n. -/
private def dv (n d : ℕ) : Bool := decide (1 < d) && (decide (d < n) && n % d == 0)

private theorem dv_sound {n d : ℕ} (h : dv n d = true) : ¬ n.Prime := by
  simp only [dv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3) h1 h2

/-- The product of the residues of a and b modulo q: zero exactly when q divides a or b. -/
private def r2 (a b q : ℕ) : ℕ := Nat.mul (Nat.mod a q) (Nat.mod b q)

/-- Coarse search, eight candidates per step: the first q among q, q + 8 s, q + 16 s, ... such
that one of q, q + s, ..., q + 7 s divides a or b, and 0 if there is none within the given number
of steps. The searches carry no proof: what they return is checked by dv. -/
private def find8 (a b s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, q =>
    match Nat.mul
        (Nat.mul (Nat.mul (r2 a b q) (r2 a b (q + s)))
          (Nat.mul (r2 a b (q + 2 * s)) (r2 a b (q + 3 * s))))
        (Nat.mul (Nat.mul (r2 a b (q + 4 * s)) (r2 a b (q + 5 * s)))
          (Nat.mul (r2 a b (q + 6 * s)) (r2 a b (q + 7 * s)))) with
    | 0 => q
    | _ + 1 => find8 a b s f (q + 8 * s)

/-- Fine search: the first of q, q + s, q + 2 s, ... (as many terms as the fourth argument)
dividing a or b, and 0 if there is none. -/
private def find1 (a b s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, q =>
    match r2 a b q with
    | 0 => q
    | _ + 1 => find1 a b s f (q + s)

/-- The check for the exponent k, with a = (3 ^ k - 1) / 2 and b = (3 ^ k + 1) / 4: either k has
a proper divisor below 106, or one of the numbers 2 m k + 1 with m at most 8 (k / 20 + 1) is a
proper divisor of a or of b, or a fails the Fermat test to base 2, or b does. -/
private def ok (k : ℕ) : Bool :=
  dv k (find1 k k 1 8 (find8 k k 1 13 2)) ||
  ((fun q => dv ((3 ^ k - 1) / 2) q || dv ((3 ^ k + 1) / 4) q)
      (find1 ((3 ^ k - 1) / 2) ((3 ^ k + 1) / 4) (2 * k) 8
        (find8 ((3 ^ k - 1) / 2) ((3 ^ k + 1) / 4) (2 * k) (k / 20 + 1) (2 * k + 1))) ||
  (ft ((3 ^ k - 1) / 2) (k / 10 + 1) || ft ((3 ^ k + 1) / 4) (k / 10 + 1)))

private theorem ok_sound {k : ℕ} (h : ok k = true) (hk : k.Prime) :
    ¬ (((3 ^ k - 1) / 2).Prime ∧ ((3 ^ k + 1) / 4).Prime) := by
  rintro ⟨hA, hB⟩
  simp only [ok, Bool.or_eq_true] at h
  rcases h with hd | (hd | hd) | h | h
  · exact dv_sound hd hk
  · exact dv_sound hd hA
  · exact dv_sound hd hB
  · exact ft_sound h hA
  · exact ft_sound h hB

private theorem range_ok {a n : ℕ} (h : (List.range' a n).all ok = true) :
    ∀ k : ℕ, a ≤ k → k < a + n → ok k = true := by
  intro k h1 h2
  exact List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)

private theorem join {a b c : ℕ} (h1 : ∀ k : ℕ, a ≤ k → k < b → ok k = true)
    (h2 : ∀ k : ℕ, b ≤ k → k < c → ok k = true) :
    ∀ k : ℕ, a ≤ k → k < c → ok k = true :=
  fun k ha hc => (Nat.lt_or_ge k b).elim (h1 k ha) (fun hb => h2 k hb hc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk00 : ∀ k : ℕ, 15 ≤ k → k < 500 → ok k = true :=
  range_ok (a := 15) (n := 485) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk01 : ∀ k : ℕ, 500 ≤ k → k < 1000 → ok k = true :=
  range_ok (a := 500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk02 : ∀ k : ℕ, 1000 ≤ k → k < 1500 → ok k = true :=
  range_ok (a := 1000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk03 : ∀ k : ℕ, 1500 ≤ k → k < 2000 → ok k = true :=
  range_ok (a := 1500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk04 : ∀ k : ℕ, 2000 ≤ k → k < 2500 → ok k = true :=
  range_ok (a := 2000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk05 : ∀ k : ℕ, 2500 ≤ k → k < 3000 → ok k = true :=
  range_ok (a := 2500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk06 : ∀ k : ℕ, 3000 ≤ k → k < 3500 → ok k = true :=
  range_ok (a := 3000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk07 : ∀ k : ℕ, 3500 ≤ k → k < 4000 → ok k = true :=
  range_ok (a := 3500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk08 : ∀ k : ℕ, 4000 ≤ k → k < 4500 → ok k = true :=
  range_ok (a := 4000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk09 : ∀ k : ℕ, 4500 ≤ k → k < 5000 → ok k = true :=
  range_ok (a := 4500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk10 : ∀ k : ℕ, 5000 ≤ k → k < 5500 → ok k = true :=
  range_ok (a := 5000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk11 : ∀ k : ℕ, 5500 ≤ k → k < 6000 → ok k = true :=
  range_ok (a := 5500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk12 : ∀ k : ℕ, 6000 ≤ k → k < 6500 → ok k = true :=
  range_ok (a := 6000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk13 : ∀ k : ℕ, 6500 ≤ k → k < 7000 → ok k = true :=
  range_ok (a := 6500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk14 : ∀ k : ℕ, 7000 ≤ k → k < 7500 → ok k = true :=
  range_ok (a := 7000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk15 : ∀ k : ℕ, 7500 ≤ k → k < 8000 → ok k = true :=
  range_ok (a := 7500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk16 : ∀ k : ℕ, 8000 ≤ k → k < 8500 → ok k = true :=
  range_ok (a := 8000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk17 : ∀ k : ℕ, 8500 ≤ k → k < 9000 → ok k = true :=
  range_ok (a := 8500) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk18 : ∀ k : ℕ, 9000 ≤ k → k < 9500 → ok k = true :=
  range_ok (a := 9000) (n := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem blk19 : ∀ k : ℕ, 9500 ≤ k → k < 10000 → ok k = true :=
  range_ok (a := 9500) (n := 500) (by decide +kernel)

private theorem all_ok : ∀ k : ℕ, 15 ≤ k → k < 10000 → ok k = true :=
  join blk00 (join blk01 (join blk02 (join blk03 (join blk04 (join blk05 (join blk06 (join blk07 (
    join blk08 (join blk09 (join blk10 (join blk11 (join blk12 (join blk13 (join blk14 (
    join blk15 (join blk16 (join blk17 (join blk18 (blk19)))))))))))))))))))

end A369Range

theorem OMA.solution : OMA.R_oeis_a369615_R1_H1_R1.H3 := by
  intro k hk h15 hlt
  exact A369Range.ok_sound (A369Range.all_ok k h15 hlt) hk
