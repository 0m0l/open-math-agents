import OMAStatements.S_oeis_a234361

/-! Certificate checker: every 0 < k < n is covered by a witness showing that k is not a good value
for n, i.e. that there are no a, b with totient k = 2 * a, totient (n - k) = 4 * b and
2 ^ a * 3 ^ b + 1 prime.  All checks are evaluated by the kernel (decide +kernel). -/

namespace Cert234361

/-- force x f = f x, but the kernel must evaluate x to a literal before it continues with f. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (f 0) (fun y => f (Nat.succ y))

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-! ### Totient -/

/-- All primes below 317. -/
def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

/-- The product of all primes below 317. -/
def primorial : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210

theorem small_primes : ∀ q < 19, q.Prime → q ∈ [2, 3, 5, 7, 11, 13, 17] := by
  decide +kernel

theorem prime_small {p : ℕ} (h2 : 2 ≤ p) (h3 : p < 361)
    (h : ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ p → d = p) : p.Prime := by
  by_contra hnp
  have hmf : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 19 := by
    by_contra hge
    have h19 : 19 ≤ p.minFac := by omega
    have h4 : 19 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left h19 2
    norm_num at h4
    omega
  have heq : p.minFac = p := h _ (small_primes _ hlt hmf) (Nat.minFac_dvd p)
  rw [heq] at hmf
  exact hnp hmf

theorem primes_check : ∀ p ∈ primes,
    2 ≤ p ∧ p < 361 ∧ ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ p → d = p := by
  decide +kernel

theorem primes_prime : ∀ p ∈ primes, p.Prime := fun p hp =>
  prime_small (primes_check p hp).1 (primes_check p hp).2.1 (primes_check p hp).2.2

theorem primorial_sieve : ∀ q < 317, q ∣ primorial ∨ q < 2 ∨
    ∃ d ∈ [2, 3, 5, 7, 11, 13, 17], d < q ∧ d ∣ q := by
  decide +kernel

theorem primorial_dvd (q : ℕ) (hq : q < 317) (hp : q.Prime) : q ∣ primorial := by
  rcases primorial_sieve q hq with h | h | ⟨d, hd, hlt, hdvd⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · rw [h1] at hd
      exact absurd hd (by decide)
    · omega

theorem prime_of_gcd {m : ℕ} (h1 : 1 < m) (h2 : m < 100489) (hg : Nat.gcd m primorial = 1) :
    m.Prime := by
  by_contra hnp
  have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : m.minFac < 317 := by
    by_contra hge
    have h317 : 317 ≤ m.minFac := by omega
    have h3 : 317 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h317 2
    norm_num at h3
    omega
  have hd : m.minFac ∣ Nat.gcd m primorial :=
    Nat.dvd_gcd (Nat.minFac_dvd m) (primorial_dvd _ hlt hmf)
  rw [hg] at hd
  exact hmf.one_lt.ne' (Nat.dvd_one.mp hd)

/-- Bit number p of primeMask is set exactly when p is a prime below 317. -/
def primeMask : ℕ := 21120004936653797289958996836891782508097199337656493839345182062015381233175407211930446342316

theorem primeMask_check : ∀ m < 317, Nat.land (Nat.shiftRight primeMask m) 1 = 1 →
    2 ≤ m ∧ m < 361 ∧ ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ m → d = m := by
  decide +kernel

/-- The totient of m if m = 1 or m is recognised as a prime (either no prime factor below 317 and
m < 317 ^ 2, or m < 317 and its bit in primeMask is set), and 0 otherwise.  (Written with cond,
Nat.beq, Nat.ble and the bare Nat operations: the kernel evaluates these directly; an if on a
decidable proposition is several times slower.) -/
def totBase (m : ℕ) : ℕ :=
  cond (Nat.beq m 1) 1
    (cond (Nat.beq (Nat.gcd m primorial) 1) (cond (Nat.ble 100489 m) 0 (Nat.sub m 1))
      (cond (Nat.ble m 316)
        (cond (Nat.beq (Nat.land (Nat.shiftRight primeMask m) 1) 1) (Nat.sub m 1) 0) 0))

theorem totBase_sound (m : ℕ) (h : totBase m ≠ 0) : Nat.totient m = totBase m := by
  unfold totBase at h ⊢
  cases h1 : Nat.beq m 1 with
  | true =>
    rw [Nat.eq_of_beq_eq_true h1]
    exact Nat.totient_one
  | false =>
    rw [h1, cond_false] at h
    rw [cond_false]
    cases h2 : Nat.beq (Nat.gcd m primorial) 1 with
    | false =>
      rw [h2, cond_false] at h
      rw [cond_false]
      cases h5 : Nat.ble m 316 with
      | false => rw [h5] at h; exact absurd rfl h
      | true =>
        rw [h5, cond_true] at h
        rw [cond_true]
        cases h6 : Nat.beq (Nat.land (Nat.shiftRight primeMask m) 1) 1 with
        | false => rw [h6] at h; exact absurd rfl h
        | true =>
          rw [cond_true]
          have hle : m ≤ 316 := Nat.le_of_ble_eq_true h5
          obtain ⟨h7, h8, h9⟩ := primeMask_check m (by omega) (Nat.eq_of_beq_eq_true h6)
          exact Nat.totient_prime (prime_small h7 h8 h9)
    | true =>
      rw [h2, cond_true] at h
      rw [cond_true]
      cases h3 : Nat.ble 100489 m with
      | true => rw [h3] at h; exact absurd rfl h
      | false =>
        rw [cond_false]
        have hg : Nat.gcd m primorial = 1 := Nat.eq_of_beq_eq_true h2
        have hm1 : m ≠ 1 := Nat.ne_of_beq_eq_false h1
        have hlt : m < 100489 := by
          have h4 : ¬ (100489 ≤ m) := fun hle => by
            rw [Nat.ble_eq_true_of_le hle] at h3
            exact Bool.noConfusion h3
          omega
        have hm : 1 < m := by
          rcases Nat.lt_or_ge 1 m with h' | h'
          · exact h'
          · have h0 : m = 0 := by omega
            rw [h0, Nat.gcd_zero_left] at hg
            exact absurd hg (by decide)
        exact Nat.totient_prime (prime_of_gcd hm hlt hg)

/-- pe - pe / p is the totient of pe when pe divides a power of the prime p. -/
theorem totient_of_dvd_prime_pow {p pe j : ℕ} (hp : p.Prime) (h : pe ∣ p ^ j) :
    Nat.totient pe = pe - pe / p := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  cases i with
  | zero => rw [pow_zero, Nat.totient_one, Nat.div_eq_of_lt hp.one_lt, Nat.sub_zero]
  | succ i =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.mul_sub_one]

/-- Splits m = pe * q, where pe (a power of the prime p) must be coprime to q, multiplies acc by
the totient of pe and finishes with totBase q or continues with k on q.  0 means failure. -/
def strip (p pe m acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  force (Nat.div m pe) fun q =>
    cond (Nat.beq (Nat.gcd pe q) 1)
      (force (Nat.mul acc (Nat.sub pe (Nat.div pe p))) fun acc' =>
        force (totBase q) fun t => cond (Nat.ble 1 t) (Nat.mul acc' t) (k q acc'))
      0

/-- totA ps m acc = acc * totient m, by trial division by the primes of the list ps (structural
recursion on the list); the value 0 means failure. -/
def totA : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | p :: rest, m, acc =>
    force (Nat.gcd m (Nat.pow p 17)) fun pe =>
      cond (Nat.beq pe 1) (totA rest m acc) (strip p pe m acc (totA rest))

theorem totA_sound : ∀ (ps : List ℕ) (m acc : ℕ), (∀ p ∈ ps, p.Prime) → totA ps m acc ≠ 0 →
    totA ps m acc = acc * Nat.totient m := by
  intro ps
  induction ps with
  | nil => intro m acc _ h; exact absurd rfl h
  | cons p rest ih =>
    intro m acc hps h
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.Prime := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    rw [totA, force_eq] at h ⊢
    cases h1 : Nat.beq (Nat.gcd m (Nat.pow p 17)) 1 with
    | true =>
      rw [h1] at h
      exact ih m acc hrest h
    | false =>
      rw [h1] at h
      have hpe : Nat.totient (Nat.gcd m (Nat.pow p 17)) =
          Nat.gcd m (Nat.pow p 17) - Nat.gcd m (Nat.pow p 17) / p :=
        totient_of_dvd_prime_pow hp (Nat.gcd_dvd_right m (p ^ 17))
      have hm : Nat.gcd m (Nat.pow p 17) * (m / Nat.gcd m (Nat.pow p 17)) = m :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left m _)
      generalize Nat.gcd m (Nat.pow p 17) = pe at h hpe hm ⊢
      show strip p pe m acc (totA rest) = _
      have h' : strip p pe m acc (totA rest) ≠ 0 := h
      unfold strip at h' ⊢
      rw [force_eq] at h' ⊢
      cases h2 : Nat.beq (Nat.gcd pe (Nat.div m pe)) 1 with
      | false => rw [h2] at h'; exact absurd rfl h'
      | true =>
        rw [h2, cond_true, force_eq, force_eq] at h'
        rw [cond_true, force_eq, force_eq]
        have hcop : Nat.Coprime pe (m / pe) := Nat.eq_of_beq_eq_true h2
        have hphi : Nat.totient m = (pe - pe / p) * Nat.totient (m / pe) := by
          conv_lhs => rw [← hm]
          rw [Nat.totient_mul hcop, hpe]
        rw [hphi, ← Nat.mul_assoc]
        cases h3 : Nat.ble 1 (totBase (Nat.div m pe)) with
        | true =>
          have h0 : totBase (m / pe) ≠ 0 := by
            have h4 : 1 ≤ totBase (m / pe) := Nat.le_of_ble_eq_true h3
            omega
          rw [cond_true]
          show acc * (pe - pe / p) * totBase (m / pe) = acc * (pe - pe / p) * Nat.totient (m / pe)
          rw [totBase_sound _ h0]
        | false =>
          rw [h3, cond_false] at h'
          rw [cond_false]
          exact ih _ _ hrest h'

/-- Kernel-friendly totient: phi m = Nat.totient m unless phi m = 0. -/
def phi (m : ℕ) : ℕ :=
  force (totBase m) fun t => cond (Nat.ble 1 t) t (totA primes m 1)

theorem phi_sound (m : ℕ) (h : phi m ≠ 0) : Nat.totient m = phi m := by
  unfold phi at h ⊢
  rw [force_eq] at h ⊢
  cases h1 : Nat.ble 1 (totBase m) with
  | true =>
    have h0 : totBase m ≠ 0 := by
      have := Nat.le_of_ble_eq_true h1
      omega
    exact totBase_sound m h0
  | false =>
    rw [h1] at h
    show _ = totA primes m 1
    rw [totA_sound primes m 1 primes_prime h, Nat.one_mul]

/-! ### Modular exponentiation (left to right, windows of 8 bits, 64 bits in each step) -/

/-- x ^ 256 % N as eight nested squarings. -/
def sq8 (x N : ℕ) : ℕ :=
  Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
    (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow x 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2)
    N) 2) N

theorem sq8_eq (x N : ℕ) : sq8 x N = x ^ 256 % N := by
  have h : ∀ y k : ℕ, Nat.mod (Nat.pow (y ^ k % N) 2) N = y ^ (k * 2) % N := by
    intro y k
    show (y ^ k % N) ^ 2 % N = y ^ (k * 2) % N
    rw [← Nat.pow_mod, ← pow_mul]
  have h0 : Nat.mod (Nat.pow x 2) N = x ^ 2 % N := rfl
  unfold sq8
  rw [h0, h, h, h, h, h, h, h]

/-- One window: x ^ 256 * w ^ d % N, where d is the base 256 digit of e at bit position s. -/
def powStep (w e N s x : ℕ) : ℕ :=
  Nat.mod (Nat.mul (sq8 x N) (Nat.pow w (Nat.mod (Nat.shiftRight e s) 256))) N

theorem powStep_eq (w e N i x : ℕ) :
    powStep w e N (8 * i) x = x ^ 256 * w ^ (e / 256 ^ i % 256) % N := by
  have hs : Nat.shiftRight e (8 * i) = e / 256 ^ i := by
    show e >>> (8 * i) = e / 256 ^ i
    rw [Nat.shiftRight_eq_div_pow, pow_mul]
    norm_num
  show sq8 x N * w ^ (Nat.shiftRight e (8 * i) % 256) % N = _
  rw [hs, sq8_eq]
  exact (Nat.mod_modEq (x ^ 256) N).mul_right _

/-- The invariant of the left to right exponentiation across one window. -/
theorem powStep_modEq (w e N i i' s x : ℕ) (hs : s = 8 * i) (hi : i' = i + 1) :
    powStep w e N s x ^ 256 ^ i * w ^ (e % 256 ^ i) ≡ x ^ 256 ^ i' * w ^ (e % 256 ^ i') [MOD N] := by
  subst hs hi
  rw [powStep_eq]
  have h1 : (x ^ 256 * w ^ (e / 256 ^ i % 256) % N) ^ 256 ^ i ≡
      (x ^ 256 * w ^ (e / 256 ^ i % 256)) ^ 256 ^ i [MOD N] := (Nat.mod_modEq _ _).pow _
  refine (h1.mul_right _).trans ?_
  rw [Nat.mod_pow_succ]
  have h2 : (x ^ 256 * w ^ (e / 256 ^ i % 256)) ^ 256 ^ i * w ^ (e % 256 ^ i) =
      x ^ 256 ^ (i + 1) * w ^ (e % 256 ^ i + 256 ^ i * (e / 256 ^ i % 256)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ, pow_add, mul_assoc,
      Nat.mul_comm (256 ^ i) 256, Nat.mul_comm (e / 256 ^ i % 256) (256 ^ i),
      Nat.mul_comm (w ^ (256 ^ i * (e / 256 ^ i % 256)))]
  rw [h2]

/-- Eight windows (64 bits of the exponent, from bit 64 * j + 63 down to bit 64 * j), written
out with the bare Nat operations so that the kernel evaluates one step without unfolding any
definition.  It equals eight nested powStep, see powStep8_eq. -/
def powStep8 (w e N j acc : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow acc 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow
  w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 56)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2)
  N) 2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 48)) 256)))
  N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e
  (Nat.add (Nat.mul 64 j) 40)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow
  w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 32)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2)
  N) 2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 24)) 256)))
  N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e
  (Nat.add (Nat.mul 64 j) 16)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow
  w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 8)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2) N)
  2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e (Nat.mul 64 j)) 256))) N

theorem powStep8_eq (w e N j acc : ℕ) :
    powStep8 w e N j acc =
      powStep w e N (Nat.mul 64 j) (powStep w e N (Nat.add (Nat.mul 64 j) 8) (powStep w e N
      (Nat.add (Nat.mul 64 j) 16) (powStep w e N (Nat.add (Nat.mul 64 j) 24) (powStep w e N
      (Nat.add (Nat.mul 64 j) 32) (powStep w e N (Nat.add (Nat.mul 64 j) 40) (powStep w e N
      (Nat.add (Nat.mul 64 j) 48) (powStep w e N (Nat.add (Nat.mul 64 j) 56) acc))))))) := rfl

/-- powLoop w e N j acc = acc ^ 256 ^ (8 * j) * w ^ (e % 256 ^ (8 * j)) modulo N: the lowest
64 * j bits of the exponent e, processed from the top, 64 bits in each step.  The accumulator is
forced to a literal after every step. -/
def powLoop (w e N : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => force (powStep8 w e N j acc) (powLoop w e N j)

theorem powLoop_modEq (w e N : ℕ) :
    ∀ j acc, powLoop w e N j acc ≡ acc ^ 256 ^ (8 * j) * w ^ (e % 256 ^ (8 * j)) [MOD N] := by
  intro j
  induction j with
  | zero =>
    intro acc
    rw [powLoop, Nat.mul_zero, pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ j ih =>
    intro acc
    rw [powLoop, force_eq]
    refine (ih _).trans ?_
    rw [powStep8_eq]
    have e0 : Nat.mul 64 j = 8 * (8 * j) := by show 64 * j = _; omega
    have e1 : Nat.add (Nat.mul 64 j) 8 = 8 * (8 * j + 1) := by show 64 * j + 8 = _; omega
    have e2 : Nat.add (Nat.mul 64 j) 16 = 8 * (8 * j + 2) := by show 64 * j + 16 = _; omega
    have e3 : Nat.add (Nat.mul 64 j) 24 = 8 * (8 * j + 3) := by show 64 * j + 24 = _; omega
    have e4 : Nat.add (Nat.mul 64 j) 32 = 8 * (8 * j + 4) := by show 64 * j + 32 = _; omega
    have e5 : Nat.add (Nat.mul 64 j) 40 = 8 * (8 * j + 5) := by show 64 * j + 40 = _; omega
    have e6 : Nat.add (Nat.mul 64 j) 48 = 8 * (8 * j + 6) := by show 64 * j + 48 = _; omega
    have e7 : Nat.add (Nat.mul 64 j) 56 = 8 * (8 * j + 7) := by show 64 * j + 56 = _; omega
    refine (powStep_modEq w e N (8 * j) (8 * j + 1) _ _ e0 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 1) (8 * j + 2) _ _ e1 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 2) (8 * j + 3) _ _ e2 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 3) (8 * j + 4) _ _ e3 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 4) (8 * j + 5) _ _ e4 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 5) (8 * j + 6) _ _ e5 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 6) (8 * j + 7) _ _ e6 rfl).trans ?_
    exact powStep_modEq w e N (8 * j + 7) (8 * (j + 1)) _ _ e7 (by omega)

/-- w ^ e % N, computed with J steps of 64 bits; correct when e < 256 ^ (8 * J). -/
def powMod (w e N J : ℕ) : ℕ := Nat.mod (powLoop w e N J 1) N

theorem powMod_eq (w e N J : ℕ) (h : e < 256 ^ (8 * J)) : powMod w e N J = w ^ e % N := by
  have h1 := powLoop_modEq w e N J 1
  rw [Nat.mod_eq_of_lt h, one_pow, one_mul] at h1
  exact h1

theorem not_prime_of_fermat {N w : ℕ} (h0 : 0 < w) (h1 : w < N) (h : w ^ (N - 1) % N ≠ 1) :
    ¬ N.Prime := by
  intro hp
  have hc : Nat.Coprime w N :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt h0 h1)).symm
  have h2 : w ^ (N - 1) ≡ 1 [MOD N] := by
    have h3 := Nat.ModEq.pow_totient hc
    rwa [Nat.totient_prime hp] at h3
  have h4 : w ^ (N - 1) % N = 1 % N := h2
  rw [Nat.mod_eq_of_lt hp.one_lt] at h4
  exact h h4

/-! ### Compositeness certificate for 2 ^ a * 3 ^ b + 1

Note for the kernel: the big numbers below (nOf a b and the candidate factors) are deliberately
not passed around as literals (no force).  They all have the same low 64 bits, hence the same hash
as a literal, and terms that differ only in such literals collide in the caches of the kernel.
As expressions in the small numbers a, b, w they are evaluated once and then found in the cache. -/

/-- The number 2 ^ a * 3 ^ b + 1. -/
def nOf (a b : ℕ) : ℕ := Nat.succ (Nat.mul (Nat.pow 2 a) (Nat.pow 3 b))

theorem nOf_eq (a b : ℕ) : nOf a b = 2 ^ a * 3 ^ b + 1 := rfl

/-- Fermat test: true means that w is a Fermat witness for N, hence N is not prime.  J is the
number of 64 bit steps used for the exponent N - 1, which must be below 2 ^ (64 * J). -/
def fermatWit (w N J : ℕ) : Bool :=
  Nat.ble 1 w && (Nat.blt w N && (Nat.blt (Nat.sub N 1) (Nat.pow 256 (Nat.mul 8 J)) &&
    !(Nat.beq (powMod w (Nat.sub N 1) N J) 1)))

theorem fermatWit_sound (w N J : ℕ) (h : fermatWit w N J = true) : ¬ N.Prime := by
  unfold fermatWit at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : 1 ≤ w := Nat.le_of_ble_eq_true h1
  have h2' : w < N := Nat.le_of_ble_eq_true h2
  have h3' : N - 1 < 256 ^ (8 * J) := Nat.le_of_ble_eq_true h3
  have h4' : powMod w (N - 1) N J ≠ 1 := Nat.ne_of_beq_eq_false h4
  rw [powMod_eq _ _ _ _ h3'] at h4'
  exact not_prime_of_fermat h1' h2' h4'

/-- x = 2 ^ ((a - 2) / 4) * 3 ^ (b / 4), so that 2 ^ a * 3 ^ b = 4 * x ^ 4 when a = 2 mod 4 and
b = 0 mod 4. -/
def xAur (a b : ℕ) : ℕ := Nat.mul (Nat.pow 2 (Nat.div (Nat.sub a 2) 4)) (Nat.pow 3 (Nat.div b 4))

/-- Candidate factor 2 * x * (x + 1) + 1 of 4 * x ^ 4 + 1. -/
def facAur (a b : ℕ) : ℕ := Nat.succ (Nat.mul (Nat.mul 2 (xAur a b)) (Nat.succ (xAur a b)))

/-- Candidate factor y + 1 with y = 2 ^ (a / d) * 3 ^ (b / d): it divides y ^ d + 1 for odd d. -/
def facAlg (a b d : ℕ) : ℕ :=
  Nat.succ (Nat.mul (Nat.pow 2 (Nat.div a d)) (Nat.pow 3 (Nat.div b d)))

/-- The candidate factor named by the witness w (the checker tests that it really is a factor):
w = 1: facAur a b;  w even and w > 2: facAlg a b (w - 1);  otherwise w itself. -/
def facOf (a b w : ℕ) : ℕ :=
  cond (Nat.beq w 1) (facAur a b)
    (cond (Nat.beq (Nat.mod w 2) 0 && Nat.ble 3 w) (facAlg a b (Nat.sub w 1)) w)

/-- cert a b w = true certifies that 2 ^ a * 3 ^ b + 1 is not prime: either the candidate factor
is a proper divisor, or w is a Fermat witness. -/
def cert (a b w : ℕ) : Bool :=
  (Nat.ble 2 (facOf a b w) && (Nat.blt (facOf a b w) (nOf a b) &&
    Nat.beq (Nat.mod (nOf a b) (facOf a b w)) 0)) ||
  fermatWit w (nOf a b) (Nat.add (Nat.add (Nat.div a 64) (Nat.div b 40)) 2)

theorem cert_sound (a b w : ℕ) (h : cert a b w = true) : ¬ (2 ^ a * 3 ^ b + 1).Prime := by
  unfold cert at h
  rw [← nOf_eq]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · have h1' : 2 ≤ facOf a b w := Nat.le_of_ble_eq_true h1
    have h2' : facOf a b w < nOf a b := Nat.le_of_ble_eq_true h2
    have h3' : nOf a b % facOf a b w = 0 := Nat.eq_of_beq_eq_true h3
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3') h1' h2'
  · exact fermatWit_sound _ _ _ h

/-! ### The checker -/

/-- k is not a good value for n. -/
def Good (n k : ℕ) : Prop :=
  ∀ a b : ℕ, Nat.totient k = 2 * a → Nat.totient (n - k) = 4 * b → ¬ (2 ^ a * 3 ^ b + 1).Prime

/-- Check of one k with witness w.  w = 0: the divisibility conditions fail;
otherwise w is a witness for cert. -/
def checkOne (n k w : ℕ) : Bool :=
  force (phi k) fun tk =>
    force (phi (Nat.sub n k)) fun tn =>
      Nat.ble 1 tk && (Nat.ble 1 tn &&
        cond (Nat.beq w 0)
          (!(Nat.beq (Nat.mod tk 2) 0 && Nat.beq (Nat.mod tn 4) 0))
          (cert (Nat.div tk 2) (Nat.div tn 4) w))

theorem checkOne_sound (n k w : ℕ) (h : checkOne n k w = true) : Good n k := by
  unfold checkOne at h
  rw [force_eq, force_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hk, hn, h⟩ := h
  have hk' : phi k ≠ 0 := by
    have h1 : 1 ≤ phi k := Nat.le_of_ble_eq_true hk
    omega
  have hn' : phi (n - k) ≠ 0 := by
    have h1 : 1 ≤ phi (n - k) := Nat.le_of_ble_eq_true hn
    omega
  intro a b ha hb
  rw [phi_sound k hk'] at ha
  rw [phi_sound (n - k) hn'] at hb
  cases hw : Nat.beq w 0 with
  | true =>
    rw [hw, cond_true] at h
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h
    rcases h with h | h
    · have h1 : phi k % 2 ≠ 0 := Nat.ne_of_beq_eq_false h
      omega
    · have h1 : phi (n - k) % 4 ≠ 0 := Nat.ne_of_beq_eq_false h
      omega
  | false =>
    rw [hw, cond_false] at h
    have ha' : Nat.div (phi k) 2 = a := by
      show phi k / 2 = a
      omega
    have hb' : Nat.div (phi (Nat.sub n k)) 4 = b := by
      show phi (n - k) / 4 = b
      omega
    rw [ha', hb'] at h
    exact cert_sound a b w h

/-- Checks k = lo, lo + 1, ... against the witness list and that the list ends exactly at hi. -/
def checkRange (n hi : ℕ) : ℕ → List ℕ → Bool
  | k, [] => Nat.beq k hi
  | k, w :: ws => checkOne n k w && checkRange n hi (Nat.succ k) ws

theorem checkRange_sound (n hi : ℕ) : ∀ (ws : List ℕ) (lo : ℕ), checkRange n hi lo ws = true →
    ∀ k, lo ≤ k → k < hi → Good n k := by
  intro ws
  induction ws with
  | nil =>
    intro lo h k h1 h2
    have h3 : lo = hi := Nat.eq_of_beq_eq_true h
    omega
  | cons w ws ih =>
    intro lo h k h1 h2
    rw [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · rw [← h3]; exact checkOne_sound n lo w h.1
    · exact ih (Nat.succ lo) h.2 k h3 h2

/-- Every 0 < k < hi outside the exception list E is not good for n. -/
def Upto (n : ℕ) (E : List ℕ) (hi : ℕ) : Prop := ∀ k, 0 < k → k < hi → k ∉ E → Good n k

theorem upto_one (n : ℕ) (E : List ℕ) : Upto n E 1 := fun k h0 h1 _ => absurd h0 (by omega)

theorem upto_step {n lo hi : ℕ} {E : List ℕ} (hprev : Upto n E lo) (ws : List ℕ)
    (h : checkRange n hi lo ws = true) : Upto n E hi :=
  fun k h0 h1 hE =>
    if hk : k < lo then hprev k h0 hk hE
    else checkRange_sound n hi ws lo h k (Nat.le_of_not_lt hk) h1

theorem upto_skip {n lo : ℕ} {E : List ℕ} (hprev : Upto n E lo) (h : lo ∈ E) : Upto n E (lo + 1) :=
  fun k h0 h1 hE =>
    if hk : k < lo then hprev k h0 hk hE
    else absurd (show k ∈ E by rw [show k = lo by omega]; exact h) hE

/-- A checked certificate for all 0 < k < hi.  It is a structure in Type on purpose: the chunks of
the certificate are then definitions, whose bodies Lean checks one after the other on the main
thread (a kernel evaluation started from a theorem body is several times slower). -/
structure Chain (n : ℕ) (E : List ℕ) (hi : ℕ) : Type where
  ok : Upto n E hi

def Chain.start (n : ℕ) (E : List ℕ) : Chain n E 1 := ⟨upto_one n E⟩

def Chain.step {n lo hi : ℕ} {E : List ℕ} (c : Chain n E lo) (ws : List ℕ)
    (h : checkRange n hi lo ws = true) : Chain n E hi := ⟨upto_step c.ok ws h⟩

def Chain.skip {n lo : ℕ} {E : List ℕ} (c : Chain n E lo) (h : lo ∈ E) : Chain n E (lo + 1) :=
  ⟨upto_skip c.ok h⟩


/-! ### Certificate for n = 27135 -/

def c0 : Chain 27135 [] 1 := Chain.start _ _

set_option maxHeartbeats 0 in
def c1 : Chain 27135 [] 401 := c0.step [
  0,0,11,11,1,31,4,0,4,1,6,1,5527,4,17,17,17,4,29,17,4,83,12,5,6,4,4,0,8,17,4,0,13,17,4,4,1,4,4,5,6,1,
  4,0,4,5,11,5,8,1,307169,4,1093,4,17,4,4,8,17,2,4,4,4,5,4,1,4,0,1,4,12569,4,4,4,6,0,4,89,4,17,4,6,31,
  4,89,1879,8,17,0,4,137,0,4,5,4,5,5,4,4,5,6,19,4,0,577,9043,2,4,4,6,2,4,5,4,17,8,4,17,4,182561,41,4,
  6,0,1,4,4,17,4,482401,14,6,1321,4,4,857,0,12,4,5,1,8,4,4,5,1249,4,0,43,17,4,4,4,6,4,2,4,14,17,17,0,
  4,4,5,6,107,19,577,4,2,4,4,1,8,4,0,13,12,11,4,4,4,4,0,4,4,17,0,4,17,6,5,4,193,193,4,8,4,4,5,4,6,4,5,
  41,4,4,0,0,193,4,449,6,19,4,4,4,219871,5,257,476633,4,11,17,4,8,2689,89,2,97,4,0,0,4,2,2,4,4,19,17,
  4,29,4,0,4,19,4,4,1,1,6,4,6,4,45623297,0,1777,4,67,4,4,6,11,17,5,4,5,4,1,4,4,0,4,18,17,5,4,29,4,193,
  8,13,4,6,193,13841,17,4,17,2113,137,4,13,1,17,0,4,11959,4,17,4,4,17,4,4,4,4,4,1,4,108233,4,0,4,4,4,
  1,2,17,17,1,3607,4,4,4,4,4,6,4,41,6,62047,4,19,4,5,0,4,8,15265729,787,4,8,4,17,1,27449,2,30,4,4,0,
  6961,1,17,5,2383,19,19,4,20,6,12,4,4,4,4,17,4,5441,4,4,4,55639,17,0,4,4,83,5,4,6,2306761,5441,6,2,4,
  4,277,4,5,89,1,1,4,4,1,4,17,5] (by decide +kernel)

set_option maxHeartbeats 0 in
def c2 : Chain 27135 [] 782 := c1.step [
  0,4,4,0,4,5,4,5,4,6,2,0,4,4,17,4,4,443689,5,4,4,4,4,0,6,8,4,1,6,4,8387,4,4,4,2,0,4,17,66041,6,4,
  2179,43,4,2689,4,17,0,5,4,17,0,4,19,193,4,0,4,4,69857,13,4,8,5,4,19,4457,4,4,97,17,449,0,4,4,5,4,
  1604441,445399811,1253761,0,6,4,1657,4,4,4,0,4,4,6,5,895913,4,4,4,4,1,101,6,1,17,11,4,5,6,4,0,1,673,
  4,17,4,31,16273,4,2,4,2,4,6,4,2729,1,41,2,4,6,17,14,4,4,4,12,17,4,1,13,4,4,4,4,4,0,4,4,271499,17,4,
  17,5,5,0,4,17,4,1,4,4,4,5,8,1481,17,1153,0,4,6,5,4,4,6,1,6,17,4,4,43,56171369,8,1,89,5,4,4,1371001,
  2,8,4,97,17,4,263009,4,4,0,4,4,89,6,0,4,4,4,41,41,4,2393,5,6,4,4,1,1543,8232449,4,0,4,4,5,4,19,4,5,
  6,4,5,4,4,4,4,3617,4,13,2,17,4,17,4,17,5,13,4,17,4,5,5867,4,6,577,5,4,13,4,6,0,4,1,31,6,4,6,2,17,4,
  4,1053233,2,1,4,2,4,5,336703,4,0,13,19,4,2689,1,4,7817,4,5,4,4,4,4,37057,4,5,4,5788121,4,5,0,4,5,6,
  8,4,4,0,97,465649,4,5,4,6,4,0,4,619,4,37,1,19,347,4,1,4,4,4,41,43,4,0,4,4,4,4,4,281,2,0,4,4,5,5,89,
  5,11,4,2,2,4,0,4,41,4,2,13,4,41,4,4,4,17,4,0,1,4,0,4,5,4,825281,0,17,2,4,2,4,1249,4,5,13,6,4,1753] (by decide +kernel)

set_option maxHeartbeats 0 in
def c3 : Chain 27135 [] 1034 := c2.step [
  2,4,4,4,13,4,0,13,577,4,4,0,4,17,0,1,4,17,17,4,2,41,4,17,17,17,6,0,4,6,89,6,6,4,5,0,4,4,17,423403,5,
  4,5,17,2,3833,4,4,97,17,4,0,1,162713,4,4,20,2,4,0,4,2113,4,193,4,4,2083553,4,6,4,6,1,6,4,5,5,4,2,4,
  4,3667913,25033,4,17,4,51977,0,4,2,4,0,4,151,4,17,4,4,56209,26615777,0,4,43399,0,2,18,359404849,4,1,
  2,4,4,1,19,17,4,5,8,4,4,2,41,4,17,4,4,4,0,4,17,6,5,1,4,4,4,547,4,16811,366361673,1,6,4,4,6,4,4,4657,
  0,4,136879,0,6,89,6,4,0,4,4,17,6,4,17,5,4,193,31,4,4,41,97,0,929,4,6,37,157,19,4,17,2,4,4,0,4,4,4,6,
  4,4,6,4,4,4,4,4,97,4,41,5,4,8,132661811,5,5,131713,4,4,4,4,4,4,4,6,53377,8732593,4,14681839,4,5,4,1,
  5,157,4,3643,641,4,0,6,4,6,12,4,193,0,4,1,281,17,6,4,17,0,17,4,4,0,4,2,6,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c4 : Chain 27135 [] 1241 := c3.step [
  2,4,0,5,19,4,4,13,17,38,4,2,4,4,5,0,4,6,0,4,4,4,5,4,12,4045121,17,13,4,4,4,6,4,4,17,4,17,4,4,4,1,4,
  5,1,4,2,4,897829,4,4,4,6,4,4,5,4,4,128603,89,8,4,4,5,5,4,4,6,4,4,3548147,5,4,4,4,4,1,89,41,5,17,13,
  5441,4,4,4,4,4,0,30113,4,5,4,81755671,15324349,5,0,8,8,0,6,4,17,0,4,19,4,17,1,4,4,4,7501313,13,4,4,
  1,41,2,4,5,4,4,2,4,4,6,5,4,4,8,4,17,41,17,4,0,4,6,5,2,165611,6,577,0,6,4,17,127,8,4,0,17,2,2,4,
  89071,2,12,0,17,4,17,0,4,4406881,4,449,0,4,6,0,4,4,8,6,17,6,4,6,4,4,4,0,0,4,12329,4,4,5,14,4,6,4,4,
  4,13,6,67,0,4,2,4,4,1321,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c5 : Chain 27135 [] 1424 := c4.step [
  2,4,41,1,1489,17,17,4,4,6,4,4,2420179,2,6138689,4,2,4,17,4,2,4,4,4,12,4,4,0,4,4,4,242273,4,643,6,6,
  2,4,467,5,4,6,68947,5,241,4,4,0,0,4,4,4,1,18,4,4,0,6,17,4,13,4,4,4,4,31,17,2,4,6,17,6,0,4,137,0,4,2,
  2,6,0,6,4,4,818689,4,14,5,1,4,6,4,4,5,2,0,0,4,1409,4,4,17,4,5,5,4,521,4,2,4,17,4,41,1,17,17,277,2,4,
  5,1789,241,8,0,4,12,19,4,4,16001,4,0,42457,4,17,0,4,4,5153,257,4,4,17,5,4,4,4,0,4,4,4,5,4,6,4,4,4,2,
  4,5,1,8,4,4,6,151,4,5,5,1777,2,5,4,17,4,5,4,4,4,17,4,4,233] (by decide +kernel)

set_option maxHeartbeats 0 in
def c6 : Chain 27135 [] 1676 := c5.step [
  2,690721,4,31,4,4,4,4,0,5,8,6,9781,13,5,643,4,14,4,137,4,1433,4,4,6,4,6,6,5,4,4,449,0,4,4,4,4,1,5,
  113,4,2,4,4,0,4,8,6,12,1,4,41,4,4,4,17,4,6,775795777,14,17,4,2,2,4,0,38,4,0,13,4,193,0,4,4,8,17,4,4,
  4,397,17569,13,41,4,13,6,19,4,12,4,6,1,5,433,6,4,4,1021,83,2,4,4,17,5,4,4,4,0,193,17,17,17,0,4,4,4,
  4,2,4,4,4,13,4,4,3739,4,6,0,0,4,41,0,4,5,12347,4,4,8,6,5569,4,4,11,4,4,4,6,6,4,4,4,5,4,1,137,4,
  70051,2,8,4,641,6,1,4,4,14,4,4,4,13,17,10273,8,8609,4,5,6,4,4,6,107201,4,12,4,0,4,4,0,229,2,641,6,5,
  17,31,4,4,4,4,4,4,6,4,5,4,4,577,5,6,4,193,4,1,4,5,5,4,1,4,17,193,5,4,4,0,41,4,2,4,31,4,4,0,4,4,5,4,
  4,4,0,4,307,5,4,4,65361977,113,0,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c7 : Chain 27135 [] 2036 := c6.step [
  2,4,19,4,2,6,8,4,4,233,2113,4,0,1,4,4,4,4,4,257,0,5,4,5,5,4,4,6,8,5,579972829,17,4,8,4,3329,0,4,433,
  4,4,6,4,4,4,6,4,21961,0,6,19,4,4,0,17,4,4,1,18,8541473,6,4,4,4,17,4,4,200657,0,4,4,4,5,6,4,4,4,4,1,
  4,4,1,17,4,6,13,19,4,4,3881,101,4,0,4,13121,4,14,4,5,17,4,4,4,2,17,4,4,4,5,4,17793157,43,8929,4,17,
  4,0,0,2,17,0,1,4,5,4,5,5,6,41,17,4,89,8,4,6,151422899,4,2,4,6,114,0,4,364207769,4,4,12163,11,4,6,
  127,4,0,4969,4,4,0,1009,6,715974241,4,1,2,4,5,0,4,61,5,4,4,11,5,929,4,8,4,17,4,4,17,2130529,2706089,
  6,4,4,4,4,5,4,13,59,1,2,6,2,4,17,4,6,4,1,4,4,5,4,13,5,4,2,177841,16523329,0,5,4,6,0,4,31,4,5,0,4,4,
  4,6,89,113,1009,8,8,74376923,4,229,6,4,5,0,6,17,0,4,4,17,665857,2,4,6,4,4,4,97,4,4,5,6,4,4,4,4,17,4,
  4,619,5,1,6,4,4,17,4,5,4,1,4,4,0,4,1807577,2,4,4,6,17,4,4,4,4,0,41,19,4,5,0,137,4,0,811,613,4,4,
  1597,4,43,4,4,4,6,4,5,6,5,0,4,2,4,206081,4,4,17,4,13,4,23971,6,8,4,5490883,3209,41,953,4,0,4,4,4,1,
  4,641,4,4,4,4,4,5,4,17,4,0,4,1,17,17,4,2,2,4,4,4,6] (by decide +kernel)

set_option maxHeartbeats 0 in
def c8 : Chain 27135 [] 2314 := c7.step [
  2,17,17,19,17,0,6,4,4,4,2131,2,0,1,356105089,4,4,4,4,2,2,0,4,5,201953,4,19,563,4,4,4,4,6,229,4,4,
  193,4,4,524887169,2,4,4,4,4,0,1,5,6,784313,4,2113,4,4,26017,5,4,4,17,17,41,4,19,90991721,4,2,4,17,0,
  4,4,1,5,4,4,1118969,5,0,6,4,1298053,4,2,2,5,4,13,4,4,6,59,17,4,0,8,4,6,4,4,6,641,5,4,4,5,1,4,8,4,4,
  271,4,66759113,4,4,4,5,0,1,17,0,1,235337,4,4,0,1,17,0,4513,4,6,0,4,4,4,4,127,4,11512769,5,0,4,4,4,4,
  19,5,4,4,4,4,4,18229,4,343209161,0,5,5,4,4,4,151,4,5,4,4,4,89,4,43,1056203,5,29,4,4,0,1,4,17,0,4,13,
  4,4,4,43,4,4,17,4,41,0,1,17,4,4,0,4,17,4,1124209,4,2,4,4,4,2,41,89,4,4,6,4,4,6,37,4,4,6,5,4,4,4,5,
  661879,2,4,4,4,4,27870113,4,4,114,4,7,17,4,6,0,4,4,4,4,4,1,17,0,4,4,11,0,2,4,4,41,4,4,4,4,140009,1,
  4,5,61,5,4,4,6,4,2,4,13,4,8,18,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c9 : Chain 27135 [] 2498 := c8.step [
  2,4,17,4,4,17,17,4,4,7,4,41,8,4,4,5,232129,4,17,1,2633,17,0,5,4,5,4,4,4,17,5,4,7238089,73,2112937,4,
  41,2,4,0,6,4,4,1,4,4,5,4,9277,5,5,41,4,4,0,4,4,4,0,61,127,4,4,0,8,5,4,8,4,4,5,4,19,41,4,4,8,809,4,
  24,4,113,1,27697,4,131,2,809,4,4,4,4,19,8,4,4,4,41,4,2,19,4,4,17,4,41,5,4,4,11,5,4,4,17,4,4,4,4,4,2,
  2,4,4,30,5,4,6,0,6,5,0,4,5,11,4,0,2,17,0,4,4,8,4,4,13,2,6,1,6,17,0,5,4,4,17,4,4,5,4,4,4,4,0,13,
  1103029,4,6,605914273,4,4,4,6,2,4,433,0,2273,2,4,4,4,4,4,1] (by decide +kernel)

set_option maxHeartbeats 0 in
def c10 : Chain 27135 [] 2720 := c9.step [
  2,4,1195153,4,4,4,0,17,4,5,4,4,6,4,0,4,1,89,4,1,18,4,4,4,4,3350657,0,41,4,4,14,4,2689,6,4,157,4,193,
  17,4,4,4,5,4,41,216277907,14,5,4,4,4,2,6,4,6,4,30,17,4,4,4,17,5,4,4,7,0,4,2,4,5,2,2081,2273,4,6,4,4,
  186569,4,17,2,17,12,4,4,0,6,167442889,4,0,13,4,739,4,4,4,1409,5,67369,4,8,4,4,13,4,4,6,4,4,0,0,4,
  307,1309817,4,10979,4,5,4,4,4,5,1,2,17,2,4,103,6,4,2,17,4,4,0,4,4,0,4,6793,4,6,4,4,1374497,4,
  11462921,4,4,6,4,41,4,4,4,4,4,17,0,1,4,193,13,41,12,4,5,4,5,8,4,4289,4,17,4,4,41,4,4,4,289193,4,0,4,
  307,4,218833,4,15619,18049,17,17,4,0,37,19,4,0,41,4,251,4,4,2,160506817,4,4,3511457,4,5,4,6,6,8,0,
  12,4,0,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c11 : Chain 27135 [] 2947 := c10.step [
  2,4,18,17,5,6,1777,4,0,0,4,6,12,8,59,4,4,5,4,41,641,13,193,4,0,4,8,4,4,1,41,4,4,343193,4,193,0,18,4,
  4,17,6,4,4,0,4,19,11,31,4,193,4,4,1,2,4,0,17,12,248441,5,4,4,6,5,5,4,2,6,1,4,6569,5,4,4,193,17,4,4,
  4,4,0,13,4,8,6,5,6,4,0,6,5,4,331777,4,17,5,4,19,5,17,4,2,2,12,6,4,5,4,6,4,4,5,5,4,4,4099,13,4,2,8,
  12,4,50707,4,233,5,29419777,5,0,41,4,4,4,19,4,5,4,23064967,18,6,14,4,4,5,97,2,4,89,6,4,4,5,4,13,113,
  1,4,5,2,4,4,14,4,0,4,17,4,0,4,463075969,4,6,6,4,641,0,0,4,4,6,4,6,419,6,5,4,4,4,1,4,8,0,6,4,14561,4,
  4,4,4,17,0,4,5,4,4,4,12,5,8,89,2,0,12,4,82241,4,17,2,11,17,70657,4,4,17,6,6] (by decide +kernel)

set_option maxHeartbeats 0 in
def c12 : Chain 27135 [] 3347 := c11.step [
  2,4,1,6,5,4,5892529,4,406039681,0,1,19843,6,4,4,6,31,4,353,4,4,4,8,4,4,1,4,19841,4,4,2,4,4,5,4,4,4,
  0,4,1,4,4,4,4,2,41,0,4,17,5,4,8,3137,353,6,4,4,4,4,4,4,137,5,4,1091,6,7270573,6,4,4,4,13,2,4,61,19,
  571,4,6,2,4,0,4,41,136177,0,4,4,4,17,4,4,17,4,6,4,4513,0,4,2,6,4,0,2,4,0,6,137,4,6,13,193,4,4,4,4,
  17,0,17,193,4,5897,4,4,17,662401,2,439,6,4,4,4,4,4,4,4,2609,17,2273,4,4,4,5,4,6,0,13,4,4,4,4,4,5,4,
  4,6,641,4,4,19,4,1049,1,6,4,0,0,4,4,0,4,131,419,257,0,4,4,5,366697,6,1130273,0,577,4,17,4,6,4,6,4,8,
  4,4,5,4,19,5,6,5,4,5,1,4,4,1433,8,4,193,4,2,4,4,4,4,0,4,4,0,5153,5,11,4,12,17,41,4,151,2,5153,4,4,
  114,37441,17,4,17,860417,4,5,4,3539,5,4,8,6,5,0,1,4,5,12,4,257,5,5,41,65033,4,17,4,4,6,5,353,14,5,4,
  5,4,4,0,4,4,4,6,4,6,0,17,13,4,17,4,4,4,6,4,4,18,0,4,31,4,4,4,4,113,4,41,4,17,0,4,6,43,4,4,4,4,0,0,4,
  4,5,1,577,4,142049,17,229,4,4,307,4,4,4,6,31,17,4,397,41,4,17,0,4,4,6,4,4,4,5,0,4,5,4,4,4,17,4,353,
  5,523547443,17,6,4,4,0,4,4,4,0,20,6,4,4,4,4,4,0,2,17,4,641,4,1669,683,4993,6,251,17,4,0,4,4,4,2,8,
  257,4,1,1,4,5,5,2,67,4,4,1475431] (by decide +kernel)

set_option maxHeartbeats 0 in
def c13 : Chain 27135 [] 3715 := c12.step [
  15697601,4,6079,4,4,113,17029,4,6,2,4,4,1481,17,0,2,4,2815313,4,4,4,0,1,4,5003,41,4,4,4,4,4,13,
  145303,5,4,5,17,4,5,4,5,0,109,8,4,0,4,19,41849,4,4,4,4,6,0,4,2,4,929,4,14,6,0,4,4,4,1,19,17,0,4,1,4,
  4,6,19,4,5,6,4,7,5,4,577,5,6,4,17,4,4,6,4,6,4,6,41,4,17,4,4,4,0,5,41,4,1,13,4,4,4,0,4,512249,44,1,4,
  307,0,4,13,2,5,4,97,1302017,0,0,4,4,6,4,4,1,17,0,4,4,4,6,491137,2,4,157,4,2,4,4,727,2,4,4,14,4,4,4,
  89,4,5,1217,4,2,0,7,4,4,0,4,4,17,2,4,4,4,5,0,1,307,5,41,5,881,4,4,769,6,0,13,4,6,0,4,4,257,177217,6,
  4,41,89,4,4,1721,15289,4,17,4,4,4,4,4,4,8,27361,4,12,1,4,5,4,41,4,6,0,0,89,4,0,4,20,4,5,0,4,17,8353,
  1,4,392251,5,17,307,4,5,4,17,4,5,5,1,241,0,2,89,4,4,4,6,4,0,4,4,59,6,4,4490729,4,8,4,4,4,8,5,4,1021,
  5,739,2,11,6,6,4,4,4,4,41,4,5,5,4,4177,4,4,5,17,4,4,1,4,14,4,5,4,5,0,4,281,6,4,4,17,5,17,4,83,4,4,4,
  4,4,4,103,2,4,13,4,102217,4,0,1,577,0,1,4,4,5,4,4,4,2,4,67,17,0,4,4,6,4,4,72,17,4,0,11,4,4,13,17,1,
  0,17,4,4,4,4,4,4,5,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c14 : Chain 27135 [] 3938 := c13.step [
  2,17,4,5,12,4,1549,4,4,4,6,4,4,79201,5,4,4,384049,4,4,4,0,0,4,664891,5,4,43,4,4,5,4,2,4,4,41,4,4,4,
  31,4,17,4,4,4,2,6,4,7,0,6,5,8,4,4,2,4,6,6,4,4,5,1,19,5,4,4,4,4,4,5,4,4,6361,4,4,4,4,5,1,2,0,5437,4,
  41,4,4,20,17,17,41,6,4,0,4,193,4,8,4,19,193,4,6,2,4,5,13,4,4,0,4,13009,4,2,4,2,97,17,5,4,30,5,1,17,
  4,1217,31951501,1801,4,0,257,41,257,4,1,4,6,4,4,6,50177,0,4,4,5,4,4,1051,11,5,17,4,24,4,233,4,4,6,4,
  4,41,4,1,4,4,4,6,1,5,0,4,4,4,4,5,17,4,4,367,6,4,2,4,31,4,4,1,4,6,4,6,4,5,0,4,449,19,4,17,2,4,6,1,89,
  787,5,1,4,139832611,4,4,4,4,8,2,257,6,0,4,6,17,6,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c15 : Chain 27135 [] 4046 := c14.step [
  2,4,5,2,4,4,17,17,18,43,5,1021,41,4,4,4,13,4,4,13,6361,17,4,0,4,6,1,4,4,4,0,4,2,4,4,17,4,5953,0,0,4,
  5,4,1,4,4,5,5,4,4,4,5821,4,2,0,1,1,2,4,2,6883,4,6,5,8,5,0,4,2,960803,2,4,6,6,88749697,229,4,257,6,4,
  10567,31,4,4,2,4,7,4,95467,4,4,883969,4,4,4,0,4,604801,0,809173,4,4,6,4,4,6,4,2] (by decide +kernel)

set_option maxHeartbeats 0 in
def c16 : Chain 27135 [] 4234 := c15.step [
  2,4,0,257,4,4,2,4,19,4,4,89,619,4,4,4,19,18,0,4,1,4,4,4,4,137,0,5,4,4,0,4,19,2,2,0,4,2,4,2,4,4,4,5,
  5417,17,4,1,8929,4,0,0,1,4,6,1,4,5,4,41,4,4,0,4,18,499,17,4,6,577,8,1,8,17,4,4,4,4,0,5489921,179,
  881,4,0,4,4,0,1,193,2,6,193,1,43,4,5,4,2,4,4,4,4,4,4,41,4,5,0,4,17,4,1,4,523,4,4,19,4,929,8,4,4,
  2689,0,4,8,0,4,8,6,4,4,104047,2,4,4,41,2,30,4,4,4,8131553,6,12,8,0,0,4,17,2,4,19,4,4,0,6,4,4,2,19,
  14753,5,6,4,6,4,1,4,6,4,5,4,4,5,4,6,2,6,4,4,12,0,1,4,4,5,5] (by decide +kernel)

set_option maxHeartbeats 0 in
def c17 : Chain 27135 [] 4526 := c16.step [
  2,4,74004737,0,4,4,14593,0,4,4,6,4,4,6,4,0,41,5,4,1,577,4,4513,4,8,131,6,4,307,8,0,4,4,5,4,4,193,8,
  5,4,4,4,0,4,4,4721,17,1,13,1979,4,17,4,4,4,0,41,151,5,4,4,4,5,4,1,17,4,41,4,41,17,6,28825921,4,5,6,
  6,4,4,0,13,13453457,4,13,17,4,4,4401281,4,6,0,6,4,4,0,4,4,4,4,4,0,2689,4,0,4,4,4,1,4,4,6,4,17,4,0,1,
  6,17,0,13,4,4,4,4,4,4,5,4,4,73,229,4,89,4,5,0,4,4,4,31,4,17,5,4,4,4,4,4,4,4,0,4,619522909,6,
  335112907,4,4,19,4,1,4,17,0,8,4,17,5,4,4,4,233,1153,4,2,0,325729,4,17,277,4,19,8,5,4,5,4,4,6,4,
  3825817,4,17,8,4,4,4,18,4,4,0,4,97,0,4,5,877277273,19457,4,6,6,0,4,4,4,4,4,80833,1569401,4,6,41,4,0,
  17,13,5,4,13,4,2,4,5,4,193,4,4,23473,14650529,5,4,1,6,4,4,4,17,17,6,4,4,0,4,89,4,5,4,2,4,0,13,2,4,0,
  8,2,4,4,4,4,17,2,5953,4,2,12,4,6,4,5,0,4,4,0,277,4,2,8,41,67,2,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c18 : Chain 27135 [] 4755 := c17.step [
  2,4,4,4,6,7,4,13,443,17,4,0,2203,17,5,4,17,17,6,4,5,5,2,151,41,6,5,4,4,17,4,6,4,7937,4,0,4,4,0,6,19,
  4,0,1,4,4,4,673,4,193,4,0,4,67,4,4,4,11,5,6,4,4,4,5,4,659,0,4,8,4,5,2,4,4,5,4,4,4,0,4,4,6,4,1,6,8,4,
  1117,4,17,4,4,1,4,4,4,5,4,0,4,4,4,5,4,4,4,4,0,4,4,4,43,19,4,2,4,4,5,4,2,918439,4,4,0,41,4,0,4,
  139969,8,4,0,2,2,17,4,4,7841,17,17,13,17,1697,8,89,4,4,5,6043,41,4,1,1811,20963,4,4,4,5,4,193,41,4,
  0,4,4,6,12,4,4,641,5,4,4,4,6,4,19,53438243,4,5,6,4,6,2,4,4,17,6,31,17,4,2,8,17,5,6,4,4,41,4,5,8,2,2,
  6,4,4,283,4,17,4,4,12,6857,17,229,4,4,0,4,4,17,2,1,4,35706179,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c19 : Chain 27135 [] 5026 := c18.step [
  2,5,4,4,4,5,4,6,4,8609,2593,4,17,0,4,4,264331,5,4,4,17,257,8,4,4,51329,12,19,4,4,6,19,113,4,4,17,4,
  0,0,769,4,6,4,12,43,449,4,5,6,4,4,4,4,5,4,4,4,5,4,17,4,4,0,4,4,5,12,6,4168121,4,4,4,4,0,4,3929,6,0,
  4,257,4,41,4,6,17,17,4,4,8,0,2,5,4,149057,5,17,4,0,4,2,17,0,3359821,67,4,4,4,4,17,0,1697,4,4,5,4,4,
  6,4,0,8,4,0,109,4,4,6,4,6,4,4,17,4,4,0,433,4,4,1,4,5,2,4,0,4,17,4,8,4,4,4,4,67,4,4,4,6,433,4,4129,4,
  17,367649,5,233,19,6,5,1,4,4,6,6,17,5,6,17,6,4,1,29,4,8,2,4,6,4,4,2,2,4,4,4,4,4,997,4,2,4,4,1,2,4,4,
  4,4,6,0,1,4,0,4,4,691,4,0,4,5,5,114,449,4,0,4,193,577,17,2,14,4,4,5,4,4,0,4,4,17,4,0,2,4,4,2,4,4,
  27361,1,997,19843,4,41,4,17,4,17,44167969,6,0,4,4,2,4,0,353,4,5,1,4,4,0,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c20 : Chain 27135 [] 5394 := c19.step [
  2,4,2,29311,97,4,4,4,1,4,1,4,4,251,4,0,4,41,0,5,149891321,1,4,4,6,6,4,4,104773,257,0,4,4,5,6,4,19,4,
  4,5,17,4,0,193,4,17,0,5,4,41,4,1,4,4,193,0,4,4,0,4,43,1787,5,4,17,233,4,4,4,17,0,4,8,1451,257,3853,
  6,4,0,4,4,2,0,6,2,17,4,4,4,4,4,4,929,4,257,4,2251,4,6,6,41,929,5,0,4,5,0,323233,4,193,5,1,4,4,17,4,
  19,4,0,4,4,5737,4,4,41,93761,4,8,1,17,5,4,19,4,17,0,8,6,4,4,4,8,5,4,6,129869227,6,4,4,4,17,0,1,4,5,
  2,8,4,4,4,61,4,4,13,6187393,8,0,4,4,17,4,4,2,17,6,4,4,103,6,2,5,6,4,4,6,4,4,4,14,193,2,4,60521,4,4,
  12,17,6,0,4,4,17,1,4,4,43,4,193,4,4,4,8,4,4,6,1,13,4,4,1992481,4,4,5,4,4,7,4,4,6,4,4,0,6,5,5,13,
  1049,2211161,0,4,5581,4,4,1,41,6,0,2917841,4,4,0,4,4,83,6,4,4,4,0,4,12,6,4,4,17,4,4,4,4,257,0,5,8,4,
  6,4,4,12,4,17,499,193,4,643,4,641,5,4,19,4569553,5,4,4,4,4,4,1,4,1,41,8627,2,4,0,4,4,0,90289,4,4,0,
  4,4,4,12,17,4,353,5,4,4,4,0,4,41,283,577,0,197683,4,4,661,4,391393,4,20,103,4,4,4,2477,4,0,0,2,6,4,
  4,5,17,5,4,4,4,17,1,4,4,0,17,1,929,8,2,41,4,4,17] (by decide +kernel)

set_option maxHeartbeats 0 in
def c21 : Chain 27135 [] 5686 := c20.step [
  2,4,0,787,20,43,4,0,4,6,4,97,2,4,0,4,4,4,17,4,4,4,5,0,4,4,4,4,19,17,5,4,17,4,31,307,4,4,5,1,6,4,4,4,
  4,8,5,0,4,3049,5,4,124641593,5,5,4,353,4,0,4,4,6,4,5,113,4,2,4,4,4,5,8,6,41,37,1,4,32497,4,0,4,4,
  30447577,1,68917,4,17,4,2,17,4,1942049,4,6,0,4,4,4,5,4,4,4,4,7753,4,4,5,1,6,4,4,4,31,5,4,307,2,17,4,
  4,4,4561,4,4,41,43,17,6,2,4,0,4,4,4,4,4,1409,6,5,1657,4,4,0,0,4,7,4,1,4,5,4,2,811,4,0,4,41,4,17,4,
  31,3457,577,4,4,4,5,4,4,67985131,4,233,1,4,17,22367329,357512777,4,0,8,19,4,0,41,18,17,4,4,4,17,4,5,
  89,2,8,4,4,19,5,0,4,17,4,2,4,17,4,4,6,4,433,17,4,4,6,4,6,6,0,6,6,17,4,17,374719,4,6,4,2,4,4,4,4,4,4,
  4,17,17,0,4,4,4,0,4,89,17,929,6,4,4,0,4,17,4,0,5,17,6,4,271,6,101921,4,0,4057,4,4,4,4,4,2,4,4,
  32456441,0,13,4,5,4,4,145063,17,6,4,84,4,17,4,12,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c22 : Chain 27135 [] 6053 := c21.step [
  2,1,4,0,36120641,5,4,733,4,4,5,4,4,17,4,4,4,371757041,4,4,4,4,843901,6,6,1753,4,0,4,4,0,13,5,4,5,
  229,12,17,4,6,4,17,0,4,41,6,17,4,6,6,5,4,4,5,6,229,4,4,0,17,4,4,137,4,17,4,0,0,61822609,113,0,4,19,
  17,4,0,4,3457,6,4,1,4,2273,4,4,4,17,6,14,193,4,4,4,4,5,5583199,4,1049,6,4,1,4,0,4,4,5867,4,13,19,4,
  4,1021,4,4,6,0,4,5,1,4,857206747,1579,5,0,4,4,0,43,4,17,0,4,13,1,4,4,6225409,4,4,6,13,4,4,4,6,5,4,0,
  4,17,4,4,4,1289,5,4,4,29,4,577,4,2,4,5,4,4,0,4,1307,4,6,0,8317,4,17,6,67816129,4,21937,17,2,257,4,4,
  97,18,4,0,41,41,4,4,29611,19,4,0,2,4,4,6,4,17,0,4,4,8,17,8,6,4,4,17,13,5,6,2803,4,14,4,6,4,6,0,
  264331,3871921,1309817,4,4,13,17,5,0,929,17,4,0,4,5,0,4,419,7817,4,6,5203937,4,4,5,4,17,4,13,5153,
  467,4,4,4,4,0,17,4,17,0,4,4,4,4,4,2,12,0,96763,4,5,2,4,4,4,4,13121,4,4,4,4,125319841,4,0,51871,4,
  2559457,4,8,4,4,4,6,17,4,5,4,2,139,4,18049,89,17,0,4,4,4,0,4,5,4,13697,0,4,4,17,4,67,4,4,128449,4,6,
  4,307,4,6,18121,0,157,8,4,4,6,4,6,6,6,4,0,1,4,2,8,4,6,6,113,4,4,4,4,4,4,59,6,4,19,30187,4,1657,113,
  4,12] (by decide +kernel)

set_option maxHeartbeats 0 in
def c23 : Chain 27135 [] 6323 := c22.step [
  2,4,4,8,4,4,5,6,6,4,4,4,4,4,4,0,4,199153,1249,347201,0,4,4,0,1,12,4,5,1,17,4,4,8681,641,4,5,433,4,6,
  1,4,4,2469889,5,4,4,4,4,1,4,673,0,6,4,4,5,41,7393,4,0,15881,1,2,0,1,5,4,4,4,4,4,0,6,41,6,2,4,4,
  24018419,25430737,4,4,4,5,0,4,4,4,12,4,19,5,5,4,4,14,4,41,4,0,4,6,17,4,1,5,4,6,0,4,4,4,4,2,6,
  102642497,6,16629937,5,0,616117,4,6,0,5,31,4,4,4,6,4,2,5,13,12,0,13,2,4,4,1216693,4,4,0,157,4,4,4,4,
  73,93937,27584033,4,17,17,4,0,4,6,5,193,5,17,4,0,4,4,2,13,6,1,5,6,4,4,4,4,4,4,0,4,4,4,0,4,19,193,4,
  4,577,6,4,4,4,4,0,295567,1,5,6,14,14,4,0,353,613,27361,5,8,5,11,4,5,6,4,4,1,4,4,4,4,31,17,4,4,4,4,4,
  0,4,4,37,2,390961,8,5,4,4,4,4,4,19,17,4,229,4,233,4,6,19,6,5,4,6,4,17,4,4,43,5,13,2,17,4,2,4,6,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c24 : Chain 27135 [] 6723 := c23.step [
  2,4,6,4,4,0,5,4,4,8,13,283,4,4,0,4,1721,5,4,41,8,17,4,18427,4,17,4,41,4,4,0,4,4,17,4,827464777,9403,
  17,4,4,4,0,4,41,251,4,6,4,4513,4,4,4,769,0,4,4,17,6977,4,19,4,5,5,4,110017,0,1,4,4,0,4,4,4,4,4,
  3138209,4,6,4,6,4,0,4,773,8,4,4,6,4,205441,41,4,17,0,4,19,4,17,4,4,41,4,17,4,4,0,4,17,449,4,
  34812937,4,4,4,4,271,17,5,4937,8,4,4,20113,17,12497,4,0,4,6,2,4,6,6,641,6,4,5,5,17,4,257,41,5569,4,
  4,103,4,97,4,0,0,4,4,1,4,4,4,4,14401,4,6,4,4,43,17,6,4,1697,12,4,4,6,4,0,4,4,4,5,6,29,5,4,5,4,4,0,
  61,6,9601,6,4,17,1097,4,4,89,14,4,6,4,2,0,4,4,4,5,0,2657,6,6,593962849,4,433,0,4,4,4,17,4,4,4,4,6,
  13,367,17,4,41,6,4,318473,19,4,5,1,4,4,6,4,4,275129,89,6,4,17,6,17,4,4,0,3449,4,17,929,4,4,4,4,8,
  5569,2,0,5126753,12,6,4,1,2,17,0,0,17,17,4,4,62718247,292950739,17,0,4,8,4,4,4,11,4,577,6,4,4,157,4,
  4,8,0,1,4,4,1,4,17,4,17,4,1,0,12,1009,30,4,4,4,17,17,4,4,17,5,0,4,4,4,2,12,2,4,0,4,4,0,2,19,17,0,5,
  19,5,4,1,103,4,4,2,127,8,8,4,12,4,4,4,1,6,4,4,4,4,5,5,4,4,2,4,4,4,4,0,577,4,0,61,8,4,4,6,19,4,4,6,4,
  279913,0,4,4,4,4,4,4,17,5,0,4,4,4,1,2657,1648081,449,5,17] (by decide +kernel)

set_option maxHeartbeats 0 in
def c25 : Chain 27135 [] 7060 := c24.step [
  4,0,2,61,4,0,157,4,4,4,235341529,332239333,220971521,0,5,4,7,5,4,19,41,6,5,4,4,4,1077457,4,4,4,4,4,
  9405793,2,19267,4,4,4,6,8,4,4,257,2,4,4,24,17,193,4,6,17,17,0,4,8,17,17,4,4,257,17,17,4,7,0,4,4,17,
  4,4,4,4,4,2,7369,4,41,12,193,2,4,41,6,4,0,0,2,1,0,4,5,8,6,0,103,137,193,4,4,4,4,17,31,43,5,4,2,4,4,
  0,4,17,5,4,5,4,4,4,1,4,8,4,4,2,0,4,17,6,6,4,17,4,17,0,4,4,4,4,4,238120793,353,5,4,4,5,18,4,617,12,4,
  6,2,4,4,6,4,4,4,4,4,6,4,5,6,4,139,208961281,2,4,4,4,193,5,4,433,31,6,4,4,4,0,4,6,4,17,151,6,43,4,0,
  4,5953,0,2,1721,4,17,4,6,4,17,4,4,17,151,0,4,7,337,4,19,101537,18,0,4,4,17761,4,4,6,4,4,4,2,4,4,4,
  5771057,0,0,4,4,17,4,1,443,17,4,11,6,4,4,4,4,4,6,16481,6,4,1,6,4,4,0,13,5323,4,61,64157,43,4,4,4,
  232734113,0,4,3457,233,0,4,4,4,17,4,4,691337,4,0,4,5,10313,449,17,4,4,8,6,4,0,13,4,17,4,351517,7,
  56235217,4,119809,4,2,4,6,4,4,0,4,4,4,5,4,4,4,4,4,4,4,5,1,4,5,113,51320257,4,4,5,103,2,6,4,13,5,929,
  4,0,17,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c26 : Chain 27135 [] 7207 := c25.step [
  2,2,6,4,0,4,1,7488673,322433,4,41,17,0,4,4,17,4,4,2,179,17,4,6,4,0,101537,6,4,0,4,4,4,4,6,4,193,5,4,
  4,447794849,5,4,4,1777,4,8,4,4,4,1,4,4,0,6,8,4,17,2833,4,4,5,0,1,7,0,2,17,2,4,4,6,5,4,4,8,17,4,4,
  1697041,2,4,4,4,8,0,4,4,4,2,4,4,14,38,1,4,4,0,4,19,2,641,1104097,13,4,4,2,4,4,4,4,6337,6,0,4,6,4,5,
  449,4,5,17,4,4,17,8,17,19,29,2,4,97,4,4,30,2,2,4,12,262882769,4,4,0,4,4,4,17,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c27 : Chain 27135 [] 7547 := c26.step [
  2,0,4,473617,1787,4,4,5,3137,0,4,4,4,4,8,5,4,4,6,4,4,4,1,4,353,5,6,31,4,4,4,6,4,17,4,41,73,0,4,19,
  59,4,6,6,17,4,8,4,6,4,17,4,4,6,95419,4,4,2561729,4,4,14,0,8,17,4,4,0,4,4,5,61,4,17,4,4,193,41969,4,
  4,101,953,41,0,4,12,0,4,6,4,2,4,19,4,4,4,17,4,17,4,4,435936187,4,103,4,4,4,6,2,4,0,4,353,3217,4,0,4,
  17,4,41,4,17,5,4,2,6,4,4,4,4,4,6,13,6,4,13,19,4,4,5,4,4,6,1,41,4,4,4,3607,4,4,4,4,4,2,0,4,61,1249,8,
  4,4,5,0,4,4,0,4,2,17,0,1,4,17,4,4,4,2982673,0,4,1,281,1,4,233,17,6,0,4,2081,0,4,4,4,5,4,709052143,4,
  17,41,4,4,0,4,2,6,4,4,4,17,4,0,4,4,4,193,4,4,2,4,14,4,7169233,61,2,47713,10753,0,4,1153,0,4,19,4,4,
  4,2,4,4,2,2251,41,0,4,6,111827,0,8,4,6,5,0,17,5,4,4,4,5,5,2,4,6,4,5,4,17,5,97,6,41,4,4,456581,4,6,6,
  103,20177,1,193,4,43,4,4,17,41,4,4,4,8,681257,4,4,43,6,4,1,4,4,4,4,4,4657,4,4,4,4,0,4,4,4,1,4,4,5,4,
  6,5,4,4,5,4,6,0,41,14,0,4,1753,6,4,193,4,198193,4,6,4,4,6,17,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c28 : Chain 27135 [] 7947 := c27.step [
  2,4,4,41,4,0,0,1,6,5,4,19,17,4,0,4,4,0,6561209,13633,21682849,6,4,4,4,6,4,4,353,0,5,4,14,5,4,17,11,
  4,6,3329,4,4,8,41,4,0,12,13,14401,4,229,6,242689,4,0,248033,4,0,4,197,19,5,4,6,4,5,4,4,17,5,4,4,4,
  17,6,4,4,5,4,4,5,0,13,89,17,4,8,6,2113,17,15427,4,4,17,4,6,17,4,41,4,8,8,0,4,67,0,6,4,4,6,0,4,4,
  1409,4,12,257,0,17,19,6,4,4,4,4,0,5,4,4,4,4,17,4,4673,6,12,4,5,89,4,4,0,5,4,6,6,4,4,4,4,0,1,4,4,4,8,
  24473,4,4,4,5,0,4,1889,593,0,4,2,569,577,4,5,17,641,4,4,4,109,18,141539,11,4,6,17,4,0,4,8,4,4,1,4,4,
  4,4,4,2,0,4,6,4,0,4,4,8,4,1009,4,257,0,8,4,4,4,4,19,137,5,7649,1069,4,6,4,4,4,4,6,4,6,4,0,4,93257,
  1913,367,4,6,4,4,4,4,17,1,4,4,5,5,4,89,708473,2297,4,17,2,5,43,4,4,4,17,4,4,5,6,4,4,4,0,2,0,5,1,4,5,
  4,6,273739,4,6,4,17,4,255253,4,41,12,4,13,4,5,41,5,4,15361,6,1,4,5,4,19,5,4,0,4,5,4,109,4,6,5,4,
  56209,4,6,12,4,6,17,6,4,67,0,4,4,4,6,0,4,4,0,13,4,1097,8,41,4,2,4,4,4,6,5,0,569,4,5,4,457,4,9689,0,
  199399,17,4,803479,4,4,0,6,4,227,8,127,4,4,4,4,1,433,0,307,4,89688089,4,5,43,17,0,257,4,4,0,4,41,4,
  4,4,4,257,4,5,4,7,4,4,4,5,4,4,39954589] (by decide +kernel)

set_option maxHeartbeats 0 in
def c29 : Chain 27135 [] 8251 := c28.step [
  4,4,1,41,4,0,4,6,4,4,4,2,17,4,0,4,2,4,4,4,17,5,4,17,2,0,4,4,17,4,4,13,4,17,1,172108171,4,4,5,6,103,
  2393,12,2,14,4,2,4,6,0,4,4,4,2,4,5,4,8,17,4,17,4,14,4,4,8,4,19,193,5,4,4,4,5,4,4,41,5,7186337,1,17,
  4,6,6,4,41,0,4,2633,6,4,8,43,4,0,4,4,4,809,4,17,0,4,6,4,4,4,4,4,0,0,16273,4,4,18,17,17,4,5,4,4,4,13,
  2,4,5,4,4,2,17,41,4,17,17,6,4,2,0,4,4,19,4,137,2,4,4,8,4,17,6,253321,19,4,4,4,4,4,0,6,4,4,37,4,6,6,
  4,0,7930807,193,4,1,4,12,5,4,103,67217,929,6,101921,4,4,4,4,7,4,13,577,4,4,4,4,114,6,61,23277833,
  337,348663649,4,17,337,2,6,41,4,1462169,0,4,4,0,4,5,2,17,5,4,4,4,6,19,4,4,4,4,6,4,47521,4,4,0,0,8,4,
  4,4,6,4,5,5,4,5,0,1,4,4,5,4,4,41,5,1,90907,4,6,0,13,8,193,4,4,4,4,0,6,4,4,6,4,4,0,4,103,2430091,
  45344513,4,4,17,0,4,4,4,10753,17,4,2281,4,4,1,4,0,17219779,19,6,5,4,4,31,4,331777,4,4,6,4,41] (by decide +kernel)

set_option maxHeartbeats 0 in
def c30 : Chain 27135 [] 8566 := c29.step [
  2,37,4,5,193,4,0,4,17,4,21943,4,4,17,4,13,17,4,4,8,4,6,0,8,6,0,4,2,2,4,2,7489,6,4,4,4,4,17,4,4,
  1842587,4,4,34981,4,0,0,4,4,5,4,4,1,5,4,4,4,4,103,109433,4,4,2,1,107201,4,4,4,17,17,4,4,307,5,4,4,6,
  5,0,57793,5,0,4,4,17,6,4,193,4,4,4,4,4,4,4,3529,6,0,6,17,17,4,0,4,1409,4,4,5441,4,4,4,271,89,17,8,5,
  17,4,5,4,6,5,1,4,4,4,107857,201403,4,12,17,4,17,17,5,179180107,8,4,4,233,641,0,0,4,4,6673,4,4,4,4,4,
  4,41,0,353,4,4,4,4,2297,4,2,1,4,4,0,4,4,5,4,3250993,19,11,4,6,1,5,4,21283,8,4,5,4,18,6,4,4,4,4,4,4,
  4,563,0,10620769,4,11,5,0,4,4,4,307,2,17,0,56989,31,4,4,4,6,193,0,4,5,4,2,4,4,287801,5,4,4,6,4,4,4,
  6,641,5,6,4,4,2,177811,4,5,0,3485441,4,4,4,4,17,4,0,4,193,5,6,4,17,4,4,1,4,4,4,160081,17,4,0,4,4,8,
  673,19,4,5509249,6,4,4,4,4,8,8,41,31189,4,4,4,14,6,147073,4,5546897,4,65521,5,4,8,11,5,17,577,4,0,
  9619,4,17,0,4,4,30,6,4,41,4,54,4,1,2,157,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c31 : Chain 27135 [] 8878 := c30.step [
  2,4,4,0,569,4,4,1,577,8,4,4,397057,4,4,4,4,6529,4,6,4,5,17,17,4,6,5,4,4,4,0,1,2,4,4,17,6,17,4,
  18616769,4,4,2,5,4,4,0,4,5,4,5,2,4,4,41,5,4,4,5,12,4,1499,5,4,89,4,0,5,1,4,4,13,4,17,4,4,59809,4,6,
  4,14,4,24,4,22745089,4,4,5,4,4,4,0,4,4,4,4,4,11,5,5,4,4,41,14883499,414857,4,4,4,19,6,4,173431,4,17,
  4,0,4,4,0,4,4,4,4,17,4,5569,0,13,4,24,0,4,31,1474321,17,4,4,4,75161,4,13,4,0,1,4,4,4,4,4,4,4,61,4,
  12577,4,4,101226373,4,4,4,14107,17,41,0,4,4,4,8,6,17,4,0,157,4,4,6,6,4,14,17,1,2,4,8,41,851153,4,17,
  1,4,0,4,17,4491841,4,0,4,4,0,1035361,4,6,0,4,4,4,4,4,6,4,5,4,4,4,5,12,19,82067,4,4,6,6,4,19,617,
  3881,4,4,8,4,577,1,19,20,257,4,4,5,5,2,5,8,353,1,6,4,4,706574653,4,4,4,5821,17,278353,4,4,5,29153,0,
  6,1,4,0,4,4,6,5,0,4,4,397,2,4,4,5,4,6,17,4,4,4,4,0,2,41031649,281,5,4,4,4,4,17,4,5,2,1,4,4,4,4,727,
  5,2,4,17,17,17,4,4,6,4,97] (by decide +kernel)

set_option maxHeartbeats 0 in
def c32 : Chain 27135 [] 9168 := c31.step [
  2,4,257,0,4,4,0,4,6,4,6,1,3617,4,4,4,4,257,4,4,4,2,6,4,19,4,4,5,4,8,6,4,4,4,0,4,113,605177,1097,4,4,
  4,4,4,1,4,0,4,24,193,4,0,4,4,4,31,4,17,0,4,4,4,17,6,28001,4,0,577,4,7,5,4,41,19,4,0,4,4,4,4,449,6,4,
  4,2,89,4,4,4,4,4,5,4,4,1,4,4,17,5,1,4,257,5,4,4,4,4,164411809,13,4,5,6,4,4,0,24,13,4,4,13,4,12,4,0,
  4,6,0,4,4,4,0,4,233,2857,4,4,4,4,0,0,4,5,5,4,4,4,5,6,4,4,4,229,8,6,4,6,31,4,4,4,4,17,17,5,41,2,4,4,
  8,4,5,0,2,6,4,6,4,17,5,73,643,5,4,4,1777,4,4,4,1,17,12,13,4,4,4,6,4,12346177,0,61,12,4,17,4,4,4,4,4,
  4,164337409,0,4,4,4,0,4,19,641,4,6,1,4,4,4,6,4,2,4,5,4,4,4,6,4,4,0,4,17,4,4,4,2753,4,0,4,41,4,4,4,4,
  5,22070449,353,4,8513,4,5,4,4,0,1,4,4,188299,4,4,4,4,2,5,0,1,4,6,4,4,2,4,4,1,4,4,5,6,4,5,0,24,43,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c33 : Chain 27135 [] 9454 := c32.step [
  2,5,17,4,5,2,67,17,0,4,439,4,4,6,4,6,4,6,4,4,241,4,4,5,5,0,4,4,0,5,4,4,6,4,4,29,4,4,4,4,2,0,18,6,0,
  4,6,4,4,4,6,44537,5,1,23609,5,0,4,2,1289,4,127,6,4,0,0,4,89,5,4,4,19,929,12,8,4,0,4,4,4,184474049,2,
  4,17,4,4,4,195457,4,5,1,17,4,4,4,4,4,5,19,2,4,12,4,4,0,17,1,4,2,4,4,4,8,17,4,5,0,4,1699,4,4,0,
  2894153,5,5,2,4,4,0,4,8,4,6,6,619,577,5,4,4,41,0,890893,4,59,4,4,67,4,18,4,19,1553,17,8,4,229277561,
  4,4,5,4,0,4,41,6,809,4,4,17,14081,8072593,4,4,5,6,4,4,0,2,19,4,4,4,41,4,0,4,13,2,37,13,48953,6,4,0,
  4,6,4,4,4,4,4,4,4,6,6,61,4,17,5,5,4,5953,4,2,6,4,641,8,4,4,0,4,4,307,5,5,4,281033,4,4,4,4,5,0,1,4,1,
  4,19,4,4,0,6,8,4,13,4,17,17,4,4,18,17,6,4,4,4,4,13,17,0,4,6,19,4,5,2383,17,4,8,577,4,30,4,6,4,577,
  75617,4,4,2,4,4,5,0,1097] (by decide +kernel)

set_option maxHeartbeats 0 in
def c34 : Chain 27135 [] 9743 := c33.step [
  2,4,8,0,2,4,4,13,4,2,233,4,8,17,4,8929,97,257,4,0,4,4,0,4,5,17,17,4,733,4,4,6,4,89,89,1,4,6,4,6,41,
  4,233,0,13,30,5,13,6,4,4,6,4,4,0,4,288433,4,0,4,4,6,4,367,4,4,4,0,4,75169,6,41,5,4,4,0,90281,4,4,1,
  307,17,0,5,67,11,4,4,4,4,31,5,4,73,4,4,41,21193,5,30,6,1697,0,1,4,4,17,1,15427,6,52769,2,4,4,4,0,6,
  7,9415201,12,2,3617,4,0,4,4,5,4,4,17,0,4,2336209,571,617,4,17,4,4,4,4,4,0,4,2,17,17,6,17,4,4,17,19,
  4,6,277,6,4,4,4,4,257,0,4,4,4,4,4,4,2,257,4,4,5,88993,1,4,4,569,4,8,6,4,1,4,4,4,0,1,419,0,641,281,4,
  4,4,4,4,0,67,4,17,6,4,367,17,270913,4,6,17,0,4,4,4,0,6,4,4,4,0,4,4,2,1,5,67,6,5,4,4,4,4,5,4,4,3761,
  4513,12,0,4,4,4,5,0,4,4,6,4,4,4,0,17,4,4,17,4,6,4,4,4,13,4,0,2,8,251,4,0,6,5,4,6,4,257,4,4,5,4,6,4,
  4,6,521,0,4,2803,4,41,19] (by decide +kernel)

set_option maxHeartbeats 0 in
def c35 : Chain 27135 [] 10114 := c34.step [
  2,4,17,189061,4,0,13,4,1,0,1,1,4,4,1,4,4,4,4,4,4,5,4,4,43,4,4,2,5,4,8,4,6,0,8347849,17,4,4,4,4,4,0,
  5,22669,38459,25741,4,41,6,4,4,2,2,4,613,157,6,5,4,8,691,4,1097,4,4,0,0,4,4,2,4,6,4,5,4,4,4,5,4,
  96233,4,4,286538561,2529589,4,4,1,97,17,5,35897,17,6,0,4,257,25603,301057,0,4,2,0,27361,4,4,5,4,929,
  1163,5,1,39301,4,4,5,4,4,5,61,6,4,4,17,4,5,4,4,24,4,5,4,433,41,4,4,5,137,4,0,4,4,4,6337,5,59,4,0,17,
  4,4,4,4,44,0,1,4,4,4,4,4,1009,0,4,4,4,5,4,4,17,5,8101,1,4,4,1,4,193,4,4,157,12,4217,6,4,4,0,5,4,6,0,
  4,5,4,4,0,17,17,4,8,17,4,0,4,13,4,4,4,4,17,0,523,4,4,6,4,4,4,17,4,17,4,5,193,4,4,0,12,4,4,4,4,0,4,0,
  4,4,1217,4,4,4,4,5,5,367,615793,5,258637,4,4,4,4,4,17,8,4,4,4,17,4,13,61,4,2,29,19,4,0,6,24,0,4,4,
  17,4,4,19,137,17,8,4,4,4,17,4,4,0,4,124015721,4,4,1,8,4,0,8707,4,4,17,1,13,1,4,8,5,257,4,0,4,193,
  449,4,4,4,5,0,107827,4,5,13,4,17,4,2,4,257,483898889,4,18713,4,2,4,12,4,4,13,2,4049,4,0,8,4,17,4,
  1410571,4,0,4,4,6,17,4,4,8,4,4,4,29,5,15361,17,11,4,4,4,4,0,1,2,4,5,13] (by decide +kernel)

set_option maxHeartbeats 0 in
def c36 : Chain 27135 [] 10355 := c35.step [
  2,4,4,4,4,4,6,4,41,5,0,4,4,4,5,267601,33937,4,31,18,4,17,6,4,4,283,4,1,449,4,5,4,4,4,0,4,4,6,4,4,4,
  17,0,4,4,619,4,4,6,31,41,54,2,17,4,113,4,139409,0,6,5,193,5,4,4,4,5,2281,19,17,4,375233,4,4,4,1,97,
  17,0,8,4,113,8,4,19,4,5569,0,4,17,0,4,4,113,0,6,6,6,4,4,4,4,17,4,1021,5,4,13,4,43,4,4,4,17,2,4,4,4,
  0,4,2,17,4,8,4,17,17,0,4,4,4,2,5,17,4,0,6,4,0,12,17,4,0,4,4,31,4,4,10399,17,0,4,7369,107,6,4,4,6,2,
  0,1,6,4,8,4,4,5,5,4,5,641,6,4,4,4,0,4,6,0,4,2,6,4,0,1,4,4,58417,6,2,0,4,8,4,4,67,6,6,0,5,4,139457,
  733,4,4,4,4,4,4,4,0,6,6,2,0,6,4,6,4,4,1433,4,4,5,1,4,24,4,12,11,160033,12,4,5,0,4,4,17,5,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c37 : Chain 27135 [] 10687 := c36.step [
  2,17,4,4,4,4,0,6,4,6,4,4,6,4,5,4,4,0,2,4,19121,0,4,1,5,17,4,19,17,41,4,4,4,0,4,17,10259,4,1,4,4,12,
  41,132961,4,5,13,4,113,4,41,4,17,5,0,2,8,4,4,4,4,5,181873,4,4,5,4,4,4,2,17,4,281,4,4,4,4,0,7433,4,
  4409,0,6,4,5,4,8,43,1,0,4,4,4,2657,4,6,4,4,4,4,7657121,5,5,4,4,17,41,19,2467,4,5,4,4,4,4,193,4,4,1,
  8,17,4,4,4,113,6,4,4,6,0,4,1120321,19,4,8,2,4,6,4,4,17,41,11022181,4,5,17,4,12,4,0,5,4,5,4,4,4,4,4,
  0,6,1697,0,4,7393,4,5,4,1,4,4,4,17,301409,0,6807739,4,4,0,4,4,17,5,107201,6,4,4,61,6,4,116866913,4,
  433,4,4,4,4,4,5,0,4,7057,8,4,13339,2657,6,0,4,4,4,4,4,4,0,6,4,6,6,4,6,4,4,4,2,7,17,1,5,1250009,4,4,
  4,4,0,1,26921,36833,6,4,2113,26161,4,4,498493,17,5,6,4,5,4,4,19,11,4,0,6,4,4,2,10567,4,0,1,31,4,4,
  61,8,4,5,17,4,5,17,4,4,17,5,4,17,17,4,4,4,89,5,4,178351,4,5,2,53,4,0,0,825889,4,37,4,6,4,4,4,4,41,6,
  1399,4,2179,4,4,31,2,4,2,4,8,5,0,4,4,4,4,4,6,2,1,4,4,0,4,5527] (by decide +kernel)

set_option maxHeartbeats 0 in
def c38 : Chain 27135 [] 10897 := c37.step [
  2,0,5,4,6,4,4,1726201,193,4,0,4,4,17,4,19,4,38,6,2,4,0,277,4,4,5,4,6,2488193,4,4,17,4,4,4,13,4,0,4,
  4,4,4,4,4,5,4,31,4,641,4,4,4,31,17,23671,14,41,4,17,4,6,229,4,8,17,4,0,4,4,4,4,4,193,5,41,23293,4,4,
  137,4,4,4,1021,617,6,0,4,19,17,2113,0,19,17,4,1,4,2,8,17,19,4,4,3253,4,4,4,0,4,4,0,4,2,2,4,0,229,
  193,4,6,4,17,5,4,241,4,449,6,4,193,0,4,4,853,4,4,4,5,5,4,439,4,4,4,4,2,267713,4,19,6,4,8,4,4,4,0,4,
  89,6,4,41,393187,1697,1,17,1654361,4,534529,4,4,2,4,4,11,4,4,4,4,4,5,6,4,0,13,4,4,4,13,4,6,4,4,4,4,
  5,4,18,2,1433,4,4,113,6,0,4,4,4,4,4,4,5] (by decide +kernel)

set_option maxHeartbeats 0 in
def c39 : Chain 27135 [] 11138 := c38.step [
  2,4,4,6,307,4,4,0,4,2,4,4,4,6,4,0,0,54,4,12,4,5,5,17,4,4,4,4,4,4,1,5,4,4,4,6,4,8,4,17,17,13,2,4,2,
  19,6,4,5,4,6,0,8,4,10243969,0,4,109,22817,17,4,4,4,18,0,4,4,5,4,113,4,8513,30,7457,4,4,1,1933,6,4,
  13,4,3207857,4,1,233,4,60521,4,4,4,4,4,4,4,5,4,109,193,0,193,4,2,6,4,1,35516353,4,41,0,4,0,4,4,4,5,
  13,2,4,4,0,3253,4,17,4,6,4,0,4,4,31,4,2,97,17,0,421633,4,113,12,4,19,507809,10433,4,4,4,0,78547873,
  4,4,0,4,4,4,4,4,4,4,4,0,17,101,4,4,8,4,6,5,41203,4,0,1,4,6,0,4,2,6,6,4,5,4,4,4,13,5737,4,193,4,2371,
  4,17,17,4,5,1,4,193,4,4,4,4,4,2,4,17,405807041,4,4,7,5,4,6,5,4,0,4,4,4,8,4,4,5,4,4,4,4,6,4,17,0,4,4,
  6,6,4,17,6,5,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c40 : Chain 27135 [] 11432 := c39.step [
  2,4,15937,4,4,5,0,2,690338821,4,857,4,4,4,6,4,4,4481,5,12,4,19,4,4,4,6,0,4,4,4,4,4,4,283,4,43189,6,
  1217,0,5,4,5,5,4,14,4,491873,17,17,4,4,4,4,4,5,493793,4,10177,4,4,17,17,4,4,1,17,41,4,4,4,5,0,4,4,0,
  31,4,17,0,4,4,577,6,4,4,4,4,8,12,4,0,4,4,4,4,0,6,193,14,2,4,4,6,4,4,8,17,4,4,4,0,4,4,4,4,4,6,4,4,2,
  4,4,5,1,17,4,5,41,4,4,4,223,4,4,5,5,1,6,0,4,3257,6563,17,0,6,6,6,6,4,4,17,5,4,17,6,12,4,4,17,0,2,4,
  5,8,6,5,4,5,307,5,26485633,4,4,4,0,4,17,4,41,2,4,8,4,0,4,4,4,4,577,4,5,4,4,4,0,635879449,281,113,4,
  1,13,5,4,1,17,4,0,4,4,67,0,4,6,19,6,4,4,17,5,4,4,17,6,6,3187,4,5,2,4,4,0,0,4,5,1,4,6,193,4,0,4,4,2,
  103,47057,2,4,4,13,4,4,4,4,17,17,17,4,4,0,6,5,144539,4285217,0,4,4,0,4,5,41,0,13,4,6,4,16927,4,6,5,
  4,6,41,4,4,5,2,5,6,19,4,4,216241891,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c41 : Chain 27135 [] 11595 := c40.step [
  2,4,31,4,17,103,151,4,4,4,13,29,6,4,4,83,4,2,577,5,0,6,108007,4,0,4,4,4,6,193,2,224401,0,4,4,8753,0,
  4,4,6,5,6,4,4,4,2,449,4,4,17,6,185723,4,17,4,4,0,0,2,6,0,4,6,12,8929,4,4,5,17,5,4,2,34457,2,193,4,4,
  17,6,4,2,4,4,8,0,4,4,617,4,6,4,4073,4,41,8,4,0,4,4,5,4,1,4,4,4,4,4,41,5,1,4,256561,4,5,6,4,4,1,4,4,
  0,8,523,4,4,4,4,1409,1058657,4,41,4,5,4,8,4,5,157,4,4,5,4,4,17,0,2,4,2,4,4,4,4,0,6,6,4,5,13,4,4,4,4,
  4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c42 : Chain 27135 [] 11699 := c41.step [
  2,4,1,4,193,8,4,5,6,4,981569,2574521,233,0,4,4,241,2971,4,34963,2,5,0,2,4,17,8,103,2,0,6,1,4,4,5,
  319057,4,4,17,4,4,17,4,139810633,4,4,4,4,6,8,2,4,17,17,12,41,4,2,4,2,4,4,5,4,14,6,2983621,2,4,4,2,4,
  17,0,4,2,41,4,4,151,449,24,193,4,4,992449,0,4,61,0,4,2,6,4,0,577,4,0,4,19,17,0,4,31] (by decide +kernel)

set_option maxHeartbeats 0 in
def c43 : Chain 27135 [] 11911 := c42.step [
  2,4,4,4,2633,4,4,4,2,0,4,6,4,4,5,4,2,17,1,4,528491,5,4,13,4,5,4,4,4,4,0,2,6,4,6,8,4,4,0,1,5,5,4,4,4,
  0,4,4,4,12,4,6,17,0,0,4,17,14,1,19,4,2,0,4,4,4889,140321,4,257,4,1,41,5,4,4,4,193,0,3881,4,4,4,4,4,
  35285963,8,5,26497,5,4,8,4,4,4,4,12,4,2,47521,89,4,5,6,4,41,0,4,19,2,4,4,6,41,4,733,2,17,0,4,1,4,17,
  4,12,17,4,4,4,4,0,4,4,19,5,4,4,4,0,17,19,1553,4,13,4,4,4,4,4,17,0,0,41,5,1,4,5347,6,4,0,4,4,17,4,4,
  1019,0,17,307,17,4,257,433,4,0,4,13,4,0,2,283,5,4,61,4,603811937,4,4,4,8,1248449,4,17,41,6,4,4,4,
  433,38321,4,4,4,4,17,2,4,5,4,4,0,2,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c44 : Chain 27135 [] 12223 := c43.step [
  2,4,4,4,17,4,51607,41,1697,14449537,0,1,1931,4,4,4,19,4,0,641,4,4,3391,4,4,0,97,4,499,12,6,4,4,5,4,
  4,5,0,151,41,4,4,0,4,2,4,193,4,4,4,4,13,4,4,641,4,17,5,0,4,4,257,4,19,872033,4,4,8,4,2,13,19,12,4,
  17,1021,2,4,4,4,4,5,4,4,2,0,4,17,4,2,2,17,257,0,17,4,4,4,4,6,41,6,6,4,4,4,0,12,3847,5,1,19358459,17,
  4,6,14,5,0,4,2113,17,5,4,6,896537,5,4,4,17,4,0,4,4,0,41,4,6,5,4,4,4,0,2,4,17,17,765913,13,4,4,4,4,4,
  4,13633,4,7,4,4,6,83,252,113,4,6,4,5,4,17,6,4,14827,6,17,8681,233,4,6,0,2,17,229,4,464747,3329,4,4,
  13,4,6,13,4,4,0,4,1,1097,17,40814203,4,4,4,17,4,433,5,4,5,19,6,0,4,4,4,4,4057,4,4,4,4,4,4,1,4,17,4,
  0,4,4,5,4,306041,14,5,5,4,128674369,4,499,4,17,0,6,4,4,46268353,4,1084793,4,5,0,1,4,6,4,5,12,4,4,
  641,4,5,5,4,6,41,4,19,4,4,4,4,4,0,4,4,4,0,169681,17,17,2,17,4,4,0,1,4,5,4,4,1,43,4,41,2,17,5,4,4,4,
  0,4,4,4,5,0,6,2,4,593,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c45 : Chain 27135 [] 12399 := c44.step [
  2,6,4,42017,5,2,1,357737,4,4,0,13,2,5,1,8,11,4,6,6,4,0,4,4,4,0,4,4,6,6,4,19,4,0,4,4,12,4,4,29,43,4,
  5,4,4,0,13,4,15403457,2,13,4,8,4,4,2,4,4,6,12,5,0,4,5,17,2,4,17,4,0,4,4,17,8,4,4,4,17,4,4,4,0,5,
  606673,4,0,4,6,4,4,0,6,428433281,4,4,17,4,5,4,2,11,3257,6,83,17,4,17,4,6,1,4,4,4,5,4,4,4,17,4,6,4,4,
  2,31,739,4,17,41,17,0,4,8,4,0,4,4,5,17,1,4,4,0,4,4,17,0,5,4,4,7537,4,2,4,0,14,13,4,4,13,17,6,4,5,2,
  89,0,4,736793,4,1697,4,13,4,17,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c46 : Chain 27135 [] 12651 := c45.step [
  2,4,5,4,4,0,8,4513,4,5,4,4,4,0,1,137,193,4073,2,2,4,4,4,4,17,617,4,4,5,4,4,769,4,4,0,4,4,0,13,4,
  4217,5,4,91029343,4,5,4,4,4,5,4,6,6,0,61,4,17,4,233,4,5,5,41513,4,4,17,4,71027233,4,577,4,4,17,5,0,
  4,4,1,4,193,8307193,685057,1,4,4,4,6,2,4,4,6,2,41,4,4,0,4,0,5,4,7,5,4,5,41613043,5,4,4,2,0,4,4,4,
  48809,4,18,4,5,4,6,4,4,0,13,4,4,41,5,2,4,4,4,193,4,4,4,4,4,4,2,251,4,4,4,4,0,4,4,4,8,2689,41,5,4,5,
  4,4,4,4,4,6,14,4,4,4,4,4,17,41,6,0,3209,4,0,4,8,17,6,5,4,4,992449,4,4,67,0,2,2,4,17,4,89,4,0,4,1,4,
  4,4339,17,4,4,4,4,4,12,4,41,107201,2,4,4,6,4,1,4,51166849,0,4,4,4,5,6,6,4,5,6,13,4,4,61,4,8,0,1,1,
  17,4,193,41,6,4,0,4,7,4,4,19,19,4,0,4495009] (by decide +kernel)

set_option maxHeartbeats 0 in
def c47 : Chain 27135 [] 12940 := c46.step [
  2,4,1,4,6,0,4,2,43,4,43,17,4,8,5,1,17,1,6,6,8,4,4,4,4,4,237271,4,4,2,4,4,4,17,577,4,8,0,13644089,4,
  4,4,1,4,4,5,0,4,4,4,4,4,443,0,4,43,4,4,6091,4,4,0,0,4,2,0,4,859823137,14,809,0,4,6,0,6,4,4,0,4,4,4,
  6,4,4,4,4,4,103,4,5,8527,4,443,4,5,4,4,0,5,72824513,6,5,4,4,41,233,4,2,1913089,6,0,4,1750873,1789,
  4073,2,193,4,5,1601,4,4,4,19,17,5,1,157,4,4,4,4,4,17,4,4,4,0,4,4,6,4,6,4,17,4,4,4,4,6,5,4,4,6,17,4,
  4,0,58417,6,5,0,6,1101937,2,4,0,4,17,274177,6,4,4,5,4,6,4,4,7669,97,193,0,0,4,4,5,439,8,5,62401,4,4,
  4,4,4,6,5153,4,13,17,4,4,4,4,753793,5,12,4,4,4,4,4,4,4,5,4,5441,4,4,4,4,17,4,4,4,4,4,2,4,4,0,773251,
  4,0,4,5,4,4,432892001,101921,5,0,1,9566449,17,6,4,31,5,4,29451997,4,769,5,5,4,17,6,4,6,2,5,4,6,4,4,
  13,2,4,5,4,4,251,4,17,8,4,0,0,44,4,4,4,4,17,8,6,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c48 : Chain 27135 [] 13286 := c47.step [
  2,6,4,1,2,17,2,127,4,1,41,4,5,5,4,23633,6,4,929,1193,4,4,4,241,4,4,4,4,4,4,4,4,17,4,4,26177,0,0,4,
  101,17,4,17,85009,193,4,4,4,5,4,34389889,17,0,5,4,2,4,2,4,4,6,6,8,59,997,4,4,8,4,4,6,241,4,4,4,257,
  4,4,4,4,6,8,19,4,4,34369,1759,2,0,6,4,4,4,17,8,6,4,1,41,1217,5,4,17,95419,4,257,257,97,0,0,4,4,0,4,
  6,193,4457,0,4,4,5,4,6,4,0,4,4,4,4,4,17,17,4,4,4,4,881,4,252,6,4,0,4,4,0,17,4,17,5,4,41,4,6,4,4,4,5,
  0,271,59,6,550519,19,2,4,6,4,137,5,13,193,4,5,4,4,6,577,4,14,17,5,6,4,6,0,41,18,322016441,4,24,6,4,
  4,6,4,4,0,5,19,4,4,157,4,353,4,5,4,4,5,4,41,43,5,0,4,193,4,4,4,4,4,1153,1,401,17,8,225217,4,0,0,4,6,
  0,1,4,4,4,4,6,5,5,17,4,4,4,4,4,113,3929,4,97,2,4,0,4,2,37,91304497,89,4,769,0,4,4,0,4,2,6,4,4,6,367,
  4,4,4,257,4,0,4,4,6,4,5,4,5,113,31,17,0,1,4,6,0,6,103,4,17,4,4,4,4,0,1,4,8,4,4,4,4,5,17,4,0,4,1,17,
  0,4,11527,45953,4,12,4,18,4,4,4,293,4,4,89,20641,4,18,757,4,0,6,30577,4,449,5,4,4,4,89] (by decide +kernel)

set_option maxHeartbeats 0 in
def c49 : Chain 27135 [] 13514 := c48.step [
  2,4,4,4,353,6,2,4,241,17,4,4,6,4,4,439,4,17,0,17,13,4,5,4,6,4,4,0,4,2,5,4,2,4,4,0,4,6,4,4,4,11,0,4,
  6,2,5,4,3593,193,0,0,4,2,12,4,4,6,4,4,4,4,6,4,41,4,4,1,6,4,4,0,5,4,17,4,6,4,5,4,4,19,2,0,577,17,0,4,
  4,17,0,4,20,4,4,4,67,4,0,5,2,6,1,1,4,4,4,0,4,4,2113,18,4,307,4,4,6,4,4,4177,4,4,17,0,4,4,0,127,5,4,
  2,0,4,4,4,13,4000561,193,0,2689,2,12,4,4,69073,4,4,4,4,18,98211649,4,19,577,17,6,4,41,0,4,4,8,0,4,
  929,6,4,6,4,4,0,17,1,4,4,4,8,11,4,5,4,4,4,8,8,4,4,4,157,41,4,4,43,17,4,0,4,5,6,4,41,11,5,0,17,4,4,4,
  4339,17,17,193,4,17,4,1,4,17,4,17,4,1673983,0,4,4,4,5,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c50 : Chain 27135 [] 13711 := c49.step [
  2,17,0,4,4,17,4,4,19,1193,4,6,4,4,4,0,41,4,4,61,4,17,4,4,4,4,5,4,41,5,0,4,4,4,4,5,4,2,17,0,4,17,5,4,
  17,193,17,6,4,4,4,2,331897,11,0,1,17,4,4,4,6,193,17,0,4,5,5,4,8,17,5,4,17,4,4,4,4,4,5,17,4,113,4,4,
  4,4,5,4,1,4,4,577,29,4,4,0,6,4,0,13,4,4,5,4,4,2,257,17,4,2393,4,4,4,4,2,4,2,4,5,4,19,4,0,4,17,641,5,
  1,4,4,4,27017,4,17,0,5,4,6,17,4,16026707,4,5,2,4,4,40215361,1,4,4,4,8,8,4,4,4,97,4,0,8,4,4,4,15619,
  31729,8,4,4,6,4,0,104161,4,179,8,4,4,6,21022049,4,6,2,2,0,4,727,18,4,4,4,4,2,4,4,12,1,267601] (by decide +kernel)

set_option maxHeartbeats 0 in
def c51 : Chain 27135 [] 13855 := c50.step [
  2,17,5,19,4,4,4,4,871649,4,17,1,4,0,4,3673,17,4,0,2,4,4,6,4,4,0,4,18,2,4,4,5,4,4,4,61,7,6,1,41,2,4,
  0,4,4,4,20,4,4,5,4,4,5,41,2,2,17,0,4,4,17,4,6,4,193,4,0,2,4,4,6,19,4,4,45697,4,6,4,4,4,4,6,4,4,12,0,
  4,19,19,17,17,4,2,0,6,4,4,0,4,4,4,6,4,4,4,4,0,4,17,5,4,19,4,4,6,4,41,4,13,41,4,5,4,31,4,4,6,4,4,5,
  17,4,61,0,41,4,4,4,1,32275073,4,4,4,2] (by decide +kernel)

set_option maxHeartbeats 0 in
def c52 : Chain 27135 [] 14255 := c51.step [
  2,4,5,6,5,4,2,18,4,9281,5,4,4,0,4,4,4,18,4,12,4,0,3373,4,4,641,643,4,43,4,1489,17,4,4,4,4,8,4,103,
  19,4,4,0,4,5,4,1,6,8,6,4,4483,29,41,1,5,17,4,137,4,6,0,4,8,4,2,0,4,4,1,6,4,4,6,109,4,6,4,4,4,145601,
  4,0,41,7,2249089,4,29,4,5,5,4,17,0,4,4,4,0,4,5,41,5,6,4,4,4,4,2,4,0,4,43,11,4,5,8,17,0,151,17,4,0,4,
  4,4,17,4,4,17,0,5,4,41,0,4,3593,4,84793729,0,1,4,4,13,433,2,4,4,6,4,4,6,24,4,0,0,2,4,6,0,6,17,5,14,
  4,953,6,4,4,2,4,17,13,17,257,4,6,4,0,0,1,6,0,1,12,41,4,0,4,6,4,2017,4,17,4177,4,17,6,4,4,4,4,6,252,
  4,5,4,4,4,4,5,5,4,4,4,4,4,6,0,6,4,2,4,4,5,257,17,6,4,4,4,4,8,691,5,17,2657,4,0,5,4,17,475841,2,
  29179,4,6,8,5,4,4,4,6,307,157,1,17,4,4,1,8,6,4,4,4,4,274177,4,4,4,17,6,4,4,0,4,4,307,0,8,6,6,4,4,1,
  4,6064577,4,14828449,4,5,2689,4,17,4,4,4,17,0,0,4,17,0,4,5,89,17,4,4,41,4,4,4,4,0,4,4,4,17,4,4,4,0,
  5,4,6,5,4,5,5,4,17,19,4,619,1590241,41,7841,31,4,6,89,4,4,6,8,17,4,4,4,4,44,5,83,4,8,30097,4,0,4,4,
  17,0,2,13,4,4,6,4,17,0,6,4,6,0,4,17,70849,449,0,1,4,0,1,4,6,5,5,19,8123,2,17,5,4,4,13297,4,6,4,1,5] (by decide +kernel)

set_option maxHeartbeats 0 in
def c53 : Chain 27135 [] 14614 := c52.step [
  4,4,471929,4,4,4,4,4,17,4,4,4,4,1553281,4,89,4,4,4,4,4,4,4,12,5,353,0,4,4,4,193,19,4,5,6,4,4,4,4,4,
  7841,5,8,1,41,4,4,6,499,17,5,43,4,4,6,4,7327121,0,4,6,641,17,4,4,4,353,5,6,13707913,5,6,5,19,4,4,
  285281,6,4,4,17,6,0,4,4,4,17,4,6,4,0,4,4,4,4,4,4,193,4,4,4,4,4,613,19,3449801,353,1,4,4,4,569,41,4,
  17,5,8353,2,0,4,31,6,5,0,4,5,5,4,4,83873,6,4993,89,31,4,4,97,4,0,4,1,17,0,1,4,4,4,0,4,6,4,4,4,4,4,4,
  6,6,6,4,4,577,14,0,4,251,5,4,8,89,4,4,307,4,4,1,4,4,0,4,4,4,4,4,4,281,4,4,862219,4,4,4,41,2,8,0,41,
  233,4,4,4,353,4,4,223,4,4,4,4,4,0,6,6,5964559,5,177203179,17,8,4,5,193,4,0,73,4,4,6,4,2,4,41,241,4,
  4,0,0,4,4,37,4,19,4,6,193,104803,4,41,61,19,4,8,4,1,4,4,13,6,2,4,0,6,953,0,4,4,2,17,4,124147,4,0,4,
  4,19841,2,5,4,12,4,4,4,4,4,0,1,4,4,2,4,2,4,5,4,17,4,1,41,4,0,4,4,257,4,4,2118209,6,5,0,4,4,4,41,19,
  6,5,5,4,4,4,4,4,14,6,4,4,4,4,4,5,4,5,5,17,8,0,4,4,499,4,0,4,4,0,1093,4,4,4,4,4,4,17,4,4,4,0,0,193,4,
  4,13] (by decide +kernel)

set_option maxHeartbeats 0 in
def c54 : Chain 27135 [] 14998 := c53.step [
  2,4,4,6,4,113,4,18,4,19489,0,4,4,6779,5,4,4,17,0,5,4,5,37,4,2,1033,4,0,4,4,0,2,6,4,0,158972897,6,4,
  4,0,8101,3329,0,17,4,7,4,4,19,5,5,4,4,5,4,95143,4,641,4,4,122497,17,433,4,5,4,17,4,1,4,0,6,4,17,4,4,
  4,17,4,307,4,467009,17,4,13,17,4,4,4,4,4,1153,4,4,155009,4,4,577,193,0,4,4,4,1093,6883,257,17,5,
  6286351,2857,4,4,4,980321,4,0,8,4,4,4,857,4,5,0,4,17,4,13,4,41,0,17,4,17,2,103,41,4,6,67481,13,4,0,
  13,14,11,4,5,4,5,4,4,2,11,5,4,4,6,4,4,19,2657,113,4,4,787,4,8,4,2,5,17,17,4,0,220455757,89,4,0,6,4,
  1889,4,4,4,17,4,4,4,7,6,4,5,4,5,0,6,17,0,1,4,17,4,5,4,4,17,6,4,4,4,6,4,4,4,1,352601,191137,4,0,4,
  193,4,4,4,8,5,4,4,17,4,137,4,257,5,0,4,4,5,12,6,4,4,30042949,4,4,8,4,19,8929,8009,4,19,31,4,4,75353,
  4,0,0,4,4,12,4,4,59,4,13,4,6,0,4,4,4,4,4,4,6,4,6,6,4,0,8,322720399,281,5,13,6,4,4,5,31,5,0,17,4,6,
  17,4,5,4,41,6,4,2,4,4,4,4,0,4,4,17,2113,17,17,4,0,2,4,4,5,4,367,4513,4,4,193,700993,27361,17,97,4,4,
  4,4,19,4,0,4,4,4,13,4,449,6,4,41,17,4,2,4,4,0,5,4,6,0,5179,20,17,4,0,4,137,4,4,6,4,5,4,24547,4,17,4,
  2,17,0,5,4,3457,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c55 : Chain 27135 [] 15163 := c54.step [
  2,4,2,0,151,4,4,4,4,4,4,162901,4,4,4,4,4,6,0,2,4,17,5,4,2154241,4,4,4,223,85159649,0,2,4,523,4,4,13,
  6,4,13,4,4,37633,0,4,1633033,17,353,43,6,4,0,3180769,17,6,499,4,6,257,4,17,4,6,4,5,252,0,6,4,4,1,4,
  41,4,4,4,4,4,4,13,289273,7489,5,4,1,139,4,4,4,241,6,4,2,6,0,4,8,4,5,4,4,17,17,6,4,17,5,449,4,83,5,
  14,6,4,5,0,3847,17,1,12,89,4,4,0,6,6,0,6,4,4,0,4,5,6,2,193,2,665089,4,2,4,5,5,4,4,5,4,4,4,4,0,1,2,4,
  12,13,19,2,4,8,4,4,5,0,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c56 : Chain 27135 [] 15349 := c55.step [
  2,0,4,18,17,5,4,17,4,4,13,4,4,0,4,2,4,17,4,4,4,4,5,1,4,5,4,4,41,4,4,6,12,0,4,1873,4,4,4,2,4,4,17,4,
  4,0,4,4,4,0,2,43,3842689,20929,5,1,4,5,4,4,4,5,4,2,281,4,4,89,4,0,5,4,4,4,4,5,7407097,4,4,4,6,5,193,
  4,137,0,4,4,4,2,4,31,4,17,0,1,67,4,13,4,14,4,5,361241,4,0,1,2753,4,0,4,4,193,4,4,5,4,6,0,4,643,5,
  1049,2,19,5,0,4,4,4,4,19,4,0,13,17,113,4,4,4,17,0,4,4,73,0,4,4,4,5,12,4,193,4,43,4,4,1103873,73,2,4,
  5,6,4,4,0,0,4,4,17,4,6,39217,4,17,2,5,4,12,4,4,4,4,8,4,1687297] (by decide +kernel)

set_option maxHeartbeats 0 in
def c57 : Chain 27135 [] 15443 := c56.step [
  2,41,8,0,4,4,4,0,4,577,19,17,4,4,4,5,193,2,4,361241,4,1889,2,4,4,4,3714049,4,0,2,14,5,4,45798659,
  430697,5,6,4,12,4,4,4,4,0,4,4,2,2,2,4,4,4,0,6,4,0,2,89,4,4,4,4,17,4,13,4,17,0,4,2,17,17,4,17,4,4,6,
  4,5,5,4,4,4,5,0,4,4,0,61,4,4,5,13,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c58 : Chain 27135 [] 15701 := c57.step [
  2,4,536057,4,4,6,0,4,4,2,4,19,257,4,0,69709,24,5,1,4,4,5,17,4,17,17,4,169249,4,4,17,1,6,14,4,5,4,4,
  0,4,5,4,17,12,257,5,4,43624769,8,6,4,4,4,4,7,4,5,4,4,2,4,4,5,17,4,4,61,6,4,5,1,8,17,4,1,4,17,17,0,4,
  109642747,17,4,4,19,943777,5,2,4,6,5,4,8,41,4,8581,4,17,4,4,4,4,4,13,113,0,6,6,6,4,0,4,4,0,4,2,4,5,
  4,4,5,4,4,106207,17,4,0,4,5,4,17,4,2,5,0,4,4,4,1,8,4,0,4,19,4,4,6,97,4,257,4,223,17,2,4,4,4,4,4,31,
  4,5,4,4,89,0,8,89,4,5,4,6,4,0,4,4,5,8,4,4,5,4,6,193,4,4,127,144961,41,0,4,2,241,4177,4,4,41,12,6,4,
  4,0,89,19,11923,4,0,17,4,0,6,17,4,4,281,31,4,4,4,6,5569,0,4,4,4,0,4,4,19,5,1,17,6,4,4,4,619,4,1321,
  6,2,5,310889,0,4,0,4,4,6,0,13,4,4,4,157,43,17,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c59 : Chain 27135 [] 15987 := c58.step [
  2,4,41,4,4,109,4,4,1,6,17,0,0,4,4,25578281,6,4,5,6,4,1,4,0,4,19,4,4129,5,4,6,4,4,4,5953,0,809,6,4,4,
  4,193,193,5,4,4,4,4,13,4,4,0,5,2,13217,4,4,4,4,17,6,4,7,233,4,8,1004441,4,0,113537,5,4,1,6,6,5,4,4,
  17,17,4,4,6,0,6,4,59,5581,4,4,179,4,5,19,4,17,13,19,4,5,60449,2,281,4,4,4,17,4,2,4,4,4,4,19,4,8,0,
  229,2,4,5,4,4,0,4,4,641,44320657,1051,17,4,953,0,8,17,0,1,59,193,4,0,12,6,5,4,809,193,0,4,6,6,6,6,2,
  193,0,0,4,101,6,2,5,17,4,4,151,4,4,4,2,17,4,5,19,41,4,4,5,4,4,6,4,4,0,4,4,15307,4,0,4,17,0,4,4,6,0,
  4,1,14,17,6,5,4,4,4,4,4,4,12,8,4,4,4,4,6,5,4,4,8,5,4,193,29,4,4,100517,97,4,4,4,17,17,223,4,4,5,5,4,
  4,5,4,2689,5,4,4,4,4,4,216038401,41,13613569,4,0,4,17,5,4,5,2,17,6,109,4,0,4,4,4,4,4,4,6,6,4,4,4,0,
  4,12,5,4481,4,4,6,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c60 : Chain 27135 [] 16207 := c59.step [
  2,4,3079,41,4,5,4,4,17,4,88897,4,17,6,5,4,6,0,4,4,54,5,0,6,4,4,4,4,17,0,4,8,4,4,4,4,4,2,6,4,41,37,4,
  4,17,5,4,577,4,4,4,4,4,17,4,2,5,4,13337,41,4,0,4,41,4,0,13,4,4,4,5,4,6,6,1,4,1667,0,4,178743973,5,4,
  103,97,6,4,0,4,4,0,2,19,4,4,0,4,4,4,4,4,4,0,4,5,6,4,4,4,2,5,0,4,12,5,4,2,95803,5,5,1,4,0,4,4,4,4,6,
  4,929,4,2,2549,4,4,0,13,17,4,4,4,11,4,0,137,4,0,2,4,6,17,4,499,16811,17,23011,4,17,4,4,4,4,0,4,4,41,
  4,17,223,4,0,4,19,4,6,109,19,4,4,17,30,2,4,0,4,5,4,4,83,18,4,0,4,137,258977,193,4,4,4513,4,8,166561,
  6,4,137,4,6,0,1,4,0,13,5,5,4,8,4,6,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c61 : Chain 27135 [] 16435 := c60.step [
  2,2,4,4,4,4,4,4,5953,5,5,4,12,4,54,5,257,4,6,4,4,4,1,4,499,0,4,127,6,4,4,641,2,4,4,4,4,0,4,17,6,5,0,
  4,5,0,18,4,17,4,4,4,4,6,4,19,4,4,4,13,4,0,6,17,4,4,0,4,4,0,4,4,193,4,4,2,4,60737,6449753,127,257,0,
  9473,4,6,5,4,2,4,4,0,8,4,6,13,4,17,0,4,4,4,4,31,4,17,433,4,4,4,14293,4,4,167419699,17,0,6,2,4,41,4,
  17,5,4,6,4,17,499,4,4,0,0,4,101,4,4,6,4,4,4,2,4,4,1,41,8,617,4,367,4,9601,1,4,257,5,0,4,17,0,41,1,4,
  4,4,17,4,4,151,82721,17,17,4,4,4,4,4,4,4,5,8,4,661,6,4,41,4,5,14,2,17,0,4,4,4,986177,4,193,4,16001,
  4,4,4,4,4,4,4,0,13,4,4,4,288817,4,4,5,6,4,15688193,0,4,2,13697,4,1,6,38,4,0,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c62 : Chain 27135 [] 16742 := c61.step [
  2,4,4,31,4,17,0,4,4,0,4,41,5323,0,1,4,6,4,4,13784629,2,6,4,4,4,4,4,6,17,8,4,61,4,0,104947,4,4,0,4,
  31,6,18401,4,4,4,4,6,4,7,0,2,31,73952939,4,0,24001,5,4,1,4,17,0,4,4,4,17,17,4,41,0,4,4,115777,0,4,
  193,17,4,8,1,4,4,307,19,4,4,1,67,4,4,6,0,4,0,0,4,4,5,4,6,17,5,6673,4,4,17,2633,4,6,2,97,19,5,4,4,4,
  4,5,11953,367,41,37,1,4,4,4,6,4,6,6,4,6,4,0,4,4,4,4,4,5,6,0,0,4,8,5,4,6,5,4,4,4,4,4,5,4,2,4,6,31,4,
  4,6,143873,41,41,4,4,1249,0,4,1,24,241,5,4,4,4,2,4,2,4,41,4,8,17,6,4,4,4,4,4,4,5,4,577,6,4,12,4,17,
  0,4,283,257,5,4,4,6,4,17,8,4,0,433,4,6,6,4,4,6,5,4,4,4,5,8,19,4,4,17,4,4,4,4,17,4,0,0,2,41,0,4,5,5,
  641,0,4,4,4,6,4,17,4,4,4,432193147,61,103,8,4,17,4,6,281,5,4,353,2,4,4,4,4,0,4,5627081,5,4,4,4,17,4,
  4,499,17,4,4,4,4,8,41,1327,577,5,4,577,4,5,4,19,17,0,5,17,12,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c63 : Chain 27135 [] 17034 := c62.step [
  2,4,0,5,4,4,4,4,4,17,5,13,4,193,17,61,4,4,5,4,17,257,4,4,17,4,6,4,4,6,4,6,89,4,4,0,4,5,17,4,4,41,5,
  4,4,12,577,4,12,3881,0,0,4,24,4,2143,111485489,4,4,0,4,4,0,4,6,4,97,6,6,2,4,4,4,4,4,4,4,9421,5,4,5,
  11,6,6,1,4,4,8,4,4,0,6,547,4,4,2,4,4,6,0,4,4,6,4,19,4,4,4,6,17,17,4,5081,17,4,4,8,4,6,2091553,4,
  29153,0,4,4,6,0,1,4,19,5,2,4,4,0,4,4,1049,4,5,12,2,4,6,4,4,0,5,1684801,4,0,4,18803,193,5,0,8,4,193,
  1,4,4,4,4,4,5,5,4,4,4,0,4,13,4,17,1,4,594577,4,0,4,4,0,6,6,8,5,4,4,6,5,4,71949971,257,4,0,4,8,5,4,8,
  11,5,5,61,4,4,4,257,4,17,1,2435077,113,4,4,4,17,17,0,6,5,5,4,5,4,5,1,54,324089,0,6,4,4,0,4,4,31,17,
  4,4,4,0,4,4,4,4,4,4,17,4,5,6679,4,0,4,4,6,5,4,18,1,4,193,223,5393,4,4,4,6,5,2,4,6,4,0,4,4,4,1,19,17,
  0,2981857,2,137,4,4,4,4,0,0] (by decide +kernel)

set_option maxHeartbeats 0 in
def c64 : Chain 27135 [] 17383 := c63.step [
  2,1153,0,4,4,4,8,4,4,20153761,0,4,4,4,4,1,4,89,4,0,3499,4,0,0,13,4,4,12,4,5,4,17,4,5,0,4,147073,4,5,
  4,19,41,4,5527,26947,97,4,4,4,5,82591,4,2129,4,1217,0,8,4,437516689,13,5693959,17,0,4,1537183,11,4,
  8,2,4,4,97,4,4,4,4,2,4,4,0,8,17,41,1,4,4,5,4,4,5,24,6,4,4,0,0,2,4,229,13,4,17,4,0,4,8,5,4,4,4,4,4,
  6909751,5,2,1,41,17,4,4,4,4,17,4,4,19019249,4,0,4,4,4,4,12,4,0,4,17,41,4,193,4,193,4,4,4,6,4,4,1,
  683,5,4,4,4,4,13,4,6,4,41,8,4,17,5,4,4,4,0,4,4,0,4,5,482707,4,4,6,5,0,1,4,4,17,4,2,4,4,19429,
  824743303,2,2,4,4,5,0,4,4,107,5,0,4,4,4,4,61,4,44,4,4,4,4,15937,4,4,0,0,41,4,0,4,619537,4,182593,17,
  4,4,5,5,4,17,0,24,4,4,433,4,41,4,4,0,1,17,0,4,17,4,4,2,1021,2,0,7393,4,5,4,4,89,41,257,4,4,257,0,0,
  4,101,6,89,5,41,193,5,1801,4,4,1,64973761,4,4,5,4,383763313,4,4,4,17,4,6,4,5,0,4,4299761,11,4,0,
  2689,4,0,8,4,337217,6,2,1,4,17,193,4,4,0,258721,4,67,0,1,41,19,4,4,4,4,4,5,1051,4,6,4,8,4,2,577,4,4,
  0,4,4,38921,4,4,4,4,4,4,22669,4,4,307,19] (by decide +kernel)

set_option maxHeartbeats 0 in
def c65 : Chain 27135 [] 17545 := c64.step [
  2,2,4,13,17,4,5994073,2,4,0,0,353,4,0,4,210401,2081,6,4,4,6,4,617362409,4,4,241,4,6,4,5,6,4,4,0,8,1,
  4,4,13,4,4,4,6,4,17,4,4,89,4,4,4,4,6,4,4,4,17,4,4,4,5,12,2,5,4,4,5,4,4,4,4,2,6,0,5,271,17,4,4,2,4,4,
  4,6,667337747,4,4,4,6,5,0,4,2,5,2,4,6,5,4,422041,691,4,4,4,4,4,17,41,6,0,159623983,2,4,4,4,345259,4,
  6,8,4,29731649,0,4,19,41,21045593,4,4,529153,0,4,4,4,0,4,4,59,2,4,4,4,4,6,2,6,4,1,193,4,4,241071937,
  6,193,5,0,4,5,4,4,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c66 : Chain 27135 [] 17647 := c65.step [
  2,4,998618561,0,5,4,14,5,4,4,41,4,4,4,4,5,0,12,8953057,1,6,5,4,4,0,17,2,6,43,280297,17,4,4,43,43,2,
  6,30,90289,0,5,4,4,0,4,4457,1,4,4,4,4,0,10880269,17,2,5,48157,307,4,4,17,4,4,4,2,89,6,10545737,4,8,
  4,4,0,2,4,6,4,4,66053363,0,17,4,2,4,4,6,4,4,0,13,188249,30,13,19,5,4,5,6,4,0,4,2] (by decide +kernel)

set_option maxHeartbeats 0 in
def c67 : Chain 27135 [] 17909 := c66.step [
  2,5,4,6,4,4,602971,4,291457,0,5,4,4,4,4,19,4,401057,5,38890433,4,0,8,4,17,0,4,13,4,4,2,4,8,4,5,17,4,
  5,4,4,2,4,0,4993,5,4,6,4,30,0,4937,8,4,257,1,5,4,0,6,4,264577,12289,13,4,4,4,4,6,929,0,4,4,
  138406897,17,4,13,4,8,6,4,4,4,0,4,2,0,127,14,2,4,4,4,4,5,4,89,41,0,4,4,31,4,4,8,3920513,4,0,41,4,17,
  4,9857,17,5,4,1,6,0,4,4,4,4,4,4,4,6,4,4,4,6,0,13,7,5,13,4,113,4,259201,4,4,4,1,1217,4,0,4,6,521,4,4,
  5,17,5,4,4,5,6,2593,4,139,4,0,4,4,0,4,8,193,0,1,4,18,4,1,4,4,0,4,1,4,241,4,4,5,5,0,6,6,4,8,4,4,4,4,
  193,2,5,577,4,4,4,0,4,4,0,4,193,8,4,0,4,233,4,61,17,4,4,4,12,4,17,1,17,4,4,4,4,4,5,2,5,4,769,4,4,4,
  5,4,67,1333121,4,4,4,6,4,8,12,2689,0,4,4,5,5,4,5,16547,4,6,151,4,0] (by decide +kernel)

set_option maxHeartbeats 0 in
def c68 : Chain 27135 [] 18191 := c67.step [
  2,4,4,641,17,67,641,5,6,4,4,4,6,4,4,6,18,19,5,4,0,4,4,0,4,4,6,0,4,17,283,4,4,723067,41,113,4,4,41,0,
  4,6,4,6,0,6,4,4,1,4,4,5,109,619,5,4,28649,41,17,4,0,24,4,17,4,6,17,4,4,2143,4,4,229,4,4,0,4,157,5,
  137,1,4,4,4,4,1,4,4,67,19,4,4,0,4,17,4,2,2657,41,0,4,4,4,641,4,4,4,5,4,4,4,5,4,6,4,4,6,4,4,4,41,4,2,
  0,6,4,4,4,43,6,4,1153,0,4,281,0,4,4,8,2,4,4,4,4,4,4,17,4,12,1,925291,2,4,6,4,4,4,13,12,0,2,4,4,4,5,
  4,4,0,811,43,449,5,4,6,4,6,35617,4,17,4,0,4,4,0,17,566061217,193,5,0,4,4,4,5521,6,4,6,8,23857,4,4,4,
  6,17,4,4,4,17,5,4,8,3539,4,0,4,4,0,101921,4,11,0,4,4,6,6,4,4,4,0,4,13,4,4,13,24,46099,4,4,6,137,4,
  13,41,4,4,4,4,17,2753,0,2,17,5,4,4,7,0,4,5,4,4,0,4,4,0,2,4,4,6,5,4,4,4,4,4,4,0,5,4,5,37,4,579737] (by decide +kernel)

set_option maxHeartbeats 0 in
def c69 : Chain 27135 [] 18312 := c68.step [
  2,4,17,6,193,4,4,4,4,5,4,2,4,4,4,4,4,17,0,4,4,0,61,4,4,4,4,4,5,5,5,4,83,4,4,4,6,8,4,17,4,4,0,4,6,
  140689,4,4,4,2,0,4,4,4,41,19,6,0,6,4,6,4,4,5,2,4,2,769,4,6,4,4,2,5,5,4,5,0,1,4,4,0,4,19,41,
  446124089,4,193,4,4,4,4,5,5,241,41,499,4,0,4,4,5,6,4,17,0,4,307,2,4,4,4,17,0,4,4,5,4,2,6,17] (by decide +kernel)

set_option maxHeartbeats 0 in
def c70 : Chain 27135 [] 18600 := c69.step [
  2,641,4,4,0,5,2,4,4,4,157,4,4,6,9949,41,0,17,16088873,5,0,4,4,2,20,13,31504873,1777,4,8,4,4,5,17,1,
  4,6,6,4,4,0,0,12,41,0,4,4,1009,4,6,4,4,4,4,4,2657,6,4,17,59088313,4,4,4,4,5,5,4,4,4,2,41,4,5,5,8,4,
  0,2,193,14,4,6,6,4,4,1,4,4,5,6,8,4,0,4,233,5,5,0,4,4,4,1,4,4,0,4,31,4,4,4,4,4,4,4,271,4,0,13,4,257,
  4,4,4,500108897,0,1399,4,4,24,4,13,56370659,17,4,41,4,4,4,4,4,4,4,8,4,5,0,127,4,6,1,4,4,4,8737,967,
  137,4,4,97,41,0,4,4,4,4,4,5,4,4,0,17,4,4,8681,4,24,0,14,4,6,4,1,4,4,5,4,13,4,4,125659,17,43,4,5,4,5,
  0,4,12,2,0,4,113,193,4,4,110474263,617,4,41,4,2,4,4,2,929,4,4,17,4,5,6,6329,4,0,193,11467,43,4,4,4,
  1409,6,4,17,272320289,5,4,6,4,5,4,4,4,4,312152641,4,4,8,5,19,4,4,17,4,4,4,0,4,2137717,0,2,4,54,4,5,
  4,6,30,4,4,4,17,4,31,43,4,41,41,17,0,0,4,17,0,4,5,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c71 : Chain 27135 [] 18719 := c70.step [
  2,6,14,4,4,4,2,202049,0,8,4,4,4,4,6,353,4,0,97,8,4,4,8,4,5,17,4,4,4,61,4,4,5,4,6,17,17,4,438827,4,5,
  4,4,4,4,41,93139931,2,4,0,577,4,4,6,17,2,6,4,4,4,6,4,4,17,5,4,4,2,0,17,4,19,17,0,4,4,4,67,58831,4,2,
  17761,2,4,4,4,4,17,0,4,45641,6,0,4,4,4,4,0,4,4,6,18,4,17,0,8,271,4,5,2,6,4,0,0,1,4,0,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c72 : Chain 27135 [] 19060 := c71.step [
  2,4,4,19441,1,4,41,4,4,4,4,17,6,17,4,4,4,4,4,4,67,4,4,6,11,5,5,4,4,0,43,17,200609,5,4,279137,12,4,
  103,5,4,4,4,127,1394209,6,4,41,4,5,337,8,257,0,1,4,4,4,5,4,4,17,4,4,4,1003729,5,6,5,6,1,4,4,4,4,4,4,
  4,2,4,6,5,4,4,31,137,52609,4,89,6,4,4,17,1,4,4,452739713,5,0,4,4,5,19,2,4,0,17,51192643,4,4,4,4,17,
  43,4,4,97,4,4,18,34513,4,1,4,4,0,4,4,2,0,4,4,4,6,17,5,4,17,0,4,1867,6,8,19,6,4,8,4,4,5,13,4,17,0,4,
  3331,4,193,4,12,4,17,0,4,7,5,1097,4,6,4,4,2,4,0,4,4,17,6,13,193,1336241,4,76801,4,4,0,4,1097,621697,
  4,4,4,385466929,5,0,4,2,0,10039,4,4,4,4,6,4,4,6,4,4,4,4,4,41,8,13,269,6,4,0,4171483,5,17,4,4,17,0,4,
  397,1217,577,4,41,327953,4,0,4,4,0,8,131,1191691,4,4,51349,4,0,4,4,4,0,1,6,4,4,4,433,73863553,2,0,4,
  5,4,4,6,5,4,5,6,11969,0,5,4,17,17,5,31,6,114,4,4,4,4,433,13,4,37,4,4,4,4,17,6,2,0,109,4,17,12,4,271,
  4,17,2917,4,4,0,6,4,7,4,4,6,12,4,0,4,4,4,1,2,6,5,4,8,4,4,17,5,4,0,4,4,4,41,4,6,193,5,4,17,323009] (by decide +kernel)

set_option maxHeartbeats 0 in
def c73 : Chain 27135 [] 19343 := c72.step [
  2,4,4,17,4,17,13,4,4,4,97,4,5,5,18,4,0,1,3797,43,4,0,4,4,4,6,4,11,5,4,17,4,4,4,4,4,0,0,4,6,5,4,
  849721,17,4,6,6,4,5,606379,2,17,17,4,4,17,4,4,4,2081,17,0,4,8,0,4,14,4,29569,0,3245441,8,4,167249,4,
  679297,4,4,4,5,6,4,5,4,14,5153,12,5,31,6,41,4,4,5449,2,4001,4,13,4,4,17,4,4,58441,577,89,4,17,257,4,
  4,4,0,4,197,4,5,16921,4,4,4,6,4,4,0,17,523,4,4,1,4,4,5,4,4,4,1,4,17,4,41,0,4,4,4,16673,4,4,0,4,241,
  41,5,1,5,4,0,4,1,101,5,61,4,4,4,4,67,8,0,4,6,4,4,4,2,4,953,2,2,17,4,0,4,5,4,2,5,17,6,0,4,4,0,4,1777,
  8,0,4,13,123833,4,4,4,6,4,4,4,4,0,4,6,5,6,0,12,6,4,5,4,4177,6,4,22721617,4,2968457,4,197,4,5,0,4,
  164881,4,2,6,694721,4,0,641,1950913,4,13,4,12,137,4,1549,4,17,4,6,4,0,0,4,17,4,31,5,19,1623137,0,4,
  4,4,6,7229617,4,4,5,4,4,4,2,41,16193,5,4,97,5,5,4,137] (by decide +kernel)

set_option maxHeartbeats 0 in
def c74 : Chain 27135 [] 19471 := c73.step [
  2,4,4,43,241,4,4,4,4,6,4,2,17,2,4,4,4,6,4,6,4,4,4,4,6,4,1,2984609,5,5,13,4,4,0,4,8,113,17,4,5,4,8,4,
  4,4,4,6,4,6,5569,4,4,4,4,4,547,4,4,8,4,83,4,41,6,4,0,0,18,67,0,4,4,10753,5,1009,4,5,5,1,4,4,5,33409,
  4,2,5,4,4,4,0,0,4,4,0,103,5,4,4,0,4,6,0,4,641,4,0,4,14657,17,4,12,6,2,4,5,4,4,4,4,5,2,4,4,4,4,6,13,
  145601] (by decide +kernel)

set_option maxHeartbeats 0 in
def c75 : Chain 27135 [] 19871 := c74.step [
  2,353,12,4,41,4,4,4,6,4,4,6,67,1021,4,19,8,8,0,2,4,0,6,4,17,0,4,229,5,17,6,8,4,5,17,13,29,5,4,4,
  5569,4,4,6,17,4,4,4,17,5,4,4,89,4,6,4,1476401,0,0,4,6,0,53274041,5,4,449,6,2,4,2,13,12,4,0,17,8,4,4,
  54377,6,4,0,17,4,41,14,4,5,12,17,4,4,6,4,4,4,6,5,31873,12771809,6,4,4,4,4,0,0,4,17,6,1783,233,11,4,
  5,4,4,0,4,2,6,4,4,6,4,5,4,41,4,6,0,4,4,14,89,19,6,4,5,4,4,0,6,4,17,4,4,271,4,4,4,6,4,4,4,4,5,0,4,4,
  4,4,2767,4,6,0,4,4,17,8,4,4,4,5,2777,4,4,0,4,41,554985811,5,1,6,6,4,0,4,4,17,6,2,5521,17,4,17,4,6,4,
  41,577,2,4,4,4,0,193,19,17,6,0,8,4,0,6,4,4,5,1,3329,4,4,77083891,4,4,4,0,4,4,5,4,17,1217,5,5,1,5,4,
  14,4,15161057,4,4,17,4,4,4,4,4,5,4,4,4,0,27361,4,8,4,4,17,17,4,103,4,17,4,4,4,5,257,4,4,6,5,5,4,2,
  376715617,2,4,6,5,0,4,4,5,4,103,643,5,5,4,5347,4,4,4,41,4,4,8,5,157,4,281,200345857,4,4,4,4,4,307,4,
  4,0,2,48463,6,4,4,17,4,4,0,13,4,6,13,6,4,4,4,4,4,0,259443881,4,17,17,4,233,4,3217,4,4,4,5,0,4,4,4,1,
  6,4,4,4,7832023,4,0,4,4,8259649,4,193,4,4,4,1,4,93136129,4,6,4,5,12,4,132612169,5,5,0,4,4,0,283,4,4,
  5,4,31,17,4,4,4,4,4,5,8,4,14,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c76 : Chain 27135 [] 20131 := c75.step [
  17,4,0,1,6,4,4,17,4,6,4,8,4,17,6,6,4,0,0,4,6,0,308695073,4,2,4,6,4,4,4,1,6,17,41,4,271,4,4,4,6,4,4,
  5,8,4,0,4,4,87739,2689,0,4,4,0,41,4,2179,0,4,137,4,4,4,4,4,4,5,12,4,5,1777,30,4,4,5,4,5,0,13,41,8,5,
  4,4,99401,294001,4,5,17,4,6,4,4,6,41,4,4,4,0,17,4,4,13,1049,17,0,1,4,5569,4,4,151,38,0,4,4,1021,4,4,
  4,24329,8,0,4,4,2,277,4,4,5,8,4,4,2,6,4,4,0,5,2,4,1,61,19,17,4,0,2,193,4,8,6,4,4,4,67,4,4,4,8,4,0,4,
  4,233,5,4,4,5,17,0,6,4,4,4,4,14,4,6,2,6,4,6,4,193,0,0,4,4,5,4,4,11,5,17,4,2,5,10459,4,4,4,6,31,
  51713,4,5,4,4,2,0,13,4,6,55921,1,17,4,4,257,5,0,4,4549,17,0,4,4,4,4,4,4,2,4,4,4,4,0,4,6,4,5,0,
  4068257,4,0,37,2,4,17,4,13,2,4,6,8,4,4,17,41] (by decide +kernel)

set_option maxHeartbeats 0 in
def c77 : Chain 27135 [] 20217 := c76.step [
  2,5,4,8,4,5,0,4,17,4,4,4,4,0,2,4,31,2,4,4,4,0,0,1,4,2,13,19,4,4,6,2,4,0,257,6,4,0,4,4,4,6,0,4,2,0,2,
  4,89,4,4,83,2129,5,4,4,4,0,4,4,4,6,4,4,2,4,4,4,18,2,0,4,5,37,4,1217,1,5,0,4,32833,4,6,4,193,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c78 : Chain 27135 [] 20494 := c77.step [
  2,300583,2,17,4,4,4,0,6,2953,27409,0,6,4,17,4,4,4,6,0,613,4,734729,17,4,4,4,41,432961,0,4,6,6857,4,
  6,0,4,4,4,4,6,4,4,5,6,4,12,0,4,18,17,4,4,97,12769217,0,4,4,4,0,4,17,17,4,5,4,6,6,17,4,179,241,4,4,8,
  4,1180771,4,4,4,5,4,5,5,4,8,4,4,5,4,2,0,29983,315617,4,0,4,4,17,2,4051,2,6,8,0,4,4,19774603,41,59,
  56433121,4,6,641,4,0,31,12,577,4,157118329,2,4,4,4,4,4,0,4,4,9001,1,4,41,193,14593,0,4,2,0,8,4,4,5,
  41,6,4,17,342521,24,4,4,17,107201,4,0,8,6,4,4,4,1,5,1373761,4,4,4,4,4,8929,4,4,4,2,6,5,0,4,17,37,4,
  41,8,257,1,43,4,4,4,61,2,4,8761,1049,6,4,17,4513,257,0,0,223,4,4,4,2281,5,5,4,4,4,4,4,4,113899,0,4,
  6,4,4,1,6,4,4,0,1,4,0,521,20,4,4,0,4,41,4,4,17,1489,0,4,4,4,6,404958643,4,4,4,12,4,8,8,1,693881,4,4,
  0,2334403,4,0,1,20393,4,5,13,499,5,4,4,4,4,17,0,6102769,4,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c79 : Chain 27135 [] 20807 := c78.step [
  2,17,5,0,4,89,5,4,4,4,30,2017,12,11411,19,4,2,4,5,4,307,4,0,8221,43,8,4,0,1,4,4,6,1021,4,0,4,4,4,8,
  4,4,193,0,0,4,4,5,41,5,34513,5,5,20748997,4,6,12,41,4,5,41,8,4,4,4,4,2,5,4,17,4,0,4,5,6,5,4,6,5,0,4,
  0,6,4,4,31,577,4,1,5,4,0,5,4,5,0,13,6,4,4,0,4,391476097,4,4,4,4,5,4,43,6,6,3881,4,17,4,4,4,4,17,4,6,
  4,14,0,4,4,5,5,4,6,17,6,31,29,4,4,97,4,17,0,6,113,4,4,4,11,4,6,4,4,0,2,4,6,5,613,4,4,6,4,1777,4,4,4,
  4,23011,4,4,17,11,4,5,4,1,4,4,2,1697,953,4,569,17,577,4,6,17,6,6,4,5,0,4,19,4,5,5,17,4,4,8,1409537,
  17,233,1,4,4,4,4,52627,4,5,5,4,5,0,4,193,4,5,4,4,17,4,13,4,1427,5,4,5,1481,4,6,4,4,8,0,4,6,4,6,4,6,
  4,194681,4,4,4,4,4,381168457,4,4,1063,2,17,4,41,17,4,0,4,2,0,4,4,19,769,0,4,4,5,4,6,4,0,5,4,736249,
  4,4,4,193,0,1,4,5,4,4,19,4,4,5,4,5,4,1801,4,2,0,5,4,11489,2,4,4,4,4,0,13,8,4,4,5] (by decide +kernel)

set_option maxHeartbeats 0 in
def c80 : Chain 27135 [] 20999 := c79.step [
  2,4,0,6,4,0,4,4,4,6,4,10957,4,17,1,19,41,0,4,4,5,4,6,4,17,6,1,6,4,0,4,2,4,5,1,4,4,4,4,4,893521,0,
  1697,41,7,4,4,2,4,4,4,4,4,5,1,4,4,0,4,19,4,4,6,3449,4,0,5,8,17,46889,1,41,12,4,14,14,6,5,1979251,
  21283,59,0,4,4,4,6,2,0,4,17,0,4,5,4,4,4,64922947,4,4,4,4,4,4,6,2,455601721,6,19,241,4,4,4,4,193,5,
  41,2,0,4,5,4,5,5,4,241,0,4322683,4,4,0,4,523,43,4,4,151,4,4,5,13,4,12,13,41,41,4,6,4,4,4,1,953,4,6,
  4,2251,5,17,17,6,5414657,6,0,4,4,0,4,59,6,4,0,19,4,5,6,4,4,0,353,4,14,4,4,97,17,0,4,12,4,4,4,49939] (by decide +kernel)

set_option maxHeartbeats 0 in
def c81 : Chain 27135 [] 21253 := c80.step [
  2,4,0,4,8574977,0,4,4,41,6,5,6,6,4,4,4,4,4,5,6091,4,5,307,17,83,4,17,17,2152793,4,4,6,4,17,4,727,4,
  4,4,4,19777,17,4,4,7,0,4,5,641,4,17,4993,4,4,17,7,17,0,12,31,499,4,4,4,17,5,5,4,4,0,4,4,4,4,4,6,6,
  41,4,4,8,4,4,19927,12,4,5,307,4,0,0,4,6,0,4,4,4,4,0,4,5,6,6,4,8,5,4,1021,139,4,6,6,6,4,0,4,4,8,1,5,
  1,6,4,31,4,0,4,107857,4,0,1,4,5,4,4,2,5116193,4,0,4,101,4,4,4,283,5,5,564037057,4,0,1,4,17,4,5,6,4,
  4,4,8,4,5,4,1,137,4,2,4,4,4,4,17,4,4,4,4,577,5,4,1,281,12,1,4,4,4,4,4,5,56633,4,193,19,4,0,4,4,0,5,
  19,4,5,4,17,4,4,2,6,4,0,0,4,6,0,4,5,4,5,5,4,17,17,13,4,4,2,17,89797,2,6,4,6,4,0,4,1,6,2,13,5,4,4,6,
  8,5,8,4,4,11,5,4,6,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c82 : Chain 27135 [] 21468 := c81.step [
  2,4,4,0,0,4,4,5,17,5,4,18,5,4,4,0,3229,193,8284841,4,17,6,17,4,1,4,6,4,0,4,4,0,4,5,4,5,4,31193,4,0,
  4,4,17,0,4,4,4,17,4,4,4,277601537,6,4,4,0,13,6,4,4,3881,4,4,13297,13,4,4,5,4,14271919,16001,4,4,4,
  113,0,0,4,7,5,4,19,6,4,4,1,4,4,1,19,4,0,4,4,5,4,13297,4,6,0,4,1,17,0,4,4,4,17,0,6,353,4,4,4,2,4,43,
  4,6,257,4,4,4,5,0,4,5,5,1,6,11,4,5,4,5,4,4,41,4513,0,4,193,6,2,4,4,577,6,6,4,15601,6,3121,4,1049,5,
  4,6,4,177761,12,1549,17,4,41,13,2,4,4,8,4,0,6,6,5202073,4,4,4,4,5,0,4,4,2777,4,4,17,4,4,2179,4,5,17,
  4,4,2,0,4,4,0,12,4,193,4,84,4,6,5,2,4,4,5,4,13,1049] (by decide +kernel)

set_option maxHeartbeats 0 in
def c83 : Chain 27135 [] 21803 := c82.step [
  2,4,4,592681153,4,4,4,4,0,1,8,4,2,6,1657,4,0,193,41,11,0,5,4,58451,4,4,6,7489,0,0,4,9587,4,4,4,19,5,
  5,4,4,4,4,4,4,0,41,4,6,4,193,193,4,5,6,6,4,6,6,4,6,4,0,281,5,4,6,4,4,5,4,2,4,17,4,4,17,0,4,4,8,397,
  5,41,4,5,0,4,4,5,18,9649,67,4,1,8,17,4,184409,2113,193,4,7,2689,4,0,4,4,113,4,4,4,5,17,61,4,41,4,17,
  4,141649,4,1117,2,4,433,4,1759,4,37,4,120713,257,4,0,151,38873,0,2297,4,4,0,4,4,6,4,727,6,47297,0,2,
  4,4,5,4,4,4,5,17,43,4,0,1,4,4,0,6,136327,53043593,4,4,86137,4,4,4,4,5,4,4,4,59,6,4,17,4,0,103,4,193,
  0,34366309,264331,2,4,4,4,4,0,4,2,7,5,6,8,5,4,0,4,5038849,4,5,17,4,6,4,4,1033,4,2,4,97,5,5,4,449,0,
  4,18,17,8,0,4,4,4,6,19,17,0,4,1,61,4,5,4,17,3329,0,4,4,0,4,19,89,4,0,4,193,4,4,4,4,0,1,41,4,6,4,269,
  4,0,0,1,4,4,1,4177,4,4,137,1,8,0,67,41,4,4,4,67,17,4,4,4,17,5,0,4,4,6,41,283,43,4,0,4,4,4,3706609,
  20,4,41,4,127,4,4,43,6,2,0,5,4,4,0,4,4,20177,2,0,5,12,4,4,4,8,4,4,967] (by decide +kernel)

set_option maxHeartbeats 0 in
def c84 : Chain 27135 [] 22069 := c83.step [
  2,4,4,4,4,16657,0,193,7,0,2,4,4,4,0,4,5,5,1,4,17,17,4,11527,4,17,31,35081,4,0,4,4,6,4,8,41,233,2,0,
  4,4,4,5,4,4,6,12,4,6,4,4,4,6,0,4,4,5,4,4,5,11,6,2,19219,4,4,1609,4,4,5,5,19,41,89,6,4,4,4,6,4,4,1,4,
  4,17,4,4,17,4,4,13,8512081,6,4,4,8,4,4,4,3881,4,0,4,4,727711,0,4,4,19,6,5,12,4,4,41,4,17,17,14,4,4,
  4,6,4,4,6,7537,857,6,277,4,4,6,5,17,4,4,5,4,4,12432689,8,17,13,4,4,1,4,4,4,0,1,17,0,61,10781,5,4,4,
  4,6,0,6,4,17,0,4,4,4,6,8,4,98849,4,0,4,41,5,2,8,4,8513,5,4,4,0,4,4,4,4,1,4,36929,4,4,19,1009,17,4,
  1481,15913,5,4,29,17,5,193,6,6,4,1,4,2,0,5,4,4,4,4,4,4,5,929,6,83,0,4,4,6,4,0,43,641,0,8,4,4,5,4,4,
  4,2,2593,4,17,0,0,4,4,4,4,19,17,4,0,2,4,17,4,2,76579,5,4,17,43,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c85 : Chain 27135 [] 22130 := c84.step [
  2,97,4,4,0,4,6,0,4,4,1049,2,2,4,4,0,6,4,4,13297,5,17,41163289,193,4,0,4,0,4,4,2,4,61,4,4,4,5,
  2696677,5,4,811,4,4,0,4,19,21737,4,2,589763,4,2,4,4,4,0,41,2,4,5,0] (by decide +kernel)

set_option maxHeartbeats 0 in
def c86 : Chain 27135 [] 22271 := c85.step [
  2,4,0,1,2,3449,0,4,31,4,4,581731,4,4,5,4,4,4,0,4,41,4,4,14,14401,17,5,43,4,59,4,5,114,17,2,4,4,4,0,
  4,4,4,4,1531,30467,6,4,4,4,4,5,103,4,4,0,4,266444701,4,4,4,4,4,0,2,4,4,6,4,5,8,4,0,43,4,0,193,6,17,
  5,6,6,4,4,1303,2,6,0,0,2,5,5,4,41,4,5,6,4,4,4,2,4,4,0,4,8,4,5,4,5,4,14156897,0,4,61,4,4,2,97577,4,4,
  250753,4,4,6,4,6,4,4,2,11,4,8,6,4,0,4,4,17,4,4,41] (by decide +kernel)

set_option maxHeartbeats 0 in
def c87 : Chain 27135 [] 22489 := c86.step [
  2,5,4,4,4,4,43,2,4,5,41,4,43,4,641,41,1697,4,0,14177,4,8,4,4,17,5,6,4,17,4,1097,4,4,0,17,4,12697,4,
  4,4,4,17,0,12,17,4,4,8,4,4,5,4,17,4,4,4,433,4,4,4,4,6,0,4,641,0,0,4,6,4,97,19,11,4,5,4,4,0,13,6,4,0,
  13,12,525944057,4,4,8,1481,5,4,4,41,2,4,4,5113,5,0,17,857,4,6,4,17,0,4,4,17,17,4,4,4,0,4,661,2,5,4,
  4,19,4,0,537637,17,5,12,4,4,5,4,2,4,4,6,5,17,8,449,4,5,0,4,6,17,2,8,1,4,193,367,6,809,4,4,1,6,4,6,
  97,4,0,0,4,6,4,4,4,5,353,0,4,12,0,4,4,11,4,5,17,4,5,4,4,4,0,0,2,4,577,1,17,4,4,5,8,586273,5,13,2,17,
  0,4,4,193,17,854896769,4,4,8,5,4,1629317,0,5897,8,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c88 : Chain 27135 [] 22889 := c87.step [
  2,449,4,0,4,4,123295873,0,13,103,4,4,4,6,4,4,4,4,17,4,4,4,701699,4,0,4,4,4,19,4,4,17,4,4057,4,8,6,
  103,4,6,4,4,6,0,4,4,113,4,4,43,5,4,8,4,4,0,4,17,4,4,4,6,2,0,4,4,4,1,4,5,4,17,0,97,4,4,4,19,4,0,1,6,
  41,4,4,4,4,10529,4,6,4,5,4,4,2,6,17,1327,5,0,2,4,6,5,5,4,23081,193,499,4,4,5,0,13,4,37,6,4,4,4,1,4,
  4,0,1,17,8,0,4,67,43,4,4,4,17,4,6,4,12,0,4,183914113,5,5,0,4,4,4,1,8,8,4,86257,19,29,4,577,0,17,4,0,
  4,4,0,4,6,257,5,0,4,4,6,307,4,142369,17,17,4,4,17,4,10601,4,0,4,13,4,5,13,5,19,4,17,6,4,0,17,4,4,0,
  4,4,6,6,6,4,107201,2,5,4,10243,5,4,6,4,4,18,4,4,4,8,2,4,0,4,6,4,4,0,4,17,8,0,4,661,17,4,5,11,
  3385793,0,769,5,4,4,4,17,5,4,8,1187,17,4,19,4,0,4,4,1,6,1,4,6091,4,4,4,4,4,4,4,5,5,0,439,4,4,4,
  65003,17,4,5,4,2389,0,4,4,17,4,0,4,4,4,4,19,307,5,6,19,5,4,17,4,6,4,4,975661,4,0,4,19,4,2,6,4,4,4,4,
  4,4,0,4,6,38891,6,4,41,4,4,17,13,4,5,13,457,4,4,6,6,5,4,5,6,17,5,4,577,4,41,43,4,41,4,4,4,142369,
  157,2,19,4,4,0,17,4,0,13,14323,17,5,4,4,1187,4,4,4,17,0,17,4,4,241,4,4,6,8,0,4,6,0,8,4,2113,4,5,103,
  4,1021457,641,4,4,6] (by decide +kernel)

set_option maxHeartbeats 0 in
def c89 : Chain 27135 [] 23159 := c88.step [
  4,4,6,0,4,19,449,4,4,127,4719041,4,1,17,5,0,4,307,17,12,4,4,6,2,0,4,433,0,4,5,4,6,4,151,4,0,4,6,41,
  2,13,7001,4,4,6,4,4,4,0,4,89,5,4,5,2,8,12,6,89,4,4,4,30,41,101921,4,4,5,157,4,4,6,0,4,4,8,4,8191,17,
  4,0,8,5,4,1,4,4,0,4,19,4,17,4,4,113,4,5,4,4,4,4,4,4,5,4,1009,4,0,2,146875961,6,5,17,2778067,233,4,4,
  4,4,0,0,2,6,4,4,4,4,5,8,19,8,5,6,4,193,0,18,4,19457,4,4,39330769,4,5,4,68443,6,0,2,283,11,4,41,7369,
  4,0,17,19913,4,4,4,41,4,17,4,4,112129,0,0,4,101,4,4,5,11,5,4,4,4,4,49939,4,4,18,13,4,4,4,67819,5,4,
  4,0,4,5,0,4,2,571,4,1,17,4,6,4,4,6,4,4,589507,2140001,17,4,4,4,4,4,1,4,0,1,4,1021,4,0,4,4,0,1,4,6,
  2113,4,193,1313057,6,6,4,1433,0,0,4,4,0,8,101921,6,4,0,283,4,449,61,2,4,5,4,36343,4,4,4,41,1249,4,4,
  121789,4,5,4,17609] (by decide +kernel)

set_option maxHeartbeats 0 in
def c90 : Chain 27135 [] 23407 := c89.step [
  2,17,0,17,4,4,41,4,4,0,4,4,2,6,4,12347,4,5,0,13,4,4,13,4,4,4,5,386047,41,0,18,341917193,193,0,4,31,
  387089,4,193,4,6,5,6,4,5,0,2,5,8,4,4,4,4,0,4,997,17,0,5,2,6,4,1579,233,4,0,410497,4,34867267,0,4,6,
  4,6,0,5077,4,4,11617,4,5,4,6,1,4,4,3833,89,4,4,4,4,6,17,61,6,4,4,4,5548369,4,5,4,4,6,4,4,17,4,24,4,
  89,15601,0,0,4,4,2,4,4,2,12289,6,4,4,0,4,19,4,0,577,2,6,4,1,234007,1171201,4,5,127,560017,30,4,5,5,
  5,5,4,17,4,5,4,8,0,4,19,1289,4,1518733,6,4,17,0,4,8,4,41,4,11,4,6,17,41,0,20,4,4,5,4,67,11,17,157,
  41,4,4,4,4,100609,4,4,41,4,4,4,4,4,0,1,75211,17,4,4,6,6,4,19777,4,4,0,5,6,6,37,4,6,1697,4,0,4,17,4,
  7351,4,4,4,5,4,4,2657,4,137,4,4,0,4,17,0,4,43,19,4,0,4,5,4,4,17] (by decide +kernel)

set_option maxHeartbeats 0 in
def c91 : Chain 27135 [] 23549 := c90.step [
  2,0,4,6,4,4,4,2,4,0,5,4,1697,5,4,4,17,4,4,4,4,4,4,2,4,157,61961,13,4,4,0,4,4,5,0,4,4,0,4,4,19,5,1,4,
  5,4,4,4,17,4,4,271,5,1100921,10789,4,4,0,4,13,4,1,1,4,4,4,0,4,4,0,4,265020289,2,121672769,4,4,6,
  44417,4,58352233,17,4,0,4,14,0,157,4,4,5,113,4,4,5,4,4657,12525881,0,193,4,4,4,4,6,6,0,0,1,2,109,4,
  2,8,4,4,4,8,4,5,4,6,0,4,4,14,4,6,4,4,4,3691841,1,4,5,127717,5,17,4,5,4,113,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c92 : Chain 27135 [] 23691 := c91.step [
  2,41,17,0,4,19,1289,41,4,4,2,4,0,4,4,0,2,5,11,6,0,26497,4,5,4,19,12,0,17,8,4,4,4,4,4,4,5,4,2,0,4,4,
  5,5,4,6,17,0,4,4,4,6,4,19,31,6,1153,4,4,0,2,4177,446417,9361081,61,5,17,4,0,4,7817,17,4,4,4,0,4,241,
  43,5,4,233,17,4,17,4,4,0,14,4,4,769,0,4,4,0,4,2,4,5,41641,6,4,4,4,0,193,6679,4,4,6,4,4,6,29939713,
  7882529,5,4,17,0,13,4,4,0,4,3187,44,4886689,4,4,4,4,4,13,7,4,1433,5,17,4,0,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c93 : Chain 27135 [] 23789 := c92.step [
  2,4,5,6,4,6,4,6,4,4,2,4,6,89,5,4,41,37,4,6,593,4,13,6,4,4,2,4,4,5,1,61,4,4,4,4,6,0,4,2,4,2,4,587,6,
  4,0,4,4,3041,1,4,4339,0,8,4483,17,433,4,41,4,17,2305777,4,5393,2,13,4,4,4,4,4,17,0,4,439,4,4,4,4,5,
  4,577,4,2689,0,4,4,67,6,4,433,5,4,4,1,4,0] (by decide +kernel)

set_option maxHeartbeats 0 in
def c94 : Chain 27135 [] 23813 := c93.step [
  2,4,4,0,5,17,2,4,2,21468907,4,17,0,1,4,0,4,19,4,5,0,6,2,0] (by decide +kernel)

set_option maxHeartbeats 0 in
def c95 : Chain 27135 [] 24122 := c94.step [
  2,4,17,0,5,43,2689,4,4,4,4,4,6,20,853571,0,4,4,2,4,4,6,17,0,17,72673,4,5,4,4,4,1619329,4,4,17,4,4,4,
  6,4,4,2,193,4,5,1,4,5,193,6,4,0,4,3757471,4,4,3847,41,1409,4,12329,43,41,0,4,19,179,4,0,4,4,0,6,4,4,
  17,4,193,4,5,4,4,4,4,0,4,307,18,4,4,6,4,4,4,20641,4,13,97729,4,6,4,6,4,4,4,4,4,4,0,4,1459793,14,41,
  5,6,4,4,257,4,0,449,17,17,41,4,12,17,4,739,4,113,0,8,4,5,0,4,488513,4,5,5,4,193,17,114,4,4,5,2,43,4,
  5,2,12,4,0,0,1777,4,0,4,48817,4,4,0,4,5,4,862219,4,8,26393,4,4,43,89,4,17,6,17,0,4,433,4,4,8,4,6,0,
  6,4,5,4,41,499,5,6,103,5,4,4,4,2538241,0,0,4,4,4,4,6,11,4,6,1459,17,4,1,4,4,5,6,4,4,160603873,4,4,4,
  4,4,13,17,6,4,41,4,4,0,17,193,0,4,4,4,0,4,4,4,6,1,30559,2,5,4,4,41,0,17,35521,17,5,0,4,4,4,109,19,6,
  4,5,6,280771,4,1289,4,4,6,0,4,6,17,4,6,4,5,4,4,8253689,4,4,4,4,17,17,4,3590011,4,1,6,4,0,0,1,4,0,13,
  4,4,4,6] (by decide +kernel)

set_option maxHeartbeats 0 in
def c96 : Chain 27135 [] 24239 := c95.step [
  2,6,0,4,17,2,4,4,4,4,4,4,6,17,0,0,4,5,5,4,6,2,5,4,4,4,4,661,4,4,4,4,4,668609,4,4,10116913,4,4,0,4,
  224401,0,4,8,4,4,0,1697,4,0,6,4,4,6,1,1021,31,17,4,5,4,5,6,61,4,711709,6,6,193,4,0,7841,17,0,1,17,4,
  5,4,12,2,17,89,8,17,0,4,4,4,5,4,31,1217,4,0,4,4,17,4,6,4,8,4,19,4,4,4,33298553,6,0,0,4,6,4,4,19] (by decide +kernel)

set_option maxHeartbeats 0 in
def c97 : Chain 27135 [] 24334 := c96.step [
  2,257,0,6,6,4,7457,4,4,0,17,4,17,4,14,4,4,0,0,4,7,5,13,4,5,4,4,6,5,4,2,769,2,4,4,14,6,18,13009,4,17,
  4,0,4,4,0,2,15034937,17,8609441,0,17,4,0,4,12,8,17,4,13,2917,4,4,137,4806001,4,4,6,4,17,4,6,12,5,17,
  4,17,0,1,4,17,5,4,2,4,121921,6,2,4,6,5,6,8,0,13] (by decide +kernel)

set_option maxHeartbeats 0 in
def c98 : Chain 27135 [] 24415 := c97.step [
  2,4,4,0,4,17,17,4,4,41,0,4,61,6,577,4,41,17,6,4,4,41,5,12,5,19,4,2,2,4,4,41,4,1,0,13,4,6,4,4,6,193,
  4,4,18,4,17,4,3329,4,4,5,2,4,4,8,4,4,4,2,13,2,5,4,17,4,4,0,8,12,0,4,19,2,4,5,6,5,5,18,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c99 : Chain 27135 [] 24551 := c98.step [
  2,0,4,4,43,4,12,4,8,0,6,4,5,0,17,4,4,37633,2,4,4,0,4,137,4,4,1,7,845562209,4,89,2,3329,0,4,41,4,0,4,
  31,4,5,4,4,4,5,4,4,3169,0,2960609,4,8,5,4,17,4,0,0,13,17,0,2,19,17,4,0,4,4,4,241,4,6,0,4,5,4,17,4,4,
  6,4,0,4,101,4,4,8,4,4,5,2,4,6,1,4,641,5,157,151,89,4,4,4,2,4,0,4,5,1657,4,19,11,4,0,6,4,4,13,4,4,8,
  4,2833,5,17,4,4,4,0,4,13,5,4,18427,6] (by decide +kernel)

set_option maxHeartbeats 0 in
def c100 : Chain 27135 [] 24751 := c99.step [
  2,4,0,12,17,0,5,4,17,4,4,6,4,233,67073,2,41,4,0,4,6,1,4,4,17,5,0,4,4,2,30,4,6,0,6,67,4,4,4,97,14,0,
  4696513,4,2576593,0,4,4,2,17,4,1,4,0,17956889,4,14,4,4,241,6,5,4,4,4,4,0,307,4,5,61,4,14,4,6,4,4,5,
  4,41,4,0,4,4,5,4,1,67,4,4,4,4,4,5,41,29,2,4,1,6,4,4,4,2,6,4,277,19,29,4,4,4,4,17,4,4,41,0,4,17,6,5,
  0,103,6,0,13,4,4,8,4,4,17,5,5,4,4,0,0,4,4,5,6,17,6,4,5,30,4,4,197921,60427,4,4,4,4,4,41,4,4,1873,0,
  4,4,1680617,4217,4,137,4,4,1,223,4,0,4,4,4,8,1,4,4,4,4,0,1217,0,4,29633,15859,5,4,24,4,5,8,4,4,5,13,
  4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c101 : Chain 27135 [] 24907 := c100.step [
  2,0,4,8,4,2,8,4,4,4,0,1,67,0,4,4,5999633,4,4,34313,274697,35660561,151,4,77713,4,4,991,4,4,6,4,4,0,
  5,4,499,0,1,4,26113,5,0,4,4,0,4,449,4,5,5,19,63977,4,17,17,4,4,0,2,4,37,4,4,193,5,4,4,2,4,1,4,18,0,
  4,13,4,929,4,6,4,4,0,1,2,4,2,5,4,4,4,4,5,4,4,41,4,0,4,4,6,2560849,397,4,4,4,4,4,233,6,4,17,1,4,114,
  4,4,0,4,4,4,4,1,1,17,4,4,4,25944769,6,4,4,7,0,4,4,6,4,0,14401,2,0,4,4,4,0,4,2,4,17,4,4,4,4,5,274693] (by decide +kernel)

set_option maxHeartbeats 0 in
def c102 : Chain 27135 [] 25199 := c101.step [
  2,17,4,17,4,4,74713,4,4,4,13,4,4,5,4,67,2089,4,4,0,17,0,0,4,89,0,4,4,641,4,2089,4,4,4,5,17,59,1777,
  4,21277,4,0,4,4,4,5,0,4,4,0,4,5,17,17,0,1,4,4,4,4,4,6,4,1409,6,5,61,4,4,4,5,103,4,5,1021,19,4177,4,
  4,4,5,4,1,4,4,0,4,19,809,4,4,5,7649,6,4,4,6,0,8,8,4,5,0,6,4,4,13,4,17,5,1331489,4,378463,4,6,4,17,0,
  4,4,17,31,4,4,19,5,0,67,4,0,13,4,1433,5,5,4,4,17,284777,4,4,0,4,41,6,0,61,19,4,4,0,4,89,5,4,4,17,4,
  4,367,6,4,4,4,4,0,0,4,41,5,4,183748049,257,1669249,4,4,4,4,17,271,78707,233,109,4,4,4,6,4,193,0,0,
  135617,5,6,4,4,4,5,17,4,2,0,307,4,6,4,17,4,65809,4,4,4,4,4,5,4,307,0,4,4,19,4,17,577,5,0,4,8,6,0,4,
  19,4,17,4,4,2,4,5,4,4,0,6,41,4,6,0,4,4,0,4,72661,4,4,8713,2251,2,4,193,5,17,4,0,782497,6,4,4,4,4,5,
  6,4,4,2,281,4,4,0,4,613,4,5,4,41,4,4,0,2,17,2,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c103 : Chain 27135 [] 25523 := c102.step [
  2,4,0,4,4,0,17,4,4,8681,4,4,4,6,0,145441,257,5,4,4,5,5,6,19,5,4,6,2696677,4,0,8,8,2017,5,5,6,4,4,4,
  4,89,4,0,4,4,6,4,593,881,2,1,353,4,5,13,4,165313,0,4,182701,4,6,4,1777,4,0,6,1,7,0,13,4,1249,4,4,4,
  4,6,17,439,1601,4,4,2,4,8,4,0,641,0,4,4,5,1,4,5,17,4,0,67,4,5,6,31721,4,0,4,229,43,4,193,6,4,0,0,4,
  4,17,4,31,114,6,0,2,4,0,6,4,8,5,4,5,17,6,17,5,4,17,4,67,5297,5,1,6,1777,4,5,4,41,0,43,4,5,0,4,4,
  73082497,17,4,4,4,5,0,4,14,4,1442633,4,2833,4,0,577,4,4,1,19,6,0,5,31183,4,4,230033077,4,4,4,4,6,5,
  0,4,4,2113,5,4,4,193,4,4,4,6,5,18,11481199,4,4,41,4,4,4,0,6,6,0,4,6,4,4,0,6,4,4,1597,4,89,5,4,8,4,2,
  43,1777,8,6,4,4,17,0,4,4644433,17424347,2,4,4,4,4,4,19,4,4,2,1409,4,4,8,6,449,4,0,4,307,4,4,4,43,5,
  5,4,4,0,1,4,4,0,4,4,41,4,4,4,4,4,0,4,5,4,193,2,4,4,0,4513,17,4,293252191,4,17,5,4,67,4,17,4,6,17,2,
  4,4,137,0,6,4,4,4,0,4,4,0,5,5,6,638977,5,3319] (by decide +kernel)

set_option maxHeartbeats 0 in
def c104 : Chain 27135 [] 25639 := c103.step [
  2,4,4,4,4,0,4,137,6,4,4,6,17,4,17,8,98873,17,13,4,4,4,14,4,4,79,6,41,4,0,17,1,4,0,439,4,41,4,0,4,6,
  0,4,4,4,0,4,4,2,6,8,4,4,0,569,4,17,5,4,19,2,6,4,3102793,4,4,13,4,4,0,257,4,4,4,4,5659,193,5,5,17,5,
  0,4,4,5,5,4,4,5,0,222553,4,4,6,577,641,111825331,6,4,12,4,0,6,13,4,193,13,41,1,4,0,4,241,0,4,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c105 : Chain 27135 [] 25827 := c104.step [
  2,17,4,13,43,4,38,4,4,0,0,4,47569,0,314113,6,4,193,0,4,4,5,4,23827,12,0,8,4,5,4,4,41,4,5,10180481,2,
  4,0,0,4,59,2,0,4,5,0,6,4,6,0,4,2273,4,17,4,14,4,0,0,13,2,6,8,5,11,4,4,4,4,0,4,17609,45697,0,4,4,
  4513,4,4,4,97,4,5,4,17,17,41,17,17,4,229,6,4,4,8,19,2,0,2,4,4,4,6,4,17,4,4,4,8216693,4,4,4,41,5,0,4,
  17,5,4,4,4,5,4,367,5,4,17,4,4,0,0,4,4,8,7,1,17,4,353,2,193,5,4339,17,4,4289,4,2731,4,2081,4,89,17,4,
  5,4,4,5,4,4729,19,16673,5,4,4,0,4,37441,41,0,4,233,4,4,6,4,6,0,0,4,4,5,4,6,6,5,6,4] (by decide +kernel)

set_option maxHeartbeats 0 in
def c106 : Chain 27135 [] 25919 := c105.step [
  2,0,2,4,4,0,4,13,4,17,6,4,4,4,0,5659,4,0,4,8,83,4,0,257,5,0,6,4,17,0,4,30181,6,6,10597,4,17,4,4,4,2,
  4,4,12,4,4,0,8513,4,0,4,10459,4,5,2,229,4,4,6,4,4,5,2777,13913,7,17,4,1,4,4,0,43,4,4,577,4,4,0,6,19,
  4,4,4,6,4,0,5,4,4,5,4,20] (by decide +kernel)

set_option maxHeartbeats 0 in
def c107 : Chain 27135 [] 26099 := c106.step [
  2,4,0,4,6,4,6,89,6,8,4,4,41,6,4,4,353,4,0,4,4,5,4,5,11,12,5569,1,4,0,41,41,4,4,8,794089,123593,4,6,
  103,2893721,6,0,1,5,0,4,5,4,5,5,17,4,0,4,4,17,6,4,4,17,4,4,17,4,0,5,67,4,4,13,2,4,4,0,2,17,4,13,4,8,
  5,4,6,29,8,8,4,2,433,0,4,137,0,9377,5,4,4,4,4,4,5,13,52553,5,5,17,2,4,4,4,4,16433,0,4,4,6,4,4,5,2,4,
  0,8,17,0,4,4,17,0,4,6,4,4,4,3517,4,5,4,367,5,4,52711,4,4,4,5,4,17,4,4,6,4,0,4,13,17,2,0,4,17,4,4,4,
  5,0,4,19,5,4,0,2,4,38,5,19,4,0,13,17] (by decide +kernel)

set_option maxHeartbeats 0 in
def c108 : Chain 27135 [] 26333 := c107.step [
  2,4,251718073,4,4,0,5,4,281,4,4,17,501233,5,4,6,193,0,22039,4,4,17,4,12,6,4,6,4,4,5,0,4,67,1249,787,
  4,89,4,0,4,5,5,6,4,4,0,4,4,4,4,1,41,17,0,0,4,41,2,4,41,4,4,0,4,4,0,4,4,6,0,4,4,6,4,4,0,193,4,0,1,7,
  6,4,5,2,5,5,4,4,0,277,4,41,241,4,6,41,4,4,4,4,6,0,6,2,8109679,4,19,1889,4,0,6,4,4,6,2,17,0,4,
  22088509,4,4,4,151,753679841,0,17,4,29,0,4,4,193,4,193,5569,4,4,8,2017,4,5,13,727,4,4,17,18199,4,0,
  0,41,4,0,4,19,32801,5,0,4,17,4,90289,4,4,4,17,4,333673,17,4,41,4,0,0,4,4,0,4,5,5,4,6,3277699,6,4,6,
  4,17,4,4,41,4,96377,4,8,4,0,0,4,4,5,1423,290347,4,5,5,4,4,0,20143,160081,5,0,577,787,193,4,4,4,17,4,
  6,6,41,0,4,19,6,5,5,6761,4,281981321] (by decide +kernel)

set_option maxHeartbeats 0 in
def c109 : Chain 27135 [] 26554 := c108.step [
  2,4,193,17,4,1399,5,17,4,4,4,4,5,13,17,0,13,4,4,4,17,647011,4,6,13,41,4,5,4,2,4,577,9833,4,
  121441409,4,0,4,6,4,4129,20,4,5,0,4,4,5,4,19,18713,0,5,4,571,4,6421,2,4,0,5,89,11953,0,4,4,2,41,0,4,
  4,4,4,0,4,0,9619,1080481,4,4,0,92221,4,0,0,61,7,4,1,4,12,4,6,4,5,4,17,41,6,4,4,8,6,569,4,253917617,
  248401,4,0,4,5,0,41,4,4,4,0,2,4,0,4,19,2,4,1,13,347,4,1,4721,4,5,4,1200889,61,5,4,4,5,471841,0,4,6,
  0,2749,4,321193,6,4,19,4,5,89,6,4,0,19777,4,5,0,13,17,193,4,5,4,41,5,13,4,5,0,4,4,4,5,4,6,17,4,0,4,
  2969,0,4,8,4,353,0,2,4,4,6,41,17,0,5,5,4,4,4,4,6,0,4,4,73,4,4,2,4,5,5,4,8,0,193,4,4,5,13697] (by decide +kernel)

set_option maxHeartbeats 0 in
def c110 : Chain 27135 [] 26915 := c109.step [
  2,8,6751009,1,4,4,5,6,2,6,0,4,5,6,4,0,769,5,0,8,17,4,4,4,4099,4,17,4,4,41,5,5,4,41,0,4,4,145987,4,0,
  4,4,4,13,7213,4,5,12,4,4,4,14,0,6,4,0,1433,36451,0,4,6,4,5,4,2,4,5,1,4,193,4,97,19,5,4,6,97,4,0,0,
  503137,6,0,61,4,4,4,4,577,241,0,4,4,4,0,0,4,11173,4,6,4,7681,0,0,4,17,4,4,6,5,5,5,4,4,0,13,4,
  220892657,0,4,19,41,4,4,4,4,17,0,4,312929,283961,4,17,281,5,0,17,4,0,1,4,6,0,41,4,108756299,17,4,4,
  4,0,4,6,7,4,8,6,19,4,0,4,4,0,127,4,4,5,4,4,5,41,6,4,17,4,5,4,6,4,4,19,929,5,0,65119,4,4,1021,19,5,
  593,4,74270629,4,4,1,6,2,0,0,4,41,0,4,4,17,5,1,4,4,4,41,4,41,0,4,4,4,12,6,0,4,0,0,1,41,5,61,17,179,
  4,4,30,23015761,0,103,521,4,0,4,277,846229633,8,4,4,2,4,0,4,98911,0,15497,4,6,4,0,4,4,4,790393837,
  42793,193,5,5,906349,4,4,4,4,4,0,4,2,4,0,4,4,4,5,0,4,35617,4,67,4,4,5,31,13,4,2,5160721,41,4,2,5,41,
  6,0,13,8,17,4,0,4,5,5,18,4,213193,0,4,13669,4,2,4,97,2,0,0,4,4,2,4,577,11,2188033,0,6,4,0,2,19,4,4,
  1,4,6,0,0,4,193,0,4,4,71947,5,4,19,11,4,5,1051,5,0,8,4,17,0,4,389089] (by decide +kernel)

set_option maxHeartbeats 0 in
def c111 : Chain 27135 [] 27135 := c110.step [
  2,627943969,2,4,4,4,0,6,5,0,41,5,11,4,0,17,17,4,6,4,8017,0,4,8,4,17,17,4,17,0,5,4,5,17,4,4,12,4,4,4,
  4,0,12,19,2,4,8,523,4,4,20897,4,41,0,0,6,3217,0,0,12,193,5,0,4,42797137,4,6,4,4,0,5,277276393,17,4,
  5,97,4,4,0,499,794921,0,12,18,6476641,4,0,43,6,0,41,4,901441,0,4,2,6,6,4,0,17,4,0,4,8,5,4,89,4,5,6,
  4,4,0,487327609,2,4,0,1,6,5,4,0,2,449,4,0,4,5,5,4,19,5,8,0,166849,4,0,6,0,17,0,5,4,31,6,4,4,4,0,4,2,
  14897,0,152239,4,4721,4,0,4,41,0,8,4,4,5,0,2,4,17,7,0,89,0,0,4,6,0,43,6,1289,4,0,283,4,4,41,19,233,
  0,5,8,5,0,4,6,5,0,0,4,5,0,0,37097,5,5,0,2,7,0,661,0,5,0,0,61,0,0,0,0] (by decide +kernel)

end Cert234361

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234361.main) := by
  intro h
  obtain ⟨k, a, b, hk0, hkn, ha, hb, hp⟩ := h 27135 (by norm_num)
  exact Cert234361.c111.ok k hk0 hkn (by simp) a b ha hb hp
