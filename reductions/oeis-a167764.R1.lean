import OMAStatements.S_oeis_a167764

-- Reduction oeis-a167764.R1 of A167764: a(n) is the index k of k-th prime prime(k) in the smallest concatenation "2 3 ... prime(k)" where prime(n+1) is a factor.
-- Credit: @goncalomsdias
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch. Let p = prime(n+1), an odd prime. If p = 5, then 5 ∣ 235 (H2). Otherwise 10 is a unit
-- mod p, and on the block of primes with exactly d digits, where φ(p) ∣ d, appending a prime q
-- maps the concatenation C to C·10^d + q ≡ C + q (mod p). H1 (strings of consecutive congruent
-- primes, localised to [N, 4N]) gives p + 1 consecutive primes, all ≡ 1 (mod p), inside
-- [2·10^(d-1), 8·10^(d-1)] for some large such d. Along them C runs through p consecutive
-- residues, so one of these concatenations is ≡ 0 (mod p).
--   H1: Shiu (2000), "Strings of congruent primes", J. London Math. Soc. 61; with bounded gaps
--       and in every range [N, 4N] by Banks, Freiberg and Turnage-Butterbaugh (2015),
--       "Consecutive primes in tuples", Acta Arith. 167, Thm 1, whose proof runs Maynard's sieve
--       (Maynard 2016, "Dense clusters of primes in subsets", Thm 3.1: a positive count of good
--       n in [N, 2N) for every large N) on a tuple whose gaps are covered by fixed small primes.
--       The localisation to [N, 4N] is therefore part of the known theorem.
--   H2: the finite computation 235 = 5 · 47.

namespace OMA.R_oeis_a167764_R1

/-- Shiu / Banks–Freiberg–Turnage-Butterbaugh, localised: for every modulus `D` and length `m`,
every large range `[N, 4N]` contains `m + 1` consecutive primes all `≡ 1 (mod D)`. -/
def H1 : Prop :=
  ∀ D m : ℕ, 1 ≤ D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ s : ℕ,
    N ≤ Nat.nth Nat.Prime s ∧ Nat.nth Nat.Prime (s + m) ≤ 4 * N ∧
      ∀ j : ℕ, j ≤ m → Nat.nth Nat.Prime (s + j) ≡ 1 [MOD D]

/-- The case `prime(3) = 5`: the concatenation `235` is divisible by `5`. -/
def H2 : Prop := 5 ∣ OMA.S_oeis_a167764.primeConcat 3

theorem flatMap_val {k : ℕ} (l : List (Fin k)) :
    l.flatMap (fun a : Fin k => ([a.val] : List ℕ)) = l.map Fin.val := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

open OMA.S_oeis_a167764 in
theorem primeConcat_succ (k : ℕ) :
    primeConcat (k + 1) = concat (primeConcat k) (Nat.nth Nat.Prime k) := by
  have h : ∀ k, primeConcat k =
      (List.range k).foldl (fun acc i => concat acc (prime (i + 1))) 0 := by
    intro k
    unfold primeConcat
    congr 1
    exact (flatMap_val (List.finRange k)).trans List.map_coe_finRange_eq_range
  rw [h, h, List.range_succ, List.foldl_append]
  simp [OMA.S_oeis_a167764.prime]

open OMA.S_oeis_a167764 in
theorem concat_eq (a b : ℕ) : concat a b = a * 10 ^ (Nat.digits 10 b).length + b := by
  unfold concat
  rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits]
  ring

theorem length_digits_of_bounds {q d : ℕ} (hd : 1 ≤ d) (h1 : 10 ^ (d - 1) ≤ q)
    (h2 : q < 10 ^ d) : (Nat.digits 10 q).length = d := by
  have hq : q ≠ 0 := by
    have := Nat.one_le_pow (d - 1) 10 (by norm_num); omega
  rw [Nat.length_digits 10 q (by norm_num) hq,
    Nat.log_eq_of_pow_le_of_lt_pow h1 (by rwa [Nat.sub_add_cancel hd])]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167764.main := by
  intro h1 h2 n hn
  have hprime : OMA.S_oeis_a167764.prime (n + 1) = Nat.nth Nat.Prime n := by
    simp [OMA.S_oeis_a167764.prime]
  rw [hprime]
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  set p := Nat.nth Nat.Prime n with hpdef
  have hp : p.Prime := Nat.prime_nth_prime n
  have hp3 : 3 ≤ p := by
    have : Nat.nth Nat.Prime 1 ≤ p := hmono.monotone hn
    rwa [Nat.nth_prime_one_eq_three] at this
  by_cases h5 : p = 5
  · exact ⟨3, by norm_num, h5 ▸ h2⟩
  have hcop : Nat.Coprime 10 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hle : p ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd
    revert hdvd hp h5
    interval_cases p <;> norm_num
  set φ := Nat.totient p
  have hφ : 1 ≤ φ := Nat.totient_pos.mpr (by omega)
  obtain ⟨N₀, hN₀⟩ := h1 p p (by omega)
  set d := (N₀ + 1) * φ with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hdN : N₀ ≤ 10 ^ (d - 1) := by
    have h : d - 1 < 10 ^ (d - 1) := Nat.lt_pow_self (by norm_num)
    have : N₀ + 1 ≤ d := Nat.le_mul_of_pos_right _ hφ
    omega
  obtain ⟨s, hs1, hs2, hs3⟩ := hN₀ (2 * 10 ^ (d - 1)) (by omega)
  have hpow : 10 ^ d = 10 * 10 ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd1]
  have h10 : 10 ^ d ≡ 1 [MOD p] := by
    have := (Nat.ModEq.pow_totient hcop).pow (N₀ + 1)
    rwa [← pow_mul, one_pow, mul_comm] at this
  have hpos : 1 ≤ 10 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hlen : ∀ j, j ≤ p → (Nat.digits 10 (Nat.nth Nat.Prime (s + j))).length = d := by
    intro j hj
    apply length_digits_of_bounds hd1
    · have : Nat.nth Nat.Prime s ≤ Nat.nth Nat.Prime (s + j) := hmono.monotone (by omega)
      omega
    · have : Nat.nth Nat.Prime (s + j) ≤ Nat.nth Nat.Prime (s + p) := hmono.monotone (by omega)
      omega
  have hstep : ∀ j, j ≤ p →
      OMA.S_oeis_a167764.primeConcat (s + j) ≡ OMA.S_oeis_a167764.primeConcat s + j [MOD p] := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [show s + (j + 1) = (s + j) + 1 by omega, primeConcat_succ, concat_eq,
        hlen j (by omega)]
      have e1 := (ih (by omega)).mul_right (10 ^ d)
      have e2 := h10.mul_left (OMA.S_oeis_a167764.primeConcat s + j)
      have e3 := hs3 j (by omega)
      calc OMA.S_oeis_a167764.primeConcat (s + j) * 10 ^ d + Nat.nth Nat.Prime (s + j)
          ≡ (OMA.S_oeis_a167764.primeConcat s + j) * 1 + 1 [MOD p] := (e1.trans e2).add e3
        _ = OMA.S_oeis_a167764.primeConcat s + (j + 1) := by ring
  set C := OMA.S_oeis_a167764.primeConcat s
  have hr : C % p < p := Nat.mod_lt _ (by omega)
  refine ⟨s + (p - C % p), by omega, ?_⟩
  have key := hstep (p - C % p) (by omega)
  rw [← Nat.modEq_zero_iff_dvd]
  refine key.trans ?_
  rw [Nat.modEq_zero_iff_dvd]
  have hdm := Nat.div_add_mod C p
  refine ⟨C / p + 1, ?_⟩
  generalize C / p = q at hdm
  generalize C % p = r at hdm hr
  rw [Nat.mul_succ]
  omega

end OMA.R_oeis_a167764_R1
