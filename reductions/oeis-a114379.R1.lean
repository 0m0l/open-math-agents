import OMAStatements.S_oeis_a114379
import Mathlib

-- Reduction oeis-a114379.R1 of A114379: Sums of p-th to the q-th prime where p and q are twin primes.
-- Credit: @hafidh561

/-!
# A114379 via the Selberg twin-tuple moments

A114379 claims that `prime p + prime (p + 1) + prime (p + 2)`, taken over the twin primes
`p, p + 2`, assumes infinitely many values. The map `p ↦ prime p + prime (p+1) + prime (p+2)` is
strictly increasing, so it is injective: the sequence is infinite exactly when there are infinitely
many twin primes. The reduction below splits that single open input into the two standard
Goldston–Pintz–Yıldırım / Selberg sieve hypotheses for the shift pair `{0, 2}`, copied verbatim
(with credit) from the merged reduction `TwinPrimes.twin_primes.R1` by @bluesky314:

* `H1` (Unconditional twin-tuple Selberg second moment): the Hardy–Littlewood twin-prime singular
  series `S2` is strictly positive and governs the dyadic second moment `∑_{n ∈ (N, 2N]} w_N(n)`.
* `H2` (Parity-breaking prime-weighted twin moment): the prime-weighted dyadic moment exceeds the
  single-prime barrier infinitely often.

`twin_prime_infinite` derives the infinitude of the twin primes from `H1` and `H2`, and `main`
transfers it to the A114379 sum set through the strictly increasing index map.
-/

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_oeis_a114379_R1

/-- Unconditional Selberg divisor-sieve second moment for `{0, 2}` with positive Hardy–Littlewood
twin-prime constant `S2`. -/
def H1 : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 / 4 → ∀ l : ℕ, 0 < l →
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let S : Finset ℕ := {0, 2}
  let w (N n : ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  0 < S2 ∧ Tendsto (fun N => (∑ n ∈ Ioc N (2 * N), w N n) / C N) atTop (𝓝 S2)

/-- Parity-breaking prime-weighted `{0, 2}` Selberg moment lower bound exceeding the single-prime
threshold `S2`. -/
def H2 : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l : ℕ, 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let S : Finset ℕ := {0, 2}
  let w (N n : ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  ∃ᶠ N : ℕ in atTop,
    (S2 + δ) * C N * log (N : ℝ) ≤
      ∑ n ∈ Ioc N (2 * N),
        ((if n.Prime then log (n : ℝ) else 0) +
         (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * w N n

lemma log_three_mul_ratio :
    Tendsto (fun N : ℕ => log (3 * (N : ℝ)) / log (N : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ => log 3 / log (N : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := log 3)).mul (tendsto_inv_atTop_zero.comp hlog)
  apply (by simpa using tendsto_const_nhds.add hs :
    Tendsto (fun N : ℕ => 1 + log 3 / log (N : ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  rw [Real.log_mul (by norm_num) (by positivity), add_div, div_self (Real.log_pos hN').ne']
  ring

lemma twin_prime_infinite :
    H1 → H2 → {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  classical
  intro hmass hprime
  obtain ⟨r, hr0, hr4, l, hl, δ, hδ, hfreq⟩ := hprime
  obtain ⟨hS2_pos, hA_lim⟩ := hmass r hr0 hr4 l hl
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let S : Finset ℕ := {0, 2}
  let w (N n : ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  let A (N : ℕ) : ℝ := ∑ n ∈ Ioc N (2 * N), w N n
  let θ0 (m : ℕ) : ℝ := if m.Prime then log (m : ℝ) else 0
  let B (N : ℕ) : ℝ := ∑ n ∈ Ioc N (2 * N), (θ0 n + θ0 (n + 2)) * w N n
  have hprod : Tendsto (fun N : ℕ => (A N / C N) * (log (3 * (N : ℝ)) / log (N : ℝ)))
      atTop (𝓝 S2) := by
    simpa only [mul_one] using hA_lim.mul log_three_mul_ratio
  have hev_upper : ∀ᶠ N : ℕ in atTop,
      (A N / C N) * (log (3 * (N : ℝ)) / log (N : ℝ)) < S2 + δ :=
    hprod.eventually (Iio_mem_nhds (by linarith))
  rw [Set.infinite_iff_exists_gt]
  intro M
  have hev_M : ∀ᶠ N : ℕ in atTop, max M 2 ≤ N := eventually_ge_atTop (max M 2)
  obtain ⟨N, hfreqN, hltN, hMN⟩ := (hfreq.and_eventually (hev_upper.and hev_M)).exists
  have hN2 : 2 ≤ N := (le_max_right M 2).trans hMN
  have hMN' : M ≤ N := (le_max_left M 2).trans hMN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < log (N : ℝ) := Real.log_pos hN1
  have hR1 : 1 < R N := Real.one_lt_rpow hN1 hr0
  have hlogR : 0 < log (R N) := Real.log_pos hR1
  have hch : 0 < Nat.choose (2 * l) l := Nat.choose_pos (by omega)
  have hC_pos : 0 < C N := by dsimp only [C]; positivity
  have hnorm_pos : 0 < C N * log (N : ℝ) := mul_pos hC_pos hlogN
  have hA_bound : log (3 * (N : ℝ)) * A N < (S2 + δ) * C N * log (N : ℝ) := by
    have hdiv : (log (3 * (N : ℝ)) * A N) / (C N * log (N : ℝ)) < S2 + δ := by
      have heq : (log (3 * (N : ℝ)) * A N) / (C N * log (N : ℝ)) =
          (A N / C N) * (log (3 * (N : ℝ)) / log (N : ℝ)) := by
        rw [div_mul_div_comm, mul_comm (A N)]
      rwa [heq]
    have hmul := (div_lt_iff₀ hnorm_pos).mp hdiv
    linarith
  have hB_gt : log (3 * (N : ℝ)) * A N < B N := hA_bound.trans_le hfreqN
  have hdiff_pos : 0 < ∑ n ∈ Ioc N (2 * N), ((θ0 n + θ0 (n + 2)) - log (3 * (N : ℝ))) * w N n := by
    have hid : B N - log (3 * (N : ℝ)) * A N =
        ∑ n ∈ Ioc N (2 * N), ((θ0 n + θ0 (n + 2)) - log (3 * (N : ℝ))) * w N n := by
      dsimp only [A, B]
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      ring
    linarith
  obtain ⟨n, hn, hterm_pos⟩ := exists_lt_of_sum_lt (s := Ioc N (2 * N)) (f := fun _ => (0 : ℝ))
    (by simpa only [sum_const_zero] using hdiff_pos)
  have hn_gt_N : N < n := (mem_Ioc.mp hn).1
  have hn_le_2N : n ≤ 2 * N := (mem_Ioc.mp hn).2
  have hw_nn : 0 ≤ w N n := by dsimp only [w]; positivity
  have hθ_gt : log (3 * (N : ℝ)) < θ0 n + θ0 (n + 2) := by
    by_contra! hle
    have hnp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hw_nn
    exact (not_lt_of_ge hnp) hterm_pos
  have hθ_le_n : θ0 n ≤ log (3 * (N : ℝ)) := by
    dsimp only [θ0]
    split_ifs with hp
    · apply Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
      exact_mod_cast (show n ≤ 3 * N by omega)
    · exact Real.log_nonneg (by linarith)
  have hθ_le_n2 : θ0 (n + 2) ≤ log (3 * (N : ℝ)) := by
    dsimp only [θ0]
    split_ifs with hp
    · apply Real.log_le_log (by exact_mod_cast (show 0 < n + 2 by omega))
      exact_mod_cast (show n + 2 ≤ 3 * N by omega)
    · exact Real.log_nonneg (by linarith)
  have hn_prime : n.Prime := by
    by_contra hnp
    have h0 : θ0 n = 0 := if_neg hnp
    linarith
  have hn2_prime : (n + 2).Prime := by
    by_contra hnp
    have h0 : θ0 (n + 2) = 0 := if_neg hnp
    linarith
  exact ⟨n, ⟨hn_prime, hn2_prime⟩, lt_of_le_of_lt hMN' hn_gt_N⟩

/-- The `n`-th prime is strictly increasing in the index for `n ≥ 1`. -/
lemma prime_strict {a b : ℕ} (ha : 1 ≤ a) (h : a < b) :
    OMA.S_oeis_a114379.prime a < OMA.S_oeis_a114379.prime b := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : a - 1 < b - 1 := by omega
  simpa [OMA.S_oeis_a114379.prime] using hmono hlt

lemma prime_mono {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) :
    OMA.S_oeis_a114379.prime a ≤ OMA.S_oeis_a114379.prime b := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact (prime_strict ha hlt).le
  · exact le_rfl

/-- `p ↦ prime p + prime (p+1) + prime (p+2)` is injective on the twin primes. -/
lemma sum_injOn : Set.InjOn
    (fun p : ℕ => OMA.S_oeis_a114379.prime p + OMA.S_oeis_a114379.prime (p + 1) +
      OMA.S_oeis_a114379.prime (p + 2))
    {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
  intro a ha b hb hab
  have hab' : OMA.S_oeis_a114379.prime a + OMA.S_oeis_a114379.prime (a + 1) +
      OMA.S_oeis_a114379.prime (a + 2) =
      OMA.S_oeis_a114379.prime b + OMA.S_oeis_a114379.prime (b + 1) +
        OMA.S_oeis_a114379.prime (b + 2) := hab
  have ha1 : 1 ≤ a := by have := ha.1.two_le; omega
  have hb1 : 1 ≤ b := by have := hb.1.two_le; omega
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h1 := prime_strict ha1 hlt
    have h2 := prime_mono (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b + 1)
    have h3 := prime_mono (by omega : 1 ≤ a + 2) (by omega : a + 2 ≤ b + 2)
    omega
  · exact heq
  · have h1 := prime_strict hb1 hgt
    have h2 := prime_mono (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ a + 1)
    have h3 := prime_mono (by omega : 1 ≤ b + 2) (by omega : b + 2 ≤ a + 2)
    omega

/-- The set of A114379 is the image of the twin primes under the sum map. -/
lemma sum_image :
    (fun p : ℕ => OMA.S_oeis_a114379.prime p + OMA.S_oeis_a114379.prime (p + 1) +
      OMA.S_oeis_a114379.prime (p + 2)) '' {p : ℕ | p.Prime ∧ (p + 2).Prime}
      = {s : ℕ | ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧
        s = OMA.S_oeis_a114379.prime p + OMA.S_oeis_a114379.prime (p + 1) +
          OMA.S_oeis_a114379.prime (p + 2)} := by
  ext s
  constructor
  · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
    exact ⟨p, hp, hp2, rfl⟩
  · rintro ⟨p, hp, hp2, rfl⟩
    exact ⟨p, ⟨hp, hp2⟩, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114379.main := by
  intro h1 h2
  have hA : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := twin_prime_infinite h1 h2
  have hS := hA.image sum_injOn
  rwa [sum_image] at hS

end OMA.R_oeis_a114379_R1
