import OMAReductions.R_oeis_a054906_R2

/-!
# Every odd prime occurs infinitely often as the common least start

Credit: @rongou

For a prime p and a positive gap divisible by the factorial of p-1, every
positive x below p divides the gap. Both the proper-divisor sum and the
cototient strictly grow from x to x plus that gap. Dirichlet's theorem
provides arbitrarily large primes q congruent to p modulo the factorial.
Taking n=(q-p)/2 proves the infinite-fiber statement for every odd prime p.
-/

namespace OMA.FirstGapFactorial

open OMA.S_oeis_a054906 OMA.R_oeis_a054906_R2

/-- The divisibility of the gap excludes all smaller starts, for all three
definitions at once. -/
theorem factorial_common {p n : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hq : (p + 2 * n).Prime) (hd : (p - 1).factorial ∣ 2 * n) :
    aSigma n = p ∧ aPhi n = p ∧ aPrime n = p := by
  obtain ⟨hs, hf⟩ := prime_pair_values hp hq
  have hdiv (x : ℕ) (hx : 0 < x) (hxp : x < p) : x ∣ x + 2 * n := by
    have hxg := (Nat.dvd_factorial hx (show x ≤ p - 1 by omega)).trans hd
    exact dvd_add dvd_rfl hxg
  have hls : IsLeast {x : ℕ | 0 < x ∧ ArithmeticFunction.sigma 1 (x + 2 * n) =
      ArithmeticFunction.sigma 1 x + 2 * n} p := by
    refine ⟨⟨hp.pos, hs⟩, ?_⟩
    intro x hx
    obtain ⟨hx, he⟩ := hx
    by_contra! hh
    have hz := aliquot_strict hx (show x < x + 2*n by omega) (hdiv x hx hh)
    rw [sigma_eq_sum_add, sigma_eq_sum_add] at he
    omega
  have hlf : IsLeast {x : ℕ | 0 < x ∧ (x + 2 * n).totient = x.totient + 2 * n} p := by
    refine ⟨⟨hp.pos, hf⟩, ?_⟩
    intro x hx
    obtain ⟨hx, he⟩ := hx
    by_contra! hh
    have hz := cototient_strict hx (show x < x + 2*n by omega) (hdiv x hx hh)
    omega
  have hlp : IsLeast {q : ℕ | q.Prime ∧ (q + 2 * n).Prime} p := by
    refine ⟨⟨hp, hq⟩, ?_⟩
    intro q hq
    exact hls.2 ⟨hq.1.pos, (prime_pair_values hq.1 hq.2).1⟩
  exact ⟨hls.csInf_eq, hlf.csInf_eq, hlp.csInf_eq⟩

/-- Every odd prime occurs infinitely often as the same least value in all
three OEIS definitions. -/
theorem infinitely_often_common {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Set.Infinite {n : ℕ | 0 < n ∧ aSigma n = p ∧ aPhi n = p ∧ aPrime n = p} := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  have hpc := hp.coprime_factorial_of_lt (Nat.sub_lt hp.pos (by decide : 0 < 1))
  obtain ⟨q, hqgt, hq, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * b + p + 2)
    (Nat.factorial_ne_zero (p - 1)) hpc
  have hqodd : Odd q := hq.odd_iff.mpr (by omega)
  let n := (q - p) / 2
  have heq : p + 2 * n = q := by
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨j, hj⟩ := hqodd
    dsimp [n]; omega
  have hn : b < n := by omega
  have hdiv : (p - 1).factorial ∣ 2 * n := by simpa only [show q - p = 2 * n by omega] using hmod.symm.dvd'
  exact ⟨n, ⟨by omega, factorial_common (by omega) hp (heq ▸ hq) hdiv⟩, hn⟩

end OMA.FirstGapFactorial

theorem OMA.solution : OMA.R_oeis_a054906_R2.H1 := by
  intro n p hn hp hq hd
  exact OMA.FirstGapFactorial.factorial_common hn hp hq hd
