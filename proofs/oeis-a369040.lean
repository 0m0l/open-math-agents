import OMAStatements.S_oeis_a369040
import Mathlib

/-! Disproof. `i = 3·5·7·11·13·17·19·23·29·31·163·313` and the semiprime
`j = 188504318069161 · 5311544912858221` have the same arithmetic derivative `D` and the same
residue modulo `D`, but `D % i ≠ D % j`. -/

open OMA.S_oeis_a369040

namespace OMA.D369040

/-- The arithmetic derivative of a product of distinct primes. -/
theorem dv (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    deriv (∏ p ∈ s, p) = ∑ p ∈ s, (∏ p ∈ s, p) / p := by
  unfold S_oeis_a369040.deriv
  rw [Nat.primeFactors_prod h]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Nat.factorization_prod fun p hp => (h p hp).ne_zero, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun p hp => by rw [(h p hp).factorization, Finsupp.single_apply]]
  simp [hq]

/-- Lucas test with the prime factors of `p - 1` listed in `L`. -/
theorem luc (p : ℕ) (a : ZMod p) (L : List ℕ) (n : ℕ) (hL : ∀ r ∈ L, r.Prime)
    (hp : p - 1 ∣ L.prod ^ n) (h1 : a ^ (p - 1) = 1)
    (h2 : ∀ r ∈ L, a ^ ((p - 1) / r) ≠ 1) : p.Prime :=
  lucas_primality _ a h1 fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 (hq.prime.dvd_of_dvd_pow (hd.trans hp))
    rw [(Nat.prime_dvd_prime_iff_eq hq (hL r hr)).1 hqr]
    exact h2 r hr

theorem p1 : Nat.Prime 72980831449 :=
  luc _ 13 [2, 3, 7, 19, 37, 293] 3 (by intro r hr; fin_cases hr <;> norm_num) (by decide +kernel)
    (by reduce_mod_char) (by intro r hr; fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide)

theorem p2 : Nat.Prime 188504318069161 :=
  luc _ 7 [2, 3, 5, 331, 1231, 1277, 3019] 3 (by intro r hr; fin_cases hr <;> norm_num)
    (by decide +kernel) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide)

theorem p3 : Nat.Prime 5311544912858221 :=
  luc _ 2 [2, 3, 5, 1213, 72980831449] 2
    (by intro r hr; fin_cases hr <;> first | exact p1 | norm_num) (by decide +kernel)
    (by reduce_mod_char) (by intro r hr; fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide)

theorem di : deriv 5116197822971235 = 5500049230927382 := by
  rw [show 5116197822971235 = ∏ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 163, 313} : Finset ℕ), p
    by decide +kernel, dv _ (by intro p hp; fin_cases hp <;> norm_num)]
  decide +kernel

theorem dj : deriv 1001249151692060138016465422581 = 5500049230927382 := by
  rw [show 1001249151692060138016465422581 =
    ∏ p ∈ ({188504318069161, 5311544912858221} : Finset ℕ), p by decide +kernel,
    dv _ (by intro p hp; fin_cases hp <;> first | exact p2 | exact p3)]
  decide +kernel

end OMA.D369040

open OMA.D369040 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a369040.main) := fun h => by
  have key (i j D : ℕ) (hi : OMA.S_oeis_a369040.deriv i = D)
      (hj : OMA.S_oeis_a369040.deriv j = D) (h1 : 1 < i) (h2 : 1 < j)
      (hm : i % D = j % D) : D % i = D % j := by
    have := (h i j h1.le h2.le (by simp [f, hi, hj, hm, h1.ne', h2.ne'])).2
    unfold g at this
    rwa [hi, hj] at this
  exact absurd (key _ _ _ di dj (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
