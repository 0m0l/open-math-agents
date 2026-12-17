import OMAReductions.R_Erdos930_erdos_930_R2
import Mathlib

-- Credit: @TheBeems
/-!
# Geometry of the prime-multiple counts for odd power exponents

The merged reduction by @Pixelstorm44 tests the large primes by counting
multiples in the intervals. Here a prime above the square root of the last
endpoint that occurs at all has at least `q` distinct multiples in the
union. Consequently `p*q` is at most the last endpoint. For `q > r`, one
interval has two multiples and the total width is at least `p*(q-r)`.
Thus primes above the square-root cutoff and either width bound cannot
divide any occupied integer in that branch.

The prime two already supplies the requested witness unless the binary
digit-sum difference passes its divisibility test. If it passes, the
same disjoint-interval argument, applied to the monotone factorial
valuation, also bounds `q` by the last endpoint minus its binary digit sum.
-/

namespace OMA.R_Erdos930_erdos_930_R2_H2_R1

open Finset
open scoped BigOperators

private def maxEndpoint {r : ℕ} (b : Fin r → ℕ) : ℕ := univ.sup b

private def widthSum {r : ℕ} (a b : Fin r → ℕ) : ℕ := ∑ i, (b i - a i)

private def quotientTotal {r : ℕ} (p : ℕ) (a b : Fin r → ℕ) : ℕ :=
  ∑ i, (b i / p - (a i - 1) / p)

private def digitTotal {r : ℕ} (p : ℕ) (a b : Fin r → ℕ) : ℕ :=
  ∑ i, ((b i - (p.digits (b i)).sum) - ((a i - 1) - (p.digits (a i - 1)).sum))

private theorem le_last {r : ℕ} (b : Fin r → ℕ) (i : Fin r) :
    b i ≤ maxEndpoint b := Finset.le_sup (f := b) (Finset.mem_univ i)

private theorem sum_endpoint_increments {r : ℕ} {a b : Fin r → ℕ} (f : ℕ → ℕ)
    (hf : Monotone f) (hord : ∀ i j, i < j → b i < a j) :
    (∑ i, (f (b i) - f (a i - 1))) ≤ f (maxEndpoint b) := by
  classical
  let S : Fin r → Finset ℕ := fun i => Ioc (f (a i - 1)) (f (b i))
  have hpair : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hxi' := Finset.mem_Ioc.mp (show x ∈ Ioc (f (a i - 1)) (f (b i)) from hxi)
    have hxj' := Finset.mem_Ioc.mp (show x ∈ Ioc (f (a j - 1)) (f (b j)) from hxj)
    rcases lt_or_gt_of_ne hij with h | h
    · have hle := hf (show b i ≤ a j - 1 by have := hord i j h; omega)
      exact (not_lt_of_ge (hxi'.2.trans hle)) hxj'.1
    · have hle := hf (show b j ≤ a i - 1 by have := hord j i h; omega)
      exact (not_lt_of_ge (hxj'.2.trans hle)) hxi'.1
  have hsub : univ.biUnion S ⊆ Ioc 0 (f (maxEndpoint b)) := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (show x ∈ Ioc (f (a i - 1)) (f (b i)) from hi)
    exact Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hlo, hhi.trans (hf (le_last b i))⟩
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_biUnion hpair, Nat.card_Ioc, S] using hcard

private theorem quotient_positive {r p : ℕ} {a b : Fin r → ℕ}
    {i : Fin r} {m : ℕ} (hm : m ∈ Icc (a i) (b i)) (ha : 0 < a i) (hd : p ∣ m) :
    0 < quotientTotal p a b := by
  obtain ⟨hmA, hmB⟩ := Finset.mem_Icc.mp hm
  have hmE := Nat.div_mul_cancel hd
  have hmL : (a i - 1) / p < m / p := by
    by_contra h
    have hle := Nat.mul_le_mul_right p (le_of_not_gt h)
    have hbound := Nat.div_mul_le_self (a i - 1) p
    rw [hmE] at hle
    omega
  have hpos : 0 < b i / p - (a i - 1) / p :=
    Nat.sub_pos_of_lt (hmL.trans_le (Nat.div_le_div_right hmB))
  exact hpos.trans_le (Finset.single_le_sum (f := fun j : Fin r => b j / p - (a j - 1) / p)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem scaled_quotient_le_width {a b p : ℕ} (hp : 0 < p) (ha : 0 < a) :
    (b / p - (a - 1) / p) * p ≤ (b - a) + p := by
  rw [Nat.sub_mul]
  have hb := Nat.div_mul_le_self b p
  have hdiv : (a - 1) % p + ((a - 1) / p) * p = a - 1 := by
    simpa [Nat.mul_comm] using Nat.mod_add_div (a - 1) p
  have hmod := Nat.mod_lt (a - 1) hp
  omega

private theorem large_prime_bounds {r q : ℕ} {a b : Fin r → ℕ} (ha : ∀ i, 0 < a i)
    (hord : ∀ i j, i < j → b i < a j)
    (hdiv : ∀ p : ℕ, p.Prime → (∀ i, b i < p ^ 2) → q ∣ quotientTotal p a b)
    {p : ℕ} (hp : p.Prime) (hcut : ∀ i, b i < p ^ 2)
    {i : Fin r} {m : ℕ} (hm : m ∈ Icc (a i) (b i)) (hpm : p ∣ m) :
    p*q ≤ maxEndpoint b ∧ (r < q → (∃ j, p ≤ b j - a j) ∧ p*(q-r) ≤ widthSum a b) := by
  have hqC := Nat.le_of_dvd (quotient_positive hm (ha i) hpm) (hdiv p hp hcut)
  constructor
  · have htot : quotientTotal p a b ≤ maxEndpoint b / p :=
      sum_endpoint_increments (fun n => n / p) (fun _ _ h => Nat.div_le_div_right h) hord
    calc
      p*q = q*p := mul_comm _ _
      _ ≤ (maxEndpoint b / p)*p := Nat.mul_le_mul_right _ (hqC.trans htot)
      _ ≤ maxEndpoint b := Nat.div_mul_le_self _ _
  · intro hqr
    constructor
    · by_contra h
      have hsmall (j : Fin r) : b j / p - (a j - 1) / p ≤ 1 := by
        have hw : b j - a j < p := lt_of_not_ge (fun hh => h ⟨j, hh⟩)
        have hle := scaled_quotient_le_width (b := b j) hp.pos (ha j)
        by_contra hn
        have hmul := Nat.mul_le_mul_right p (show 2 ≤ b j / p - (a j - 1) / p by omega)
        omega
      have ht : quotientTotal p a b ≤ r := calc
        _ ≤ ∑ _j : Fin r, 1 := Finset.sum_le_sum fun j _ => hsmall j
        _ = r := by simp
      exact (not_lt_of_ge (hqC.trans ht)) hqr
    · have hT : quotientTotal p a b * p ≤ widthSum a b + r*p := calc
        _ = ∑ j : Fin r, (b j/p - (a j-1)/p) * p := Finset.sum_mul ..
        _ ≤ ∑ j : Fin r, (b j-a j+p) := Finset.sum_le_sum fun j _ =>
          scaled_quotient_le_width hp.pos (ha j)
        _ = _ := by
          have hconst : (∑ _j : Fin r, p) = r*p := by
            simpa using (Finset.sum_const_nat (s := (univ : Finset (Fin r)))
              (m := p) (f := fun _ => p) (fun _ _ => rfl))
          simp [Finset.sum_add_distrib, hconst, widthSum]
      have hqp : q*p ≤ widthSum a b + r*p := (Nat.mul_le_mul_right p hqC).trans hT
      have hsplit : q*p = (q-r)*p + r*p := by rw [← Nat.add_mul, Nat.sub_add_cancel hqr.le]
      rw [hsplit] at hqp
      rw [mul_comm p]
      exact Nat.le_of_add_le_add_right hqp

private theorem binary_value (n : ℕ) : n - (Nat.digits 2 n).sum = n.factorial.factorization 2 := by
  simpa using (Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two).symm

private theorem binary_upper {r : ℕ} {a b : Fin r → ℕ}
    (hord : ∀ i j, i < j → b i < a j) :
    digitTotal 2 a b ≤ maxEndpoint b - (Nat.digits 2 (maxEndpoint b)).sum := by
  apply sum_endpoint_increments (fun n => n - (Nat.digits 2 n).sum)
  · intro x y hxy
    simp only [binary_value]
    exact ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero x) (Nat.factorial_ne_zero y)).mpr
      (Nat.factorial_dvd_factorial hxy)) 2
  · exact hord

private theorem binary_block_positive {a b : ℕ} (ha : 0 < a) (hlen : a + 1 ≤ b) :
    0 < b - (Nat.digits 2 b).sum - ((a - 1) - (Nat.digits 2 (a - 1)).sum) := by
  let m := a + a % 2
  have hm : m ∈ Icc a b := by
    refine Finset.mem_Icc.mpr ⟨by dsimp [m]; omega, ?_⟩
    dsimp [m]
    omega
  have hd : 2 ∣ m := by dsimp [m]; omega
  have hfact : (a - 1).factorial * (∏ x ∈ Icc a b, x) = b.factorial := by
    have hh := Finset.prod_Ico_consecutive (fun x : ℕ => x) (show 1 ≤ a by omega)
      (show a ≤ b + 1 by omega)
    rw [← Finset.prod_Ico_id_eq_factorial, show a-1+1 = a by omega,
      ← Finset.prod_Ico_id_eq_factorial]
    simpa [Finset.Ico_add_one_right_eq_Icc] using hh
  have hne (x : ℕ) (hx : x ∈ Icc a b) : x ≠ 0 := (ha.trans_le (Finset.mem_Icc.mp hx).1).ne'
  have hval : 0 < (∏ x ∈ Icc a b, x).factorization 2 := by
    exact Nat.prime_two.factorization_pos_of_dvd (Finset.prod_ne_zero_iff.mpr hne)
      (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x) hm))
  simp only [binary_value]
  rw [← hfact, Nat.factorization_mul (Nat.factorial_ne_zero _) (Finset.prod_ne_zero_iff.mpr hne),
    Finsupp.add_apply]
  omega

private theorem binary_positive {r : ℕ} {a b : Fin r → ℕ} (i : Fin r)
    (ha : 0 < a i) (hlen : a i + 1 ≤ b i) : 0 < digitTotal 2 a b :=
  (binary_block_positive ha hlen).trans_le (Finset.single_le_sum
    (f := fun j : Fin r => (b j - (Nat.digits 2 (b j)).sum) -
      ((a j - 1) - (Nat.digits 2 (a j - 1)).sum))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private def survivingLargePrimes {r : ℕ} (q : ℕ) (a b : Fin r → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (∀ i, b i < p^2) → ∀ i m, m ∈ Icc (a i) (b i) → p ∣ m →
    p*q ≤ maxEndpoint b

private def survivingWidths {r : ℕ} (q : ℕ) (a b : Fin r → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (∀ i, b i < p^2) → ∀ i m, m ∈ Icc (a i) (b i) → p ∣ m →
    (∃ j, p ≤ b j - a j) ∧ p*(q-r) ≤ widthSum a b

/-- Odd prime exponents no larger than the number of intervals, after passing
the binary and large-prime tests and the endpoint bound on occupied multiples. -/
def H1 : Prop :=
  ∀ r > 0, ∃ k : ℕ, ∀ q : ℕ, q.Prime → 2 < q → q ≤ r →
    ∀ a b : Fin r → ℕ, (∀ i, 0 < a i ∧ a i+k ≤ b i+1) →
    (∀ i j, i < j → b i < a j) →
    (∀ p : ℕ, p.Prime → (∀ i, b i < p^2) → q ∣ quotientTotal p a b) →
    q ∣ digitTotal 2 a b → q ≤ maxEndpoint b - (Nat.digits 2 (maxEndpoint b)).sum →
    survivingLargePrimes q a b →
    ∃ p : ℕ, p.Prime ∧ (∃ i, p^2 ≤ b i) ∧ ¬(q*(p-1) ∣ digitTotal p a b)

/-- For exponents larger than the number of intervals, any large prime with an
occupied multiple must also pass the individual and total width tests. -/
def H2 : Prop :=
  ∀ r > 0, ∃ k : ℕ, ∀ q : ℕ, q.Prime → 2 < q → r < q →
    ∀ a b : Fin r → ℕ, (∀ i, 0 < a i ∧ a i+k ≤ b i+1) →
    (∀ i j, i < j → b i < a j) →
    (∀ p : ℕ, p.Prime → (∀ i, b i < p^2) → q ∣ quotientTotal p a b) →
    q ∣ digitTotal 2 a b → q ≤ maxEndpoint b - (Nat.digits 2 (maxEndpoint b)).sum →
    survivingLargePrimes q a b → survivingWidths q a b →
    ∃ p : ℕ, p.Prime ∧ (∃ i, p^2 ≤ b i) ∧ ¬(q*(p-1) ∣ digitTotal p a b)

theorem main : H1 → H2 → OMA.R_Erdos930_erdos_930_R2.H2 := by
  intro h1 h2 r hr
  obtain ⟨k₁, hk₁⟩ := h1 r hr
  obtain ⟨k₂, hk₂⟩ := h2 r hr
  let K := max 4 (max k₁ k₂)
  refine ⟨K, ?_⟩
  intro q hq hq2 a b hlen hord hdiv
  change ∃ p : ℕ, p.Prime ∧ (∃ i, p^2 ≤ b i) ∧ ¬(q*(p-1) ∣ digitTotal p a b)
  have hl (k : ℕ) (hk : k ≤ K) (i : Fin r) : 0 < a i ∧ a i+k ≤ b i+1 :=
    ⟨(hlen i).1, (Nat.add_le_add_left hk _).trans (hlen i).2⟩
  let i₀ : Fin r := ⟨0, hr⟩
  obtain ⟨ha₀, hlen₀⟩ := hl 4 (le_max_left 4 _) i₀
  by_cases hb : q ∣ digitTotal 2 a b
  · have hcap := (Nat.le_of_dvd (binary_positive i₀ ha₀ (by omega)) hb).trans (binary_upper hord)
    have hg : survivingLargePrimes q a b := by
      intro p hp hcut i m hm hpm
      exact (large_prime_bounds (fun j => (hlen j).1) hord hdiv hp hcut hm hpm).1
    by_cases hqr : q ≤ r
    · exact hk₁ q hq hq2 hqr a b (hl k₁ ((le_max_left k₁ k₂).trans (le_max_right 4 _)))
        hord hdiv hb hcap hg
    · have hqr' := lt_of_not_ge hqr
      have hw : survivingWidths q a b := by
        intro p hp hcut i m hm hpm
        exact (large_prime_bounds (fun j => (hlen j).1) hord hdiv hp hcut hm hpm).2 hqr'
      exact hk₂ q hq hq2 hqr' a b (hl k₂ ((le_max_right k₁ k₂).trans (le_max_right 4 _)))
        hord hdiv hb hcap hg hw
  · exact ⟨2, Nat.prime_two, ⟨i₀, by omega⟩, by simpa using hb⟩

end OMA.R_Erdos930_erdos_930_R2_H2_R1
