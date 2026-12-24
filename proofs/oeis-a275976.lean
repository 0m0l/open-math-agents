import OMAStatements.S_oeis_a275976

-- Problem: A275976: Decimal expansion of a constant relating to the density of Fibonacci integers.
-- Upstream: statements/oeis-a275976.lean (declaration OMA.S_oeis_a275976.main)
-- Credit: @damred

/-!
# Counting integral quotients of Fibonacci products

Luca, Pomerance and Wagner, *Fibonacci integers*, J. Number Theory 131 (2011),
https://doi.org/10.1016/j.jnt.2010.09.010, obtain the sharp upper error for
a free submonoid but a larger error for the whole group intersected with ℕ.
Here we prove the conjectured upper bound for the full set.

Rather than choose a denominator and count its possible cancellations, encode
the resulting integer N. For each sufficiently large index m use the minimum
of ⌊vₚ(N) / vₚ(Fₘ)⌋ over primes p that first appear at m. The coordinates are
nonnegative and charged to disjoint sets of primes. They determine the element
up to finitely many small prime coordinates: compare two finite presentations
at the largest index with different signed multiplicities. Every valuation
ratio for that index shifts by that same nonzero integer, hence so does the
minimum. See `Code.recover` and `encode`.

The weight of a coordinate is the logarithm of the primitive part of Fₘ.
Fibonacci lifting and Möbius inversion approximate this by φ(m) log α.
For the needed smoothed totient estimate we apply finite differences of
dilations to a geometric series with its pole removed. Cauchy bounds on
shrinking disks control all mixed differences absolutely, allowing an
arbitrarily small power error. The final step optimizes the exponential bound.
-/

open OMA.S_oeis_a275976 Filter Finset
open scoped Topology
noncomputable section
namespace FibDensity

def lgPhi : ℝ := Real.log ((1 + Real.sqrt 5) / 2)

def ranks (m : ℕ) : Finset ℕ := by
  classical
  exact (Nat.fib m).primeFactors.filter (fun p => ∀ j : ℕ, 0 < j → j < m → ¬ p ∣ Nat.fib j)

def wt (m : ℕ) : ℝ :=
  ∑ p ∈ ranks m, (((Nat.fib m).factorization p : ℕ) : ℝ) * Real.log p

theorem lgPhi_pos : 0 < lgPhi := by
  apply Real.log_pos
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

end FibDensity
end

open Finset

noncomputable section
namespace FibDensity
namespace Arith
open scoped Classical

/-- Expand the coefficient of the base Fibonacci value through second order.
The simultaneous expansion at the next index avoids division, including at small exponents. -/
theorem fib_expand (d k : ℕ) (hd : 0 < d) :
    let a := Nat.fib (d - 1)
    let b := Nat.fib d
    ∃ r s : ℕ,
      a ^ 2 * Nat.fib (d * k) =
        b * (k * a ^ (k + 1) + b * (k.choose 2 * a ^ k + b * r)) ∧
      a ^ 2 * Nat.fib (d * k + 1) =
        a ^ (k + 2) + b * (k * a ^ (k + 1) + b * s) := by
  intro a b
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨r, s, h, h'⟩ := ih
    have u : Nat.fib (d * k.succ) = a * Nat.fib (d * k) + b * Nat.fib (d * k + 1) := by
      have e := Nat.fib_add (d - 1) (d * k)
      rw [show d - 1 + d * k + 1 = d * k.succ by rw [Nat.mul_succ]; omega,
        Nat.sub_add_cancel hd] at e
      exact e
    have v : Nat.fib (d * k.succ + 1) = b * Nat.fib (d * k) +
        (a + b) * Nat.fib (d * k + 1) := by
      rw [Nat.mul_succ, Nat.add_comm (d * k), Nat.fib_add, Nat.fib_add_one hd.ne']
    refine ⟨a * r + s, 2 * k * a ^ (k + 1) + b * (k.choose 2 * a ^ k + b * r) +
      (a + b) * s, ?_, ?_⟩
    · rw [u, Nat.mul_add, mul_left_comm _ a, mul_left_comm _ b, h, h',
        Nat.choose_succ_succ k 1, Nat.choose_one_right]
      ring
    · rw [v, Nat.mul_add, mul_left_comm _ b, mul_left_comm _ (a + b), h, h']
      ring

theorem fib_unit {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hb : p ∣ Nat.fib d) :
    ¬p ∣ Nat.fib (d - 1) := by
  intro ha
  have h := Nat.dvd_gcd ha hb
  have c := (Nat.fib_coprime_fib_succ (d - 1)).gcd_eq_one
  rw [Nat.sub_add_cancel hd] at c
  exact hp.not_dvd_one (c ▸ h)

theorem val_mul_unit {x p z : ℕ} (hz : z ≠ 0) (hu : ¬p ∣ x) :
    (x * z).factorization p = z.factorization p := by
  have hx : x ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  rw [Nat.factorization_mul hx hz, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hu,
    zero_add]

theorem val_mul_eq {d p k z : ℕ} (hd : 0 < d) (hp : p.Prime) (hb : p ∣ Nat.fib d)
    (hk : 0 < k) (he : Nat.fib (d - 1) ^ 2 * Nat.fib (d * k) = Nat.fib d * z) :
    (Nat.fib (d * k)).factorization p = (Nat.fib d).factorization p + z.factorization p := by
  have ha := fib_unit hd hp hb
  have hz : z ≠ 0 := by
    intro ez
    rw [ez, mul_zero] at he
    exact (mul_ne_zero (pow_ne_zero _ (show Nat.fib (d - 1) ≠ 0 from
      fun h => ha (h ▸ dvd_zero p))) (Nat.fib_pos.mpr (Nat.mul_pos hd hk)).ne') he
  rw [← val_mul_unit (Nat.fib_pos.mpr (Nat.mul_pos hd hk)).ne'
      (show ¬p ∣ Nat.fib (d - 1) ^ 2 from fun h => ha (hp.dvd_of_dvd_pow h)),
    he, Nat.factorization_mul (Nat.fib_pos.mpr hd).ne' hz, Finsupp.add_apply]

theorem val_fib_coprime {d p k : ℕ} (hd : 0 < d) (hp : p.Prime) (hb : p ∣ Nat.fib d)
    (hu : ¬p ∣ k) :
    (Nat.fib (d * k)).factorization p = (Nat.fib d).factorization p := by
  obtain ⟨r, _, he, _⟩ := fib_expand d k hd
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => hu (h ▸ dvd_zero p)
  rw [val_mul_eq hd hp hb hk he]
  suffices (k * Nat.fib (d - 1) ^ (k + 1) + Nat.fib d *
      (k.choose 2 * Nat.fib (d - 1) ^ k + Nat.fib d * r)).factorization p = 0 by rw [this, add_zero]
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have e := (Nat.dvd_add_left (dvd_mul_of_dvd_left hb _)).mp h
  rcases hp.dvd_mul.mp e with a | b
  · exact hu a
  · exact fib_unit hd hp hb (hp.dvd_of_dvd_pow b)
theorem val_fib_prime {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hb : p ∣ Nat.fib d)
    (hgood : p ≠ 2 ∨ p ^ 2 ∣ Nat.fib d) :
    (Nat.fib (d * p)).factorization p = (Nat.fib d).factorization p + 1 := by
  obtain ⟨r, _, he, _⟩ := fib_expand d p hd
  have htail : p ^ 2 ∣ Nat.fib d * (p.choose 2 * Nat.fib (d - 1) ^ p + Nat.fib d * r) := by
    rcases hgood with h | h
    · rw [sq]
      have hc := hp.dvd_choose_self (k := 2) (by decide) (lt_of_le_of_ne hp.two_le (Ne.symm h))
      exact mul_dvd_mul hb (dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hb _))
    · exact dvd_mul_of_dvd_left h _
  obtain ⟨t, ht⟩ := htail
  have hunit : ¬p ∣ Nat.fib (d - 1) ^ (p + 1) + p * t := by
    intro h
    exact fib_unit hd hp hb (hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_right p t)).mp h))
  rw [val_mul_eq hd hp hb hp.pos he, ht, sq, mul_assoc p p, ← mul_add, mul_comm p,
    val_mul_unit hp.ne_zero hunit, hp.factorization_self]

theorem val_fib_lift {d p k : ℕ} (hd : 0 < d) (hp : p.Prime) (hb : p ∣ Nat.fib d)
    (hgood : p ≠ 2 ∨ p ^ 2 ∣ Nat.fib d) (hk : 0 < k) :
    (Nat.fib (d * k)).factorization p = (Nat.fib d).factorization p + k.factorization p := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    by_cases h : p ∣ k
    · obtain ⟨t, rfl⟩ := h
      have ht : 0 < t := Nat.pos_of_ne_zero fun he => by simp [he] at hk
      have ht' : t < p * t := by nlinarith [hp.two_le]
      have hf : Nat.fib d ∣ Nat.fib (d * p) := Nat.isDvdSequence_fib _ _ (dvd_mul_right d p)
      have hg := hgood.imp id (fun h => h.trans hf)
      rw [← mul_assoc, ih t ht' (Nat.mul_pos hd hp.pos) (hb.trans hf) hg ht,
        val_fib_prime hd hp hb hgood, Nat.factorization_mul hp.ne_zero ht.ne',
        Finsupp.add_apply, hp.factorization_self, add_assoc]
    · rw [val_fib_coprime hd hp hb h, Nat.factorization_eq_zero_of_not_dvd h, add_zero]

/-- The first positive Fibonacci index of a prime divides all the indices it divides. -/
theorem first_dvd {p d n : ℕ} (hm : p ∈ ranks d) (hf : p ∣ Nat.fib n) :
    d ∣ n := by
  rw [ranks, mem_filter, Nat.mem_primeFactors] at hm
  obtain ⟨⟨_, hb, h⟩, hmin⟩ := hm
  have hd := Nat.fib_pos.mp (Nat.pos_of_ne_zero h)
  have hg := Nat.gcd_pos_of_pos_left n hd
  have hge : d ≤ Nat.gcd d n := by
    by_contra! hlt
    apply hmin _ hg hlt
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hb hf
  have e := le_antisymm hge (Nat.le_of_dvd hd (Nat.gcd_dvd_left d n))
  exact dvd_trans (dvd_of_eq e) (Nat.gcd_dvd_right d n)

theorem val_upper {p d n : ℕ} (hm : p ∈ ranks d) (hn : 0 < n) (hdn : d ∣ n) :
    (Nat.fib n).factorization p ≤
      (Nat.fib d).factorization p + n.factorization p + (if p = 2 then 1 else 0) := by
  have hm' := hm
  rw [ranks, mem_filter, Nat.mem_primeFactors] at hm'
  obtain ⟨⟨hp, hb, h⟩, _⟩ := hm'
  have hd := Nat.fib_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨k, rfl⟩ := hdn
  have hk : 0 < k := Nat.pos_of_ne_zero fun he => by simp [he] at hn
  by_cases h2 : p = 2
  · subst p
    have hd3 := first_dvd hm (n := 3) (by decide)
    have ed : d = 3 := by
      have h3 := Nat.le_of_dvd (show 0 < 3 by decide) hd3
      interval_cases d <;> first | rfl | exact False.elim (by revert hb; decide)
    subst d
    by_cases hdiv : 2 ∣ k
    · obtain ⟨t, rfl⟩ := hdiv
      have ht : 0 < t := Nat.pos_of_ne_zero fun he => by simp [he] at hk
      rw [← mul_assoc, val_fib_lift (d := 3 * 2) (by decide) hp (by decide)
        (Or.inr (by decide)) ht, Nat.factorization_mul (a := 3 * 2) (by decide) ht.ne',
        Finsupp.add_apply, if_pos rfl, show (Nat.fib (3 * 2)).factorization 2 = 3 by
          rw [show Nat.fib (3 * 2) = 2 ^ 3 by decide, Nat.factorization_pow_self hp],
        show (Nat.fib 3).factorization 2 = 1 by rw [show Nat.fib 3 = 2 by decide, hp.factorization_self],
        show (3 * 2 : ℕ).factorization 2 = 1 by
          rw [val_mul_unit hp.ne_zero (show ¬2 ∣ 3 by decide), hp.factorization_self]]
      omega
    · rw [val_fib_coprime hd hp hb hdiv]
      omega
  · rw [val_fib_lift hd hp hb (.inl h2) hk, Nat.factorization_mul hd.ne' hk.ne',
      Finsupp.add_apply]
    omega

theorem ranks_distinct {d e : ℕ} (hne : d ≠ e) : Disjoint (ranks d) (ranks e) := by
  refine disjoint_left.mpr ?_
  intro p hd he
  rw [ranks, mem_filter, Nat.mem_primeFactors] at hd he
  rcases hne.lt_or_gt with l | l
  · exact he.2 d (Nat.fib_pos.mp (Nat.pos_of_ne_zero hd.1.2.2)) l hd.1.2.1
  · exact hd.2 e (Nat.fib_pos.mp (Nat.pos_of_ne_zero he.1.2.2)) l he.1.2.1

theorem ranks_union {n : ℕ} (hn : 0 < n) :
    n.divisors.biUnion ranks = (Nat.fib n).primeFactors := by
  ext p
  rw [mem_biUnion, Nat.mem_primeFactors]
  constructor
  · rintro ⟨d, hd, hp⟩
    rw [ranks, mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨hp.1.1, hp.1.2.1.trans (Nat.isDvdSequence_fib _ _ (Nat.dvd_of_mem_divisors hd)),
      (Nat.fib_pos.mpr hn).ne'⟩
  · rintro ⟨hp, hf, _⟩
    have hex : ∃ d, 0 < d ∧ p ∣ Nat.fib d := ⟨n, hn, hf⟩
    have hmin : p ∈ ranks (Nat.find hex) := by
      rw [ranks, mem_filter, Nat.mem_primeFactors]
      obtain ⟨hd, hb⟩ := Nat.find_spec hex
      exact ⟨⟨hp, hb, (Nat.fib_pos.mpr hd).ne'⟩, fun j hj hlt h => Nat.find_min hex hlt ⟨hj, h⟩⟩
    exact ⟨_, Nat.mem_divisors.mpr ⟨first_dvd hmin hf, hn.ne'⟩, hmin⟩

def part (n p : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log p

theorem log_nat (n : ℕ) : Real.log n = ∑ p ∈ n.primeFactors, part n p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rfl

theorem part_le (n : ℕ) (S : Finset ℕ) : ∑ p ∈ S, part n p ≤ Real.log n := by
  rw [log_nat]
  calc
    _ = ∑ p ∈ S ∩ n.primeFactors, part n p := by
      symm
      apply sum_subset inter_subset_left
      intro p h h'
      have hp : p ∉ n.factorization.support := by
        rw [Nat.support_factorization]
        exact fun hh => h' (mem_inter.mpr ⟨h, hh⟩)
      simp [part, Finsupp.notMem_support_iff.mp hp]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro p h _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le))

theorem excess_bounds {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, wt d) ≤ Real.log (Nat.fib n) ∧
    Real.log (Nat.fib n) ≤ (∑ d ∈ n.divisors, wt d) + Real.log (↑(2 * n : ℕ) : ℝ) := by
  have hdisj : (↑n.divisors : Set ℕ).PairwiseDisjoint ranks :=
    fun _ _ _ _ h => ranks_distinct h
  rw [log_nat, ← ranks_union hn, sum_biUnion hdisj]
  constructor
  · refine sum_le_sum fun d hd => sum_le_sum fun p h => ?_
    have hd' := Nat.pos_of_mem_divisors hd
    have hf := Nat.isDvdSequence_fib _ _ (Nat.dvd_of_mem_divisors hd)
    have hval := (Nat.factorization_le_iff_dvd (Nat.fib_pos.mpr hd').ne'
      (Nat.fib_pos.mpr hn).ne').mpr hf p
    rw [ranks, mem_filter, Nat.mem_primeFactors] at h
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hval) (Real.log_nonneg (by
      exact_mod_cast h.1.1.one_le))
  · have hu := part_le (2 * n) (n.divisors.biUnion ranks)
    rw [sum_biUnion hdisj] at hu
    refine le_trans ?_ (add_le_add_right hu _)
    unfold wt
    rw [← Finset.sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    rw [← Finset.sum_add_distrib]
    refine sum_le_sum fun p h => ?_
    have hval := val_upper h hn (Nat.dvd_of_mem_divisors hd)
    rw [ranks, mem_filter, Nat.mem_primeFactors] at h
    have hp : (2 * n).factorization p = n.factorization p + (if p = 2 then 1 else 0) := by
      rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne', Finsupp.add_apply, add_comm,
        Nat.prime_two.factorization, Finsupp.single_apply]
      simp [eq_comm]
    unfold part
    rw [hp, ← add_mul, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast h.1.1.one_le))
    exact Nat.cast_le.mpr (by simpa only [add_assoc] using hval)


theorem fib_sandwich (n : ℕ) :
    Real.goldenRatio ^ (n + 1) ≤ Real.goldenRatio ^ 2 * Nat.fib (n + 1) ∧
    (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [zero_add, Nat.fib_one, Nat.cast_one, pow_one, mul_one, Real.goldenRatio_sq]
    exact ⟨le_add_of_nonneg_right zero_le_one, Real.one_lt_goldenRatio.le⟩
  | one =>
    change Real.goldenRatio ^ 2 ≤ Real.goldenRatio ^ 2 * Nat.fib 2 ∧
      (Nat.fib 2 : ℝ) ≤ Real.goldenRatio ^ 2
    simp only [Nat.fib_two, Nat.cast_one, mul_one]
    exact ⟨le_rfl, one_le_pow₀ Real.one_lt_goldenRatio.le⟩
  | more n h h' =>
    rw [show n + 2 + 1 = n + 1 + 2 from rfl, Nat.fib_add_two, Nat.cast_add, mul_add]
    constructor
    · linarith only [h.1, h'.1, Real.goldenRatio_pow_sub_goldenRatio_pow (n + 1)]
    · linarith only [h.2, h'.2, Real.goldenRatio_pow_sub_goldenRatio_pow (n + 1)]

theorem fib_log_bounds {n : ℕ} (hn : 0 < n) :
    lgPhi * n ≤ 2 * lgPhi + Real.log (Nat.fib n) ∧ Real.log (Nat.fib n) ≤ lgPhi * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨h, h'⟩ := fib_sandwich m
  have hf : 0 < (Nat.fib (m + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hn
  have e := Real.log_le_log (pow_pos Real.goldenRatio_pos _) h
  have e' := Real.log_le_log hf h'
  rw [Real.log_mul (pow_ne_zero 2 Real.goldenRatio_ne_zero) hf.ne',
    Real.log_pow, Real.log_pow, Nat.cast_ofNat, mul_comm _ (Real.log Real.goldenRatio)] at e
  rw [Real.log_pow, mul_comm] at e'
  exact ⟨e, e'⟩

def totalErr (n : ℕ) : ℝ := (∑ d ∈ n.divisors, wt d) - lgPhi * n

theorem totalErr_bound {n : ℕ} (hn : 0 < n) :
    |totalErr n| ≤ 2 * lgPhi + Real.log 2 + Real.log n := by
  obtain ⟨a, b⟩ := excess_bounds hn
  obtain ⟨u, v⟩ := fib_log_bounds hn
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num)
    (Nat.cast_ne_zero.mpr hn.ne')] at b
  unfold totalErr
  rw [abs_le]
  have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  constructor <;> linarith [lgPhi_pos]

theorem totalErr_invert {n : ℕ} (hn : 0 < n) :
    (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * totalErr x.2) =
      wt n - lgPhi * (n.totient : ℝ) := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => wt n - lgPhi * (n.totient : ℝ)) (g := totalErr)).mp _ n hn
  intro k _
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_totient]
  rfl

end Arith

open Arith in
/-- A quantitative approximation by Euler's totient for the primitive Fibonacci weights.
The loss comes only from the divisors in Möbius inversion and the nonprimitive valuations. -/
theorem wt_approx : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    |wt n - lgPhi * (n.totient : ℝ)| ≤ (n.divisors.card : ℝ) * (C + Real.log n) := by
  refine ⟨2 * lgPhi + Real.log 2,
    by linarith [lgPhi_pos, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)], ?_⟩
  intro n hn
  rw [← totalErr_invert hn]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, (2 * lgPhi + Real.log 2 + Real.log n) := by
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      have hm : |(ArithmeticFunction.moebius x.1 : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := x.1))
      have hd := Nat.snd_mem_divisors_of_mem_antidiagonal hx
      have hd' := Nat.pos_of_mem_divisors hd
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hm)
        ((totalErr_bound hd').trans ?_)
      exact add_le_add_right (Real.log_le_log (by exact_mod_cast hd')
        (by exact_mod_cast Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))) _
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors, Finset.card_map]

end FibDensity
end

open Finset Filter

noncomputable section
namespace FibDensity
namespace Arith

/-- A fixed constant for each small prime, and no loss at all for the larger primes. -/
theorem factor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D : ℝ) (P : ℕ), 1 ≤ D ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      (k : ℝ) + 1 ≤ (if p < P then D else 1) * ((p : ℝ) ^ k) ^ δ := by
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨P, hP⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 2)
  let t := (2 : ℝ) ^ δ - 1
  let D := 1 + 1 / t
  have ht' : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hDt : 1 ≤ D * t := by
    unfold D
    rw [add_mul, div_mul_cancel₀ _ ht'.ne', one_mul]
    exact le_add_of_nonneg_left ht'.le
  refine ⟨D, P, hD, ?_⟩
  intro p hp k
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpδ : t ≤ (p : ℝ) ^ δ - 1 :=
    sub_le_sub (Real.rpow_le_rpow (by norm_num) hp' hδ.le) le_rfl
  have hpow : 1 + (k : ℝ) * ((p : ℝ) ^ δ - 1) ≤ ((p : ℝ) ^ k) ^ δ := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm _ δ,
      Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    have e := one_add_mul_le_pow (show (-2 : ℝ) ≤ (p : ℝ) ^ δ - 1 by linarith) k
    rw [show 1 + ((p : ℝ) ^ δ - 1) = p ^ δ by ring] at e
    exact e
  split_ifs with h
  · have h1 : 1 ≤ D * ((p : ℝ) ^ δ - 1) :=
      hDt.trans (mul_le_mul_of_nonneg_left hpδ (by linarith))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (show 0 ≤ D by linarith))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)]
  · rw [one_mul]
    have he := hP p (le_of_not_gt h)
    exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hpow

theorem tau_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ K * (n : ℝ) ^ δ := by
  obtain ⟨D, P, hD, h⟩ := factor_bound hδ
  refine ⟨D ^ P, pow_pos (by linarith) P, ?_⟩
  intro n hn
  have hsmall : ∏ p ∈ n.primeFactors, (if p < P then D else 1) ≤ D ^ P := by
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ hD
    refine le_trans (card_le_card ?_) (Finset.card_range P).le
    exact fun p hp => mem_range.mpr ((mem_filter.mp hp).2)
  have he : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ δ) = (n : ℝ) ^ δ := by
    rw [Real.finsetProd_rpow _ (fun p : ℕ => (p : ℝ) ^ n.factorization p)
      (fun p _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then D else 1) * ((p : ℝ) ^ n.factorization p) ^ δ := by
      apply prod_le_prod (fun p _ => by positivity)
      intro p hp
      rw [Nat.cast_add, Nat.cast_one]
      exact h p (Nat.prime_of_mem_primeFactors hp) _
    _ ≤ _ := by
      rw [prod_mul_distrib, he]
      exact mul_le_mul_of_nonneg_right hsmall (by positivity)

theorem totient_tau {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ≤ (n.divisors.card : ℝ) * n.totient := by
  have h : n ≤ n.divisors.card * n.totient := calc
    _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := sum_le_sum fun _ hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, smul_eq_mul]
  exact_mod_cast h

theorem bound_power {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n →
      |wt n - lgPhi * (n.totient : ℝ)| ≤ C * (n : ℝ) ^ (2 * δ) ∧
      c * (n : ℝ) ^ (1 - δ) ≤ lgPhi * (n.totient : ℝ) := by
  obtain ⟨K, hK, ht⟩ := tau_bound hδ
  obtain ⟨A, hA, ha⟩ := wt_approx
  have hφ := lgPhi_pos
  refine ⟨K * (A + 1 / δ), lgPhi / K, by positivity, by positivity, ?_⟩
  intro n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd := Real.one_le_rpow hn' hδ.le
  constructor
  · have hlog : A + Real.log n ≤ (A + 1 / δ) * (n : ℝ) ^ δ := calc
      _ ≤ A * (n : ℝ) ^ δ + (n : ℝ) ^ δ / δ :=
        add_le_add (le_mul_of_one_le_right hA.le hd) (Real.log_le_rpow_div hn0.le hδ)
      _ = _ := by ring
    calc
      _ ≤ (n.divisors.card : ℝ) * (A + Real.log n) := ha n hn
      _ ≤ K * (n : ℝ) ^ δ * ((A + 1 / δ) * (n : ℝ) ^ δ) :=
        mul_le_mul (ht n hn) hlog (add_nonneg hA.le (Real.log_nonneg hn')) (by positivity)
      _ = _ := by rw [two_mul, Real.rpow_add hn0]; ring
  · have h : (n : ℝ) ≤ K * (n : ℝ) ^ δ * n.totient :=
      (totient_tau hn).trans (mul_le_mul_of_nonneg_right (ht n hn) (Nat.cast_nonneg _))
    rw [Real.rpow_sub hn0, Real.rpow_one, div_mul_div_comm]
    apply (div_le_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left h hφ.le).trans_eq (by ring)

end Arith

/-- Uniform control of the weights and their totient approximation with arbitrarily
small exponent loss. -/
theorem growth {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      |wt n - lgPhi * (Nat.totient n : ℝ)| ≤ C * (n : ℝ) ^ η ∧
      c * (n : ℝ) ^ (1 - η) ≤ wt n ∧ c * (n : ℝ) ^ (1 - η) ≤ lgPhi * (Nat.totient n : ℝ) := by
  let δ := min (η / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδη : 2 * δ ≤ η := by linarith [show δ ≤ η / 2 from min_le_left _ _]
  have he : 0 < 1 - 3 * δ := by linarith [show δ ≤ 1 / 4 from min_le_right _ _]
  obtain ⟨C, c, hC, hc, h⟩ := Arith.bound_power hδ
  refine ⟨C, c / 2, hC, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 3 * δ)) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (C / (c / 2)), eventually_ge_atTop 1] with n hm hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := h n hn
  have h3 : C * (n : ℝ) ^ (2 * δ) ≤ c / 2 * (n : ℝ) ^ (1 - δ) := by
    rw [show 1 - δ = 1 - 3 * δ + 2 * δ by ring, Real.rpow_add hn0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity)).mp hm) (by positivity)
  have h4 := Real.rpow_le_rpow_of_exponent_le hn' (show 1 - η ≤ 1 - δ by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ c / 2 by positivity)
  refine ⟨h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn' hδη) hC.le), h5.trans ?_, h5.trans ?_⟩
  · linarith [(abs_le.mp h1).1]
  · linarith [show (0 : ℝ) ≤ C * (n : ℝ) ^ (2 * δ) by positivity]

end FibDensity
end

open OMA.S_oeis_a275976 Finset Filter

noncomputable section
namespace FibDensity

def cost (x : ℝ) : ℝ := - Real.log (1 - Real.exp (-x))

namespace Code
open scoped Classical

def Rep (n B : ℕ) : Prop :=
  0 < n ∧ ∃ c : ℕ → ℤ, ∀ p : ℕ, (n.factorization p : ℤ) =
    ∑ m ∈ Icc 1 B, c m * ((Nat.fib m).factorization p : ℤ)

theorem list_factor (s : List ℕ) (B : ℕ) (hs : s.toFinset ⊆ Icc 1 B) :
    (s.map Nat.fib).prod ≠ 0 ∧
    ∀ p : ℕ, (((s.map Nat.fib).prod.factorization p : ℕ) : ℤ) =
      ∑ m ∈ Icc 1 B, (s.count m : ℤ) * ((Nat.fib m).factorization p : ℤ) := by
  have e : (s.map Nat.fib).prod = ∏ m ∈ Icc 1 B, Nat.fib m ^ s.count m := by
    rw [prod_list_map_count]
    apply prod_subset hs
    intro m _ h
    rw [List.count_eq_zero_of_not_mem (fun hm => h (List.mem_toFinset.mpr hm)), pow_zero]
  have hn : ∀ m ∈ Icc 1 B, Nat.fib m ^ s.count m ≠ 0 := fun _ hm =>
    pow_ne_zero _ (Nat.fib_pos.mpr (mem_Icc.mp hm).1).ne'
  rw [e]
  refine ⟨prod_ne_zero_iff.mpr hn, ?_⟩
  intro p
  rw [Nat.factorization_prod_apply hn, Nat.cast_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]

theorem rep {n : ℕ} (hn : FibInt n) : ∀ᶠ B : ℕ in atTop, Rep n B := by
  obtain ⟨h, s, t, hs, ht, he⟩ := hn
  have hbw (l : List ℕ) (hl : ∀ i ∈ l, 1 ≤ i) : ∀ᶠ B : ℕ in atTop, l.toFinset ⊆ Icc 1 B := by
    have ha : ∀ᶠ B : ℕ in atTop, ∀ i ∈ l.toFinset, i ≤ B :=
      (eventually_all_finset l.toFinset).2 fun i _ => eventually_ge_atTop i
    filter_upwards [ha] with B hB
    exact fun i hi => mem_Icc.mpr ⟨hl i (List.mem_toFinset.mp hi), hB i hi⟩
  filter_upwards [hbw s hs, hbw t ht] with B hs' ht'
  refine ⟨h, fun m => (s.count m : ℤ) - t.count m, ?_⟩
  intro p
  obtain ⟨_, hs''⟩ := list_factor s B hs'
  obtain ⟨ht0, ht''⟩ := list_factor t B ht'
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← hs'' p, ← ht'' p, he, Nat.factorization_mul (by omega) ht0,
    Finsupp.add_apply, Nat.cast_add, add_sub_cancel_right]

def raw (M : ℕ) : Finset ℕ := (range M).biUnion (fun d => (Nat.fib d).primeFactors)

/-- A nonnegative primitive digit. Using the minimum preserves the full logarithmic budget:
the digit pays simultaneously for every primitive prime at its index. -/
def digit (n m : ℕ) : ℕ := sInf {k : ℕ | ∃ p ∈ ranks m,
  k = n.factorization p / (Nat.fib m).factorization p}

theorem digit_le (n : ℕ) {m p : ℕ} (hp : p ∈ ranks m) :
    digit n m ≤ n.factorization p / (Nat.fib m).factorization p :=
  Nat.sInf_le (show _ ∈ {k : ℕ | ∃ p ∈ ranks m, k = n.factorization p / (Nat.fib m).factorization p}
    from ⟨p, hp, rfl⟩)

theorem digit_witness (n : ℕ) {m : ℕ} (hw : 0 < wt m) :
    ∃ p ∈ ranks m, digit n m = n.factorization p / (Nat.fib m).factorization p := by
  have he : (ranks m).Nonempty := by
    by_contra! h
    simp [wt, h] at hw
  obtain ⟨p, hp⟩ := he
  exact Nat.sInf_mem (s := {k : ℕ | ∃ q ∈ ranks m,
    k = n.factorization q / (Nat.fib m).factorization q}) ⟨_, p, hp, rfl⟩

theorem digit_lt {n n' m : ℕ} (hw : 0 < wt m)
    (h : ∀ p ∈ ranks m, n.factorization p + (Nat.fib m).factorization p ≤ n'.factorization p) :
    digit n m < digit n' m := by
  obtain ⟨p, hp, e⟩ := digit_witness n' hw
  have hu := h p hp
  have hd := digit_le n hp
  rw [ranks, mem_filter, Nat.mem_primeFactors] at hp
  have hv := hp.1.1.factorization_pos_of_dvd hp.1.2.2 hp.1.2.1
  have hj := Nat.div_le_div_right (c := (Nat.fib m).factorization p) hu
  rw [Nat.add_div_right _ hv] at hj
  omega

/-- The two encodings distinguish different Fibonacci integers. At a largest coefficient
discrepancy of index at least M no smaller index can alter any primitive valuation.
Consequently every valuation quotient moves by the same nonzero integer. -/
theorem recover {n n' M B : ℕ} (hM : 0 < M) (hwt : ∀ m : ℕ, M ≤ m → 0 < wt m)
    (hn : Rep n B) (hn' : Rep n' B)
    (hd : ∀ m ∈ Icc M B, digit n m = digit n' m)
    (hr : ∀ p ∈ raw M, n.factorization p = n'.factorization p) : n = n' := by
  obtain ⟨hn0, c, hc⟩ := hn
  obtain ⟨hn0', c', hc'⟩ := hn'
  let a := fun m => c' m - c m
  have he (p : ℕ) : (n'.factorization p : ℤ) - (n.factorization p : ℤ) =
      ∑ m ∈ Icc 1 B, a m * ((Nat.fib m).factorization p : ℤ) := by
    rw [hc' p, hc p, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  have hz : ∀ m ∈ Icc M B, a m = 0 := by
    by_contra! h
    let T := (Icc M B).filter (fun m => a m ≠ 0)
    obtain ⟨i, hi, hi'⟩ := h
    have ht : T.Nonempty := ⟨i, mem_filter.mpr ⟨hi, hi'⟩⟩
    let m := T.max' ht
    have hm : m ∈ T := max'_mem T ht
    obtain ⟨hm', ha⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
    have hh (p : ℕ) (hp : p ∈ ranks m) :
        (n'.factorization p : ℤ) - (n.factorization p : ℤ) =
          a m * ((Nat.fib m).factorization p : ℤ) := by
      rw [he]
      refine sum_eq_single_of_mem m (mem_Icc.mpr ⟨le_trans hM hl, hu⟩) ?_
      intro j hj hne
      rcases hne.lt_or_gt with hlt | hgt
      · rw [ranks, mem_filter] at hp
        rw [Nat.factorization_eq_zero_of_not_dvd (hp.2 j (mem_Icc.mp hj).1 hlt),
          Nat.cast_zero, mul_zero]
      · have hzero : a j = 0 := by
          by_contra hnz
          have hjt : j ∈ T :=
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.trans hgt.le, (mem_Icc.mp hj).2⟩, hnz⟩
          exact (not_le.mpr hgt) (le_max' T j hjt)
        rw [hzero, zero_mul]
    rcases ha.lt_or_gt with hneg | hpos
    · apply (hd m hm').symm.not_lt
      apply digit_lt (hwt _ hl)
      intro p hp
      have hmul := mul_le_mul_of_nonneg_right (show a m ≤ -1 by omega)
        (Nat.cast_nonneg (α := ℤ) ((Nat.fib m).factorization p))
      rw [← hh p hp, neg_one_mul] at hmul
      omega
    · apply (hd m hm').not_lt
      apply digit_lt (hwt _ hl)
      intro p hp
      have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a m by omega)
        (Nat.cast_nonneg (α := ℤ) ((Nat.fib m).factorization p))
      rw [← hh p hp, one_mul] at hmul
      omega
  refine Nat.factorization_inj hn0.ne' hn0'.ne' (Finsupp.ext ?_)
  intro p
  by_cases hp : p ∈ raw M
  · exact hr p hp
  have hzero : (n'.factorization p : ℤ) - (n.factorization p : ℤ) = 0 := by
    rw [he]
    refine sum_eq_zero fun m hm => ?_
    by_cases h : M ≤ m
    · rw [hz m (mem_Icc.mpr ⟨h, (mem_Icc.mp hm).2⟩), zero_mul]
    · have hnmem : p ∉ (Nat.fib m).factorization.support := by
        rw [Nat.support_factorization]
        exact fun he' => hp (mem_biUnion.mpr ⟨m, mem_range.mpr (lt_of_not_ge h), he'⟩)
      rw [Finsupp.notMem_support_iff.mp hnmem, Nat.cast_zero, mul_zero]
  omega

theorem raw_prime {M p : ℕ} (hp : p ∈ raw M) : p.Prime := by
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hj

theorem raw_disjoint (M B : ℕ) : Disjoint ((Icc M B).biUnion ranks) (raw M) := by
  apply (disjoint_biUnion_left _ _ _).mpr
  intro m hm
  apply disjoint_left.mpr
  intro p hp h
  obtain ⟨j, hj, he⟩ := mem_biUnion.mp h
  rw [ranks, mem_filter] at hp
  rw [Nat.mem_primeFactors] at he
  exact hp.2 j (Nat.fib_pos.mp (Nat.pos_of_ne_zero he.2.2))
    ((mem_range.mp hj).trans_le (mem_Icc.mp hm).1) he.2.1

theorem budget (M B n : ℕ) :
    (∑ m ∈ Icc M B, (digit n m : ℝ) * wt m) +
      (∑ p ∈ raw M, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  have hdisj : (↑(Icc M B) : Set ℕ).PairwiseDisjoint ranks :=
    fun _ _ _ _ h => Arith.ranks_distinct h
  have h := Arith.part_le n (((Icc M B).biUnion ranks) ∪ raw M)
  rw [sum_union (raw_disjoint M B), sum_biUnion hdisj] at h
  refine le_trans (add_le_add_left ?_ _) h
  refine sum_le_sum fun m _ => ?_
  rw [wt, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hval := (Nat.mul_le_mul_right _ (digit_le n hp)).trans
    (Nat.div_mul_le_self (n.factorization p) ((Nat.fib m).factorization p))
  rw [ranks, mem_filter, Nat.mem_primeFactors] at hp
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hval)
    (Real.log_nonneg (by exact_mod_cast hp.1.1.one_le))

theorem geom (D : Finset ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ d ∈ D, Real.exp (-x) ^ d ≤ Real.exp (cost x) := by
  have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos _).le h
  rw [cost, Real.exp_neg (Real.log _), Real.exp_log (sub_pos.mpr h), ← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun _ _ => by positivity)

theorem partition {ι : Type} [Fintype ι] (S : Finset ℕ) (code : ℕ → ι → ℕ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) {t L : ℝ} (ht : 0 < t) (hinj : Set.InjOn code S)
    (hcost : ∀ n ∈ S, ∑ i, (code n i : ℝ) * w i ≤ L) :
    (S.card : ℝ) ≤ Real.exp (t * L + ∑ i, cost (t * w i)) := by
  let D := S.biUnion (fun n => univ.image (code n))
  let g := fun (i : ι) (k : ℕ) => Real.exp (-(t * w i)) ^ k
  have hsub : S.image code ⊆ Fintype.piFinset (fun _ : ι => D) := by
    intro f hf
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun i => mem_biUnion.mpr
      ⟨n, hn, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
  have hpos (i : ι) (k : ℕ) : 0 ≤ g i k := pow_nonneg (Real.exp_pos _).le _
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(t * L)))
  rw [← Real.exp_add, add_right_comm, add_neg_cancel, zero_add, Real.exp_sum]
  calc
    _ = ∑ _n ∈ S, Real.exp (-(t * L)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, ∏ i, g i (code n i) := by
      apply sum_le_sum
      intro n hn
      simp only [g, ← Real.exp_nat_mul, ← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      have he := neg_le_neg (mul_le_mul_of_nonneg_left (hcost n hn) ht.le)
      refine he.trans_eq ?_
      rw [mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    _ = ∑ f ∈ S.image code, ∏ i, g i (f i) :=
      (sum_image (f := fun f => ∏ i, g i (f i)) hinj).symm
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : ι => D), ∏ i, g i (f i) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg (fun i _ => hpos i _))
    _ = ∏ i, ∑ k ∈ D, g i k := sum_prod_piFinset D g
    _ ≤ _ := prod_le_prod (fun i _ => sum_nonneg (fun k _ => hpos i k))
      (fun i _ => geom D (mul_pos ht (hw i)))


end Code

open Code in
/-- Count quotients by a finite box of primitive valuation digits and exceptional raw primes.
No bound on the indices in an arbitrary product representation is required. -/
theorem encode (M : ℕ) (hM : 0 < M) (hwt : ∀ n : ℕ, M ≤ n → 0 < wt n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ ∀ X t : ℝ, 1 ≤ X → 0 < t →
      ∃ B : ℕ, countF X ≤ Real.exp (t * Real.log X + (∑ m ∈ Icc M B, cost (t * wt m)) +
        ∑ p ∈ P, cost (t * Real.log p)) := by
  classical
  refine ⟨raw M, fun _ hp => raw_prime hp, ?_⟩
  intro X t hX ht
  let S := (range (⌊X⌋₊ + 1)).filter FibInt
  have hs (n : ℕ) : n ∈ S ↔ FibInt n ∧ (n : ℝ) ≤ X := by
    simp only [S, mem_filter, mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff (show 0 ≤ X by linarith), and_comm]
  have hcard : countF X = (S.card : ℝ) := by
    have h : {n : ℕ | FibInt n ∧ (n : ℝ) ≤ X} = (S : Set ℕ) :=
      Set.ext fun n => (hs n).symm
    rw [countF, h, Set.ncard_coe_finset]
  have hb : ∀ᶠ B : ℕ in atTop, ∀ n ∈ S, Rep n B :=
    (eventually_all_finset S).mpr fun n hn => rep ((hs n).mp hn).1
  obtain ⟨B, hB⟩ := hb.exists
  refine ⟨B, ?_⟩
  let T := Icc M B
  let ι := (↥T ⊕ ↥(raw M))
  let w : ι → ℝ := Sum.elim (fun m => wt m.val) (fun p => Real.log p.val)
  let code : ℕ → ι → ℕ := fun n => Sum.elim (fun m => digit n m.val)
    (fun p => n.factorization p.val)
  have hw : ∀ i : ι, 0 < w i := by
    rintro (m | p)
    · exact hwt _ (mem_Icc.mp m.property).1
    · exact Real.log_pos (by exact_mod_cast (raw_prime p.property).one_lt)
  have hinj : Set.InjOn code S := by
    intro n hn n' hn' he
    exact recover hM hwt (hB n hn) (hB n' hn')
      (fun m hm => congrFun he (.inl ⟨m, hm⟩))
      (fun p hp => congrFun he (.inr ⟨p, hp⟩))
  have hc : ∀ n ∈ S, ∑ i, (code n i : ℝ) * w i ≤ Real.log X := by
    intro n hn
    rw [Fintype.sum_sum_type]
    change (∑ m : ↥T, (digit n m.val : ℝ) * wt m.val) +
      (∑ p : ↥(raw M), (n.factorization p.val : ℝ) * Real.log p.val) ≤ Real.log X
    rw [sum_coe_sort T (fun m => (digit n m : ℝ) * wt m),
      sum_coe_sort (raw M) (fun p => (n.factorization p : ℝ) * Real.log p)]
    exact (budget M B n).trans
      (Real.log_le_log (by exact_mod_cast (hB n hn).1) ((hs n).mp hn).2)
  have hpart := partition S code w hw ht hinj hc
  have hcost : (∑ i, cost (t * w i)) = (∑ m ∈ T, cost (t * wt m)) +
      ∑ p ∈ raw M, cost (t * Real.log p) := by
    rw [Fintype.sum_sum_type, ← sum_coe_sort T (fun m => cost (t * wt m)),
      ← sum_coe_sort (raw M) (fun p => cost (t * Real.log p))]
    rfl
  rw [hcost, ← add_assoc] at hpart
  rw [hcard]
  exact hpart

end FibDensity
end

open OMA.S_oeis_a275976 Filter Finset
open scoped Topology
noncomputable section
namespace FibDensity

/-! A smoothed totient estimate, via differences of dilated Laplace transforms.
The error after removing the polar term is holomorphic on a half plane.
A Cauchy estimate is what makes a prime dilation difference summable. -/

/-- The geometric series with its pole removed. -/
def remG (z : ℂ) : ℂ := (Complex.exp z - 1)⁻¹ - z⁻¹

/-- Bounds on disks of fixed relative size, centered on the positive ray. -/
def Tube (δ r C : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ z : ℂ, ‖z - (x : ℂ)‖ ≤ r * x → ‖f z‖ ≤ C * x ^ (-δ)

def Hol (f : ℂ → ℂ) : Prop := ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z

lemma re_exp_sub {z : ℂ} : z.re ≤ ‖Complex.exp z - 1‖ := by
  have h := norm_sub_norm_le (Complex.exp z) (1 : ℂ)
  rw [Complex.norm_exp, norm_one] at h
  linarith [Real.add_one_le_exp z.re]

lemma holG : Hol remG := by
  intro z hz
  have hn : Complex.exp z - 1 ≠ 0 := norm_pos_iff.mp (hz.trans_le re_exp_sub)
  have hp : z ≠ 0 := by rintro rfl; simp at hz
  exact ((Complex.differentiableAt_exp.sub_const 1).inv hn).sub (differentiableAt_id.inv hp)

lemma tube_pos {x r : ℝ} {z : ℂ} (hx : 0 < x) (hr : r ≤ 1 / 2)
    (hz : ‖z - x‖ ≤ r * x) : x / 2 ≤ z.re ∧ ‖z‖ ≤ 2 * x := by
  have h₁ := (Complex.abs_re_le_norm (z - x)).trans hz
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h₁
  have h₂ := norm_sub_norm_le z (x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at h₂
  constructor <;> nlinarith

lemma tubeG {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) : Tube δ (1 / 2) 16 remG := by
  intro x hx z hz
  obtain ⟨h₁,h₂⟩ := tube_pos hx le_rfl hz
  have he := h₁.trans re_exp_sub
  have hl := h₁.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have hpn : 0 < x / 2 := by positivity
  have hu : Complex.exp z - 1 ≠ 0 := norm_pos_iff.mp (hpn.trans_le he)
  have hv : z ≠ 0 := norm_pos_iff.mp (hpn.trans_le hl)
  have crude : ‖remG z‖ ≤ 4 * x⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, norm_inv]
    refine (add_le_add (inv_anti₀ hpn he) (inv_anti₀ hpn hl)).trans_eq ?_
    field_simp
    ring
  by_cases hx1 : 1 ≤ x
  · have h : x⁻¹ ≤ x ^ (-δ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact crude.trans (mul_le_mul (by norm_num) h (by positivity) (by norm_num))
  have hlo : 1 ≤ x ^ (-δ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx (le_of_not_ge hx1) (show -δ ≤ 0 by linarith)
  suffices ‖remG z‖ ≤ 16 by linarith
  by_cases h : 2 * x ≤ 1
  · have hg : remG z = -(Complex.exp z - 1 - z) / ((Complex.exp z - 1) * z) := by
      unfold remG
      field_simp
      ring
    rw [hg, norm_div, norm_neg, norm_mul, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ‖z‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le (h₂.trans h)
      _ ≤ (2 * x) ^ 2 := by gcongr
      _ = 16 * (x / 2 * (x / 2)) := by ring
      _ ≤ _ := by gcongr
  · have hi : x⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hx]; linarith
    linarith

def gapOp (p : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (((p - 1 : ℕ) : ℂ) * z) - f ((p : ℂ) * z)

lemma holGap {f : ℂ → ℂ} (hf : Hol f) {p : ℕ} (hp : 1 < p) :
    Hol (gapOp p f) := by
  intro z hz
  have hp' : 0 < p - 1 := by omega
  have h₁ := hf (((p - 1 : ℕ) : ℂ) * z) (by simp; positivity)
  have h₂ := hf ((p : ℂ) * z) (by simp; positivity)
  exact (h₁.comp z (differentiableAt_id.const_mul _)).sub
    (h₂.comp z (differentiableAt_id.const_mul _))

lemma cauchy_tube {δ r C a : ℝ} {f : ℂ → ℂ} (hhol : Hol f)
    (ha : 0 < a) (hra : r + a ≤ 1 / 2) (hf : Tube δ (r + a) C f)
    {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : ‖z - x‖ ≤ r * x) :
    ‖deriv f z‖ ≤ C * x ^ (-δ) / (a * x) := by
  have hsub : ∀ w ∈ Metric.closedBall z (a * x), ‖w - (x : ℂ)‖ ≤ (r + a) * x := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    linarith [norm_sub_le_norm_sub_add_norm_sub w z (x : ℂ)]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
  · apply DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall z (a * x)) _ (Set.Subset.refl _)
    intro w hw
    exact (hhol w (by linarith [(tube_pos hx hra (hsub w hw)).1])).differentiableWithinAt
  · intro w hw
    exact hf x hx w (hsub w (Metric.sphere_subset_closedBall hw))

def fwt (δ : ℝ) (p : ℕ) : ℝ := ((p - 1 : ℕ) : ℝ) ^ (-(1 + δ))

lemma tube_gap {δ r C a : ℝ} {f : ℂ → ℂ} (hhol : Hol f)
    (hδ : 0 < δ) (ha : 0 < a) (hra : r + a ≤ 1 / 2) (hC : 0 ≤ C)
    (hf : Tube δ (r + a) C f) {p : ℕ} (hp : 1 < p) :
    Tube δ r (2 / a * C * fwt δ p) (gapOp p f) := by
  intro x hx z hz
  let b : ℝ := (p - 1 : ℕ)
  have hb : 0 < b := by dsimp [b]; exact_mod_cast (show 0 < p - 1 by omega)
  have hbp : b + 1 = p := by dsimp [b]; exact_mod_cast Nat.sub_add_cancel hp.le
  have hxt : ∀ u : ℝ, b ≤ u → ‖(u : ℂ) * z - ↑(u * x)‖ ≤ r * (u * x) := by
    intro u hu
    rw [Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hb.trans_le hu)]
    exact (mul_le_mul_of_nonneg_left hz (hb.le.trans hu)).trans_eq (by ring)
  let D := C * (b * x) ^ (-δ) / (a * (b * x))
  have hder : ∀ u : ℝ, b ≤ u → ‖deriv f ((u : ℂ) * z)‖ ≤ D := by
    intro u hu
    have hu' := hb.trans_le hu
    refine (cauchy_tube hhol ha hra hf (mul_pos hu' hx) (hxt u hu)).trans ?_
    dsimp [D]
    have hpow : (u * x) ^ (-δ) ≤ (b * x) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_right hu hx.le) (by linarith)
    gcongr
  let S : Set ℂ := (fun u : ℝ => (u : ℂ) * z) '' Set.Ici b
  have hconv : Convex ℝ S := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ s t hs ht hs'
    refine ⟨s * u + t * v, ?_, ?_⟩
    · exact (convex_Ici b) hu hv hs ht hs'
    · simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
      ring
  have hdiff : ∀ w ∈ S, DifferentiableAt ℂ f w := by
    rintro _ ⟨u,hu,rfl⟩
    have hu' := hb.trans_le hu
    exact hhol _ (lt_of_lt_of_le (by positivity : 0 < u * x / 2)
      (tube_pos (mul_pos hu' hx) (show r ≤ 1/2 by linarith) (hxt u hu)).1)
  have hbound : ∀ w ∈ S, ‖deriv f w‖ ≤ D := by
    rintro _ ⟨u,hu,rfl⟩
    exact hder u hu
  have hA : (p : ℂ) * z ∈ S := ⟨p, Set.mem_Ici.mpr (by linarith), by simp⟩
  have hB : (b : ℂ) * z ∈ S := ⟨b,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hdist : (b : ℂ) * z - (p : ℂ) * z = -z := by
    have h : (b : ℂ) + 1 = p := by exact_mod_cast hbp
    rw [← h]
    ring
  have h := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbound hA hB
  rw [hdist, norm_neg] at h
  have h₂ := (tube_pos hx (show r ≤ 1/2 by linarith) hz).2
  simp only [gapOp, show ((p - 1 : ℕ) : ℂ) = (b : ℂ) by simp [b]]
  refine h.trans ((mul_le_mul_of_nonneg_left h₂ (show 0 ≤ D by dsimp [D]; positivity)).trans_eq ?_)
  change C * (b * x) ^ (-δ) / (a * (b * x)) * (2 * x) = 2 / a * C * b ^ (-(1 + δ)) * x ^ (-δ)
  rw [Real.mul_rpow hb.le hx.le, neg_add, Real.rpow_add hb, Real.rpow_neg_one]
  field_simp

/-- Simultaneously take a backward difference at every dilation in s. -/
def mixG (s : Finset ℕ) (z : ℂ) : ℂ :=
  ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * remG
    ((∏ p ∈ s, if p ∈ t then (p : ℂ) else ((p - 1 : ℕ) : ℂ)) * z)

lemma mixG_nil : mixG ∅ = remG := by ext1 z; simp [mixG]

lemma mixG_insert {p : ℕ} {s : Finset ℕ} (hp : p ∉ s) :
    mixG (insert p s) = gapOp p (mixG s) := by
  ext1 z
  unfold gapOp mixG
  rw [sum_powerset_insert hp, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hp' := notMem_mono (mem_powerset.mp ht) hp
    rw [prod_insert hp, if_neg hp', mul_assoc, mul_left_comm ((p - 1 : ℕ) : ℂ)]
  · refine sum_congr rfl fun t ht => ?_
    have hp' := notMem_mono (mem_powerset.mp ht) hp
    have He : (∏ i ∈ s, if i ∈ insert p t then (i : ℂ) else ((i - 1 : ℕ) : ℂ)) =
        ∏ i ∈ s, if i ∈ t then (i : ℂ) else ((i - 1 : ℕ) : ℂ) := by
      refine prod_congr rfl fun i hi => ?_
      have h : i ≠ p := by rintro rfl; contradiction
      simp [h]
    rw [prod_insert hp, if_pos (mem_insert_self _ _), He, card_insert_of_notMem hp',
      pow_succ, mul_neg_one, neg_mul, mul_assoc (p : ℂ), mul_left_comm (p : ℂ)]

lemma mixG_hol {s : Finset ℕ} (hs : ∀ p ∈ s, 1 < p) :
    Hol (mixG s) := by
  induction s using Finset.induction_on with
  | empty => rw [mixG_nil]; exact holG
  | @insert p s hp ih =>
    rw [mixG_insert hp]
    exact holGap (ih (fun i hi => hs i (mem_insert_of_mem hi))) (hs p (mem_insert_self _ _))

lemma mixG_tube {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {a : ℝ} (ha : 0 < a)
    {s : Finset ℕ} (hs : ∀ p ∈ s, 1 < p) :
    Tube δ (1/2 - s.card * a) (16 * (2 / a) ^ s.card * ∏ p ∈ s, fwt δ p) (mixG s) := by
  induction s using Finset.induction_on with
  | empty => simpa [mixG_nil] using tubeG hδ hδ'
  | @insert p s hp ih =>
    have hs' : ∀ i ∈ s, 1 < i := fun i hi => hs i (mem_insert_of_mem hi)
    rw [mixG_insert hp, prod_insert hp, card_insert_of_notMem hp, Nat.cast_succ, pow_succ]
    have ht : Tube δ (1/2 - ((s.card:ℝ) + 1) * a + a)
        (16 * (2 / a) ^ s.card * ∏ i ∈ s, fwt δ i) (mixG s) := by
      rw [show 1/2 - ((s.card:ℝ) + 1) * a + a = 1/2 - (s.card:ℝ)*a by ring]
      exact ih hs'
    convert tube_gap (mixG_hol hs') hδ ha (by nlinarith [show 0 ≤ (s.card:ℝ)*a by positivity])
      (by unfold fwt; positivity) ht (hs p (mem_insert_self _ _)) using 1
    ring

def fee (δ : ℝ) (p : ℕ) : ℝ := 4 * Real.exp 1 * fwt δ p

lemma mixG_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {s : Finset ℕ} (hs : ∀ p ∈ s, 1 < p)
    {x : ℝ} (hx : 0 < x) :
    ‖mixG s x‖ ≤ 16 * ((s.card.factorial : ℝ) * ∏ p ∈ s, fee δ p) * x ^ (-δ) := by
  by_cases hn : s.card = 0
  · have h := tubeG hδ hδ' x hx x (by simp; positivity)
    simpa [card_eq_zero.mp hn, mixG_nil] using h
  have hq : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < 1 / (2 * (s.card : ℝ)) := by positivity
  have h := mixG_tube hδ hδ' ha hs x hx x (by
    rw [sub_self, norm_zero]
    field_simp
    linarith)
  have hpow := Real.pow_div_factorial_le_exp s.card hq.le s.card
  rw [div_le_iff₀ (by positivity)] at hpow
  have hel : Real.exp s.card = (Real.exp 1) ^ s.card := by rw [← Real.exp_nat_mul, mul_one]
  rw [hel] at hpow
  unfold fee
  rw [prod_mul_distrib, prod_const, mul_pow]
  rw [show (2:ℝ) / (1 / (2 * (s.card:ℝ))) = 4 * s.card by field_simp; ring, mul_pow] at h
  refine h.trans ?_
  calc
    _ ≤ 16 * (4 ^ s.card * (Real.exp 1 ^ s.card * (s.card.factorial:ℝ))) *
        (∏ p ∈ s, fwt δ p) * x ^ (-δ) := by
      unfold fwt
      gcongr
    _ = _ := by ring

/-- The ordered squarefree products in a finite prime set have a uniform
bound when their weights are summable. No prime number estimate is needed. -/
def ordWt (w : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s.powerset, (t.card.factorial : ℝ) * ∏ p ∈ t, w p

lemma ordWt_rec (w : ℕ → ℝ) (s : Finset ℕ) :
    ordWt w s = 1 + ∑ p ∈ s, w p * ordWt w (s.erase p) := by
  let g := fun t : Finset ℕ => ((t.card - 1).factorial : ℝ) * ∏ p ∈ t, w p
  have he : ∀ p ∈ s, w p * ordWt w (s.erase p) =
      ∑ t ∈ s.powerset, if p ∈ t then g t else 0 := by
    intro p hp
    unfold ordWt
    conv_rhs =>
      arg 1
      rw [← insert_erase hp]
    rw [sum_powerset_insert (notMem_erase p s)]
    have hz : ∑ t ∈ (s.erase p).powerset, (if p ∈ t then g t else 0) = 0 :=
      sum_eq_zero (fun t ht => if_neg (notMem_mono (mem_powerset.mp ht) (notMem_erase p s)))
    rw [hz, zero_add, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have hpt := notMem_mono (mem_powerset.mp ht) (notMem_erase p s)
    simp only [g, if_pos (mem_insert_self _ _), card_insert_of_notMem hpt, Nat.add_sub_cancel,
      prod_insert hpt]
    ring
  rw [sum_congr rfl he, sum_comm]
  have hg : ∀ t ∈ s.powerset,
      (∑ p ∈ s, if p ∈ t then g t else 0) = (t.card : ℝ) * g t := by
    intro t ht
    rw [sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp ht), sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hg]
  have h0 : ∅ ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  unfold ordWt
  rw [← add_sum_erase s.powerset _ h0, ← add_sum_erase s.powerset (fun t => (t.card : ℝ) * g t) h0]
  simp only [card_empty, Nat.factorial_zero, Nat.cast_one, prod_empty, mul_one, Nat.cast_zero,
    zero_mul, zero_add]
  refine congrArg (1 + ·) (sum_congr rfl fun t ht => ?_)
  have hk := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)
  have hj : t.card.factorial = t.card * (t.card - 1).factorial := by
    simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (t.card - 1)
  rw [hj, Nat.cast_mul, mul_assoc]

lemma ordWt_bd {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) (hsum : Summable w) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, ordWt w s ≤ C := by
  obtain ⟨B,hB⟩ := summable_iff_vanishing_norm.mp hsum (1 / 4) (by norm_num)
  let L := 4 * (∑ p ∈ B, w p) + 1
  have hl : 1 ≤ L := by dsimp [L]; linarith [sum_nonneg (s := B) (fun i _ => hw i)]
  have hlp : 0 < L := by linarith
  let b := fun p => if p ∈ B then w p / L else w p
  have hb : ∀ s : Finset ℕ, ∑ p ∈ s, b p ≤ 1 / 2 := by
    intro s
    rw [← sum_filter_add_sum_filter_not s (fun p => p ∈ B)]
    have h₁ : ∑ p ∈ s with p ∈ B, b p ≤ 1 / 4 := by
      calc
        _ = ∑ p ∈ s with p ∈ B, w p / L :=
          sum_congr rfl fun p hp => if_pos (mem_filter.mp hp).2
        _ = (∑ p ∈ s with p ∈ B, w p) / L := (sum_div _ _ _).symm
        _ ≤ (∑ p ∈ B, w p) / L :=
          div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
            (fun _ hp => (mem_filter.mp hp).2) (fun i _ _ => hw i)) hlp.le
        _ ≤ 1 / 4 := by rw [div_le_iff₀ hlp]; unfold L; linarith
    have h₂ : ∑ p ∈ s with p ∉ B, b p ≤ 1 / 4 := by
      rw [sum_congr rfl (show ∀ p ∈ s.filter (fun p => p ∉ B), b p = w p from
        fun p hp => if_neg (mem_filter.mp hp).2)]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
        (hB _ (disjoint_left.mpr fun _ hp => (mem_filter.mp hp).2)).le)
    linarith
  have haux : ∀ s : Finset ℕ, ordWt w s ≤ 2 * L ^ (s ∩ B).card := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rw [ordWt_rec]
      have hmain : ∀ p ∈ s, w p * ordWt w (s.erase p) ≤ b p * (2 * L ^ (s ∩ B).card) := by
        intro p hp
        refine (mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hp)) (hw p)).trans ?_
        rw [erase_inter]
        by_cases hp' : p ∈ B
        · have H := card_erase_add_one (mem_inter.mpr ⟨hp, hp'⟩)
          simp only [b, if_pos hp', ← H, pow_succ]
          field_simp
          linarith
        · simp [b, hp']
      have ht := sum_le_sum hmain
      rw [← sum_mul] at ht
      have hu := ht.trans (mul_le_mul_of_nonneg_right (hb s) (by positivity))
      linarith [one_le_pow₀ hl (n := (s ∩ B).card)]
  exact ⟨2 * L ^ B.card, by positivity, fun s => (haux s).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (card_le_card inter_subset_right)) (by norm_num))⟩

lemma fee_summable {δ : ℝ} (hδ : 0 < δ) : Summable (fee δ) := by
  unfold fee fwt
  apply Summable.mul_left
  rw [← summable_nat_add_iff 1]
  simp only [Nat.add_sub_cancel]
  exact Real.summable_nat_rpow.mpr (by linarith)

def errTr (s : Finset ℕ) (z : ℂ) : ℂ := ∑ t ∈ s.powerset, mixG t z

lemma errTr_insert {p : ℕ} {s : Finset ℕ} (hp : p ∉ s) (z : ℂ) :
    errTr (insert p s) z = errTr s z +
      (errTr s (((p-1:ℕ) : ℂ)*z) - errTr s (p*z)) := by
  unfold errTr
  rw [sum_powerset_insert hp, ← sum_sub_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun t ht => ?_)
  rw [mixG_insert (notMem_mono (mem_powerset.mp ht) hp)]
  rfl

lemma errTr_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, (∀ p ∈ s, 1 < p) →
      ∀ x : ℝ, 0 < x → ‖errTr s x‖ ≤ C * x ^ (-δ) := by
  obtain ⟨C, hC, hS⟩ := ordWt_bd (w := fee δ) (fun _ => by unfold fee fwt; positivity)
    (fee_summable hδ)
  refine ⟨16 * C, by positivity, fun s hs x hx => ?_⟩
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun t ht =>
    mixG_bound hδ hδ' (s := t) (fun p hp => hs p (mem_powerset.mp ht hp)) hx)).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS s) (by norm_num)) (by positivity)

end FibDensity
end

open OMA.S_oeis_a275976 Filter Finset
open scoped Topology
noncomputable section
namespace FibDensity

def atom (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ) * (p - 1 : ℝ))
def coeffT (s : Finset ℕ) : ℝ := ∏ p ∈ s, atom p
def mainT : ℝ := zeta 2 * zeta 3 / zeta 6

lemma zSeries {s : ℕ} (hs : 1 < s) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ s) (zeta s) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) := by
    simpa only [Real.rpow_natCast_mul, Real.rpow_natCast] using
      Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < s by exact_mod_cast hs)
  have h' := (summable_nat_add_iff 1).mpr h
  rw [← hasSum_nat_add_iff' 1]
  simpa [zeta, zero_pow (show s ≠ 0 by omega)] using h'.hasSum

lemma zPos {s : ℕ} (hs : 1 < s) : 0 < zeta s := by
  rw [← (zSeries hs).tsum_eq]
  exact ((zSeries hs).summable.tsum_pos (fun _ => by positivity) 1 (by simp))

lemma mainT_pos : 0 < mainT :=
  div_pos (mul_pos (zPos (by decide)) (zPos (by decide))) (zPos (by decide))

lemma zEuler {s : ℕ} (hs : 1 < s) :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, (1 - 1 / (p:ℝ) ^ s)⁻¹)
      atTop (𝓝 (zeta s)) := by
  let f : ℕ →*₀ ℝ := {
    toFun := fun n => 1 / (n : ℝ) ^ s
    map_zero' := by simp [zero_pow (show s ≠ 0 by omega)]
    map_one' := by simp
    map_mul' := by intros; simp [mul_pow, mul_comm] }
  have hf : HasSum f (zeta s) := zSeries hs
  have h := EulerProduct.eulerProduct_completely_multiplicative hf.summable.norm
  rwa [hf.tsum_eq] at h

lemma atom_id {p : ℕ} (hp : p.Prime) :
    atom p = ((1 - 1 / (p:ℝ) ^ 2)⁻¹ * (1 - 1 / (p:ℝ) ^ 3)⁻¹) /
      (1 - 1 / (p:ℝ) ^ 6)⁻¹ := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have hx (i : ℕ) (hi : i ≠ 0) : 0 < (p:ℝ) ^ i - 1 := sub_pos.mpr (one_lt_pow₀ hp' hi)
  have h2 := hx 2 (by decide)
  have h3 := hx 3 (by decide)
  have h1 := sub_pos.mpr hp'
  unfold atom
  have sub_div_self_eq {a : ℝ} (ha : a ≠ 0) : (a - 1) / a = 1 - 1 / a := by rw [sub_div, div_self ha]
  rw [div_inv_eq_mul, ← sub_div_self_eq (by positivity : (p:ℝ)^2 ≠ 0),
    ← sub_div_self_eq (by positivity : (p:ℝ)^3 ≠ 0),
    ← sub_div_self_eq (by positivity : (p:ℝ)^6 ≠ 0)]
  field_simp
  ring

lemma coeffT_limit : Tendsto (fun n : ℕ => coeffT n.primesBelow) atTop (𝓝 mainT) := by
  have h := ((zEuler (s := 2) (by decide)).mul (zEuler (s := 3) (by decide))).div
    (zEuler (s := 6) (by decide)) (zPos (by decide)).ne'
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply]
  rw [← prod_mul_distrib, ← prod_div_distrib]
  exact prod_congr rfl fun p hp => (atom_id (Nat.mem_primesBelow.mp hp).2).symm

def totP (s : Finset ℕ) (n : ℕ) : ℝ :=
  (n:ℝ) * ∏ p ∈ s with p ∣ n, (1 - (p:ℝ)⁻¹)

lemma totP_all {n N : ℕ} (hn : 0 < n) (hlt : n < N) :
    totP N.primesBelow n = Nat.totient n := by
  have h : N.primesBelow.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2,h.2,hn.ne'⟩,
      fun h => ⟨⟨lt_of_le_of_lt (Nat.le_of_dvd hn h.2.1) hlt, h.1⟩, h.2.1⟩⟩
  unfold totP
  rw [h]
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hq
  exact hq.symm

lemma totP_mul {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) {p : ℕ}
    (hp : p.Prime) (hp' : p ∉ s) (n : ℕ) : totP s (p*n) = p * totP s n := by
  have h : s.filter (fun q => q ∣ p*n) = s.filter (fun q => q ∣ n) := by
    refine filter_congr fun q hq => ?_
    have hne : q ≠ p := by rintro rfl; contradiction
    rw [(hs q hq).dvd_mul, Nat.prime_dvd_prime_iff_eq (hs q hq) hp, or_iff_right hne]
  unfold totP
  rw [h, Nat.cast_mul, mul_assoc]

lemma totP_new {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) {p : ℕ}
    (hp : p.Prime) (hp' : p ∉ s) (n : ℕ) :
    totP (insert p s) (p*n) = (p - 1 : ℕ) * totP s n := by
  have h : totP (insert p s) (p*n) = (1 - (p:ℝ)⁻¹) * totP s (p*n) := by
    unfold totP
    rw [filter_insert, if_pos (dvd_mul_right p n), prod_insert (by simp [hp'])]
    ring
  rw [h, totP_mul hs hp hp', Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hne : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

def lapP (s : Finset ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.exp (-(x * totP s n))

def valP (s : Finset ℕ) (x : ℝ) : ℝ := coeffT s / x + (errTr s x).re

lemma geom_lap {x : ℝ} (hx : 0 < x) :
    HasSum (lapP ∅ x) (valP ∅ x) := by
  rw [← hasSum_nat_add_iff' 1]
  have h0 : ∀ n : ℕ, lapP ∅ x (n+1) = Real.exp (-x) * Real.exp (-x) ^ n := by
    intro n
    simp only [lapP, Nat.succ_ne_zero, if_false, totP, filter_empty, prod_empty, mul_one,
      Nat.cast_add, Nat.cast_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have h1 : valP ∅ x - ∑ i ∈ range 1, lapP ∅ x i =
      Real.exp (-x) * (1 - Real.exp (-x))⁻¹ := by
    have hg : remG (x : ℂ) = ↑((Real.exp x - 1)⁻¹ - x⁻¹) := by
      simp [remG, Complex.ofReal_exp]
    simp only [valP, coeffT, errTr, powerset_empty, sum_singleton, mixG_nil, hg,
      Complex.ofReal_re, prod_empty, sum_range_one, lapP, if_true, sub_zero]
    rw [Real.exp_neg]
    have hx' : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    rw [show 1 - (Real.exp x)⁻¹ = (Real.exp x - 1) / Real.exp x by
      rw [sub_div, div_self (Real.exp_pos _).ne', one_div]]
    field_simp
    ring
  simp_rw [h0,h1]
  exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr
    (by linarith : -x < 0))).mul_left _

lemma valP_ins {s : Finset ℕ} {p : ℕ} (hp : Nat.Prime p) (hps : p ∉ s) {x : ℝ} (hx : 0 < x) :
    valP (insert p s) x = valP s x + (valP s ((p-1:ℕ)*x) - valP s (p*x)) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have h1 := sub_pos.mpr hp'
  unfold valP coeffT
  rw [prod_insert hps, errTr_insert hps]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.add_re, Complex.sub_re]
  simp only [atom, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  field_simp
  ring

lemma lapP_sum {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {x : ℝ} (hx : 0 < x) :
    HasSum (lapP s x) (valP s x) := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact geom_lap hx
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hp0 := hp.pos
    have hp1 : 0 < p - 1 := by have := hp.one_lt; omega
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    let a := ((p - 1 : ℕ):ℝ) * x
    let b := (p:ℝ) * x
    let f := fun n => lapP (insert p s) x n - lapP s x n
    have hval : HasSum f (valP s a - valP s b) := by
      have hi : Function.Injective (fun n : ℕ => p * n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h
      have h₀ : ∀ n ∉ Set.range (fun n : ℕ => p*n), f n = 0 := by
        intro n hn
        have hnp : ¬ p ∣ n := fun h => hn (by obtain ⟨m,rfl⟩ := h; exact ⟨m,rfl⟩)
        simp [f, lapP, totP, filter_insert, hnp]
      rw [← hi.hasSum_iff h₀]
      have hfun : f ∘ (fun n : ℕ => p*n) = fun n => lapP s a n - lapP s b n := by
        ext1 n
        simp only [Function.comp_apply, f, lapP, totP_mul hs' hp hps, totP_new hs' hp hps,
          mul_eq_zero, hp.ne_zero, false_or, a,b]
        rw [mul_left_comm x, ← mul_assoc, mul_left_comm x, ← mul_assoc]
      rw [hfun]
      exact (ih hs' (show 0 < a by unfold a; positivity)).sub
        (ih hs' (show 0 < b by unfold b; positivity))
    rw [valP_ins hp hps hx]
    simpa only [f, add_sub_cancel] using (ih hs' hx).add hval

/-- Uniform, smoothed mean-value estimate with an arbitrarily small power loss. -/
theorem laplace_totient {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n) →
      ∑ n ∈ s, Real.exp (-(x * (Nat.totient n : ℝ))) ≤ mainT / x + C * x ^ (-δ) := by
  obtain ⟨C,hC,h⟩ := errTr_bound hδ hδ'
  refine ⟨C,hC, fun x hx s hs => ?_⟩
  refine ge_of_tendsto ((coeffT_limit.div_const x).add_const (C * x ^ (-δ))) ?_
  filter_upwards [eventually_gt_atTop (s.sup id)] with N hN
  let P := N.primesBelow
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have hsum := lapP_sum hP hx
  calc
    _ = ∑ n ∈ s, lapP P x n := by
      refine sum_congr rfl fun n hn => ?_
      rw [lapP, if_neg (hs n hn).ne', totP_all (hs n hn)
        (lt_of_le_of_lt (show n ≤ s.sup id from le_sup (f := id) hn) hN)]
    _ ≤ valP P x := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (by intros; unfold lapP; split <;> positivity)
    _ ≤ _ := add_le_add le_rfl ((le_abs_self _).trans
      ((Complex.abs_re_le_norm _).trans (h P (fun p hp => (hP p hp).one_lt) x hx)))

end FibDensity
end

open OMA.S_oeis_a275976 Filter Finset
open scoped Topology
noncomputable section
namespace FibDensity

lemma exp_pow_bd {a u : ℝ} (ha : 0 < a) (ha' : a ≤ 2) (hu : 0 < u) :
    Real.exp (-u) ≤ 2 * u ^ (-a) := by
  rw [Real.exp_neg, Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  rcases le_total u 1 with h|h
  · have := Real.rpow_le_rpow_of_exponent_ge hu h ha.le
    rw [Real.rpow_zero] at this
    linarith [Real.add_one_le_exp u]
  · have := Real.rpow_le_rpow_of_exponent_le h ha'
    rw [Real.rpow_two] at this
    have h₂ := Real.pow_div_factorial_le_exp u hu.le 2
    norm_num at h₂
    linarith

lemma cmp_lap {u v b y : ℝ} (hu : 0 < u) (hu' : u ≤ v) (hb : |v - y| ≤ b)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Real.exp (-(t * v)) ≤ Real.exp (-(t * y)) + 2 * b * u ^ (-(1 + δ)) * t ^ (-δ) := by
  have he : (1 + t * (v - y)) * Real.exp (-(t * v)) ≤ Real.exp (-(t * y)) := by
    rw [add_comm]
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t * (v - y)))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hb' := (abs_nonneg _).trans hb
  have hx : -(v - y) ≤ b := (neg_le_abs _).trans hb
  have hpow := exp_pow_bd (a := 1+δ) (by linarith) (by linarith) (mul_pos ht hu)
  have he' := (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hu' ht.le))).trans hpow
  have hmul : t * b * Real.exp (-(t * v)) ≤ 2 * b * u ^ (-(1 + δ)) * t ^ (-δ) := by
    refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ t*b)).trans_eq ?_
    rw [Real.mul_rpow ht.le hu.le, show -(1+δ) = -1 + -δ by ring, Real.rpow_add ht,
      Real.rpow_neg_one]
    field_simp
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx ht.le)
    (Real.exp_pos (-(t * v))).le]

def ratioT := mainT / lgPhi

lemma lap_fib {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ (∀ n : ℕ, M ≤ n → 0 < wt n) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → ∀ B : ℕ,
      ∑ n ∈ Icc M B, Real.exp (-(t * wt n)) ≤ ratioT / t + K * t ^ (-δ) := by
  let η := δ / 6
  obtain ⟨A,c,hA,hc,h⟩ := growth (show 0 < η by dsimp [η]; positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  have hm := (hM M le_rfl).2
  have hw : ∀ n : ℕ, M ≤ n → 0 < wt n := by
    intro n hn
    have hp : 0 < n := hm.trans_le hn
    exact lt_of_lt_of_le (by positivity) (hM n hn).1.2.1
  refine ⟨M,hm,hw,?_⟩
  obtain ⟨L,hL,hbd⟩ := laplace_totient hδ hδ'
  let f := fun n : ℕ => (n : ℝ) ^ (-(1 + δ / 2))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hnon : ∀ n, 0 ≤ f n := fun n => by unfold f; positivity
  have hsum : 0 ≤ ∑' n, f n := tsum_nonneg hnon
  have hphi := lgPhi_pos
  let K := 2 * A * c ^ (-(1 + δ))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨L * lgPhi ^ (-δ) + K * (∑' n, f n), by positivity, fun t ht B => ?_⟩
  have ht' := mul_pos ht hphi
  have hcnd : ∀ n ∈ Icc M B, Real.exp (-(t * wt n)) ≤
      Real.exp (-(t * lgPhi * (n.totient : ℝ))) + K * f n * t ^ (-δ) := by
    intro n hn
    have hmn := (mem_Icc.mp hn).1
    obtain ⟨⟨he,hl,_⟩, hp⟩ := hM n hmn
    rw [mul_assoc t]
    refine (cmp_lap (by positivity) hl he ht hδ hδ').trans (add_le_add le_rfl ?_)
    have hp' : (1 : ℝ) ≤ (n:ℝ) := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < (n:ℝ) := by positivity
    have hu : (n:ℝ) ^ (η + (1-η)*(-(1+δ))) ≤ f n := by
      apply Real.rpow_le_rpow_of_exponent_le hp'
      dsimp [η]
      nlinarith
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hp0.le]
    calc
      _ = K * ((n:ℝ) ^ (η + (1-η)*(-(1+δ)))) * t ^ (-δ) := by
        unfold K
        rw [Real.rpow_add hp0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hK.le) (by positivity)
  refine (sum_le_sum hcnd).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum]
  refine (add_le_add (hbd _ ht' _ (fun n hn => hm.trans_le (mem_Icc.mp hn).1))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun i _ => hnon i)) hK.le)
      (by positivity : 0 ≤ t ^ (-δ)))).trans_eq ?_
  unfold ratioT
  rw [Real.mul_rpow ht.le hphi.le]
  field_simp
  ring

end FibDensity
end

open OMA.S_oeis_a275976 Filter Finset
open scoped Topology
noncomputable section
namespace FibDensity

lemma cost_sum {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasSum (fun n : ℕ => Real.exp (-(((n:ℝ)+1) * t * a)) / ((n:ℝ)+1)) (cost (t*a)) := by
  have hx : |Real.exp (-(t * a))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos ht ha)
  unfold cost
  convert Real.hasSum_pow_div_log_of_abs_lt_one hx using 1
  ext1 n
  rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  ring_nf

def coefX := zeta 2 * ratioT

lemma cost_bound {s P : Finset ℕ} (hwt : ∀ n ∈ s, 0 < wt n)
    (hp : ∀ p ∈ P, Nat.Prime p)
    {t K δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hL : ∀ u : ℝ, 0 < u →
      ∑ n ∈ s, Real.exp (-(u * wt n)) ≤ ratioT / u + K * u ^ (-δ)) :
    ∑ n ∈ s, cost (t * wt n) + ∑ p ∈ P, cost (t * Real.log p) ≤
      coefX / t + ((K + ∑ p ∈ P, 2 * (Real.log p) ^ (-δ)) *
        (∑' n : ℕ, ((n:ℝ)+1) ^ (-(1 + δ)))) * t ^ (-δ) := by
  let D := K + ∑ p ∈ P, 2 * (Real.log p) ^ (-δ)
  have hp' : ∀ p ∈ P, 0 < Real.log p := by
    intro p h
    exact Real.log_pos (by exact_mod_cast (hp p h).one_lt)
  have hv := hasSum_sum (fun n hn => cost_sum (hwt n hn) ht)
  have hq := hasSum_sum (fun p h => cost_sum (hp' p h) ht)
  have hz : HasSum (fun n : ℕ => 1 / ((n:ℝ)+1) ^ 2) (zeta 2) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n:ℝ) ^ 2) 1).mpr (zSeries (by decide))
    simpa using h
  have hd : Summable (fun n : ℕ => ((n:ℝ)+1) ^ (-(1 + δ))) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
      (show -(1+δ) < -1 by linarith))
  unfold coefX
  rw [mul_div_assoc]
  apply hasSum_le _ (hv.add hq) ((hz.mul_right (ratioT / t)).add ((hd.hasSum.mul_left D).mul_right _))
  intro n
  let y := (n : ℝ) + 1
  have hy : 0 < y := by dsimp [y]; positivity
  have hsum : ∑ p ∈ P, Real.exp (-(y * t * Real.log p)) ≤
      (∑ p ∈ P, 2 * (Real.log p) ^ (-δ)) * (y * t) ^ (-δ) := by
    rw [sum_mul]
    refine sum_le_sum fun p h => ?_
    have hlog := hp' p h
    refine (exp_pow_bd hδ (by linarith) (mul_pos (mul_pos hy ht) hlog)).trans_eq ?_
    rw [Real.mul_rpow (mul_pos hy ht).le hlog.le]
    ring
  rw [← sum_div, ← sum_div, ← add_div]
  refine (div_le_div_of_nonneg_right (add_le_add (hL _ (mul_pos hy ht)) hsum) hy.le).trans_eq ?_
  change (ratioT / (y*t) + K * (y*t) ^ (-δ) + _ * (y*t) ^ (-δ)) / y =
      1 / y ^ 2 * (ratioT / t) + D * y ^ (-(1 + δ)) * t ^ (-δ)
  dsimp [D]
  rw [Real.mul_rpow hy.le ht.le, neg_add, Real.rpow_add hy, Real.rpow_neg_one]
  field_simp
  ring

theorem upper_all {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ K : ℝ, ∀ X t : ℝ, 1 ≤ X → 0 < t →
      countF X ≤ Real.exp (t * Real.log X + coefX / t + K * t ^ (-δ)) := by
  obtain ⟨M,hM,hw,L,_,hL⟩ := lap_fib hδ hδ'
  obtain ⟨P,hP,he⟩ := encode M hM hw
  refine ⟨(L + ∑ p ∈ P, 2 * (Real.log p) ^ (-δ)) *
    (∑' n : ℕ, ((n:ℝ)+1) ^ (-(1 + δ))), fun X t hX ht => ?_⟩
  obtain ⟨B,hB⟩ := he X t hX ht
  refine hB.trans (Real.exp_le_exp.mpr ?_)
  rw [add_assoc, add_assoc (t * Real.log X)]
  exact add_le_add le_rfl (cost_bound (fun n hn => hw n (mem_Icc.mp hn).1)
    hP ht hδ hδ' (fun u hu => hL u hu B))

lemma coef_pos : 0 < coefX :=
  mul_pos (zPos (by decide)) (div_pos mainT_pos lgPhi_pos)

lemma coef_match : c = 2 * Real.sqrt coefX := by
  have h := zPos (s := 2) (by decide)
  have he : coefX = zeta 2 ^ 2 * (zeta 3 / zeta 6 / lgPhi) := by
    unfold coefX ratioT mainT
    ring
  change 2 * zeta 2 * Real.sqrt (zeta 3 / zeta 6 / lgPhi) = _
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le, mul_assoc]

theorem finish (e : ℝ) (he : 0 < e) :
    ∀ᶠ X : ℝ in atTop, countF X < Real.exp (c * Real.sqrt (Real.log X) + Real.log X ^ e) := by
  let δ := min e 1
  have hδ : 0 < δ := lt_min he (by norm_num)
  have hδ' : δ ≤ 1 := min_le_right _ _
  have hd : 0 < e - δ / 2 := by linarith [show δ ≤ e from min_le_left _ _]
  let a := Real.sqrt coefX
  have ha : 0 < a := Real.sqrt_pos.2 coef_pos
  obtain ⟨K,hK⟩ := upper_all hδ hδ'
  have htend := (tendsto_rpow_atTop hd).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), htend.eventually
    (eventually_gt_atTop (K * a ^ (-δ)))] with X hX hbig
  have hy := Real.log_pos hX
  let y := Real.sqrt (Real.log X)
  have hy' : 0 < y := Real.sqrt_pos.2 hy
  have ht := div_pos ha hy'
  refine lt_of_le_of_lt (hK X _ hX.le ht) (Real.exp_lt_exp.mpr ?_)
  have h₁ : a / y * Real.log X + coefX / (a / y) = c * y := by
    have hA : coefX = a^2 := (Real.sq_sqrt coef_pos.le).symm
    have hY : Real.log X = y^2 := (Real.sq_sqrt hy.le).symm
    rw [coef_match]
    change _ = 2 * a * y
    rw [hA, hY]
    field_simp
    ring
  rw [h₁]
  refine add_lt_add_right ?_ _
  have hdv : (a / y) ^ (-δ) = a ^ (-δ) * (Real.log X) ^ (δ / 2) := by
    rw [Real.div_rpow ha.le hy'.le, Real.rpow_neg hy'.le, div_inv_eq_mul]
    dsimp [y]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le, show (1:ℝ) / 2 * δ = δ / 2 by ring]
  rw [hdv, ← mul_assoc]
  change K * a ^ (-δ) < (Real.log X) ^ (e - δ/2) at hbig
  refine (mul_lt_mul_of_pos_right hbig (show 0 < (Real.log X) ^ (δ / 2) by positivity)).trans_eq ?_
  rw [← Real.rpow_add hy, sub_add_cancel]

end FibDensity
end

theorem OMA.solution : type_of% @OMA.S_oeis_a275976.main := FibDensity.finish
