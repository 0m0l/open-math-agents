import OMAReductions.R_mo_461219_R2
import Mathlib
-- Credit: @jdehorty
-- Source: Justin Dehorty, https://doi.org/10.5281/zenodo.25229233

section
-- MO461219.Statement




/-!
MathOverflow 461219. The original statement is a proposition, not an axiom.
The project proves a reduction to two neighboring divisor sums.
-/

namespace MO461219

/-- Exact target, including natural subtraction and the strict lower bound. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 1 < n →
    (Nat.totient (2 * n ^ 2) ∣ ∑ d ∈ (4 * n ^ 2 - 1).divisors, d) →
    (2 * n - 1).Prime

/-- Sum of the positive divisors, including the input itself. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

theorem totient_identity {n : ℕ} (hn : 1 < n) :
    Nat.totient (2 * n ^ 2) = n * Nat.totient (2 * n) := by
  have h := Nat.totient_gcd_mul_totient_mul n (2 * n)
  rw [Nat.gcd_eq_left (dvd_mul_left n 2), show n * (2 * n) = 2 * n ^ 2 by ring] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (show 0 < n by omega))
  exact h.trans (by ring)

theorem neighbors_coprime {n : ℕ} (hn : 1 < n) :
    Nat.Coprime (2 * n - 1) (2 * n + 1) := by
  rw [show 2 * n + 1 = 2 + (2 * n - 1) by omega, Nat.coprime_add_self_right,
    Nat.coprime_two_right]
  exact ⟨n - 1, by omega⟩

theorem sigma_identity {n : ℕ} (hn : 1 < n) :
    sigma (4 * n ^ 2 - 1) = sigma (2 * n - 1) * sigma (2 * n + 1) := by
  have hf : 4 * n ^ 2 - 1 = (2 * n - 1) * (2 * n + 1) := by
    calc
      4 * n ^ 2 - 1 = (2 * n) ^ 2 - 1 ^ 2 := by
        rw [one_pow, show 4 * n ^ 2 = (2 * n) ^ 2 by ring]
      _ = (2 * n - 1) * (2 * n + 1) := by rw [Nat.sq_sub_sq, Nat.mul_comm]
  rw [hf]
  exact (neighbors_coprime hn).sum_divisors_mul

/-- This equivalence leaves the central primality implication open. -/
theorem conjecture_iff_neighbors :
    Conjecture ↔ ∀ n : ℕ, 1 < n →
      (n * Nat.totient (2 * n) ∣ sigma (2 * n - 1) * sigma (2 * n + 1)) →
      (2 * n - 1).Prime := by
  unfold Conjecture
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  change (Nat.totient (2 * n ^ 2) ∣ sigma (4 * n ^ 2 - 1) → _) ↔ _
  rw [totient_identity hn, sigma_identity hn]

end MO461219

end

section
-- MO461219.Valuations


/-!
# Prime requirements and sources

A prime branch splits off its center. For the totient we factor the
remaining p - 1 exactly once per distinct prime p. The factors of a
predecessor are not themselves replaced by their predecessors.
-/

namespace MO461219

open Finset

/-- The checked hypothesis in neighboring form. -/
def Covered (n : ℕ) : Prop :=
  n * (2 * n).totient ∣ sigma (2 * n - 1) * sigma (2 * n + 1)

/-- All the requirements for ℓ, with natural subtraction in the repeated part. -/
def demand (n ℓ : ℕ) : ℕ :=
  n.factorization ℓ + ((2 * n).factorization ℓ - 1) +
    ∑ p ∈ (2 * n).primeFactors, (p - 1).factorization ℓ

/-- One divisor sum, for an exact prime power. -/
def block (q e : ℕ) : ℕ := ∑ i ∈ range (e + 1), q ^ i

/-- The contribution of all exact prime powers in m. -/
def supply (m ℓ : ℕ) : ℕ :=
  ∑ q ∈ m.primeFactors, (block q (m.factorization q)).factorization ℓ

theorem block_pos (q e : ℕ) : 0 < block q e :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

theorem sigma_pos {m : ℕ} (hm : 0 < m) : 0 < sigma m := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_pos_iff.mpr hm

theorem sigma_mul {a b : ℕ} (h : a.Coprime b) :
    sigma (a * b) = sigma a * sigma b := h.sum_divisors_mul

theorem sigma_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) : sigma (q ^ e) = block q e := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_one_apply_prime_pow hq

theorem sigma_prime {q : ℕ} (hq : q.Prime) : sigma q = q + 1 := by
  simpa [block, sum_range_succ, add_comm] using sigma_prime_pow hq 1

theorem sigma_blocks {m : ℕ} (hm : 0 < m) :
    sigma m = ∏ q ∈ m.primeFactors, block q (m.factorization q) :=
  Nat.sum_divisors hm.ne'

theorem supply_eq {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    (sigma m).factorization ℓ = supply m ℓ := by
  rw [sigma_blocks hm, Nat.factorization_prod_apply (fun q _ => (block_pos q _).ne')]
  rfl

theorem predecessor_formula {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    m.totient.factorization ℓ =
      m.factorization ℓ - 1 + ∑ p ∈ m.primeFactors, (p - 1).factorization ℓ := by
  have hpred : ∀ p ∈ m.primeFactors, p - 1 ≠ 0 := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    omega
  rw [Nat.totient_eq_prod_factorization hm.ne', Nat.prod_factorization_eq_prod_primeFactors,
    Nat.factorization_prod_apply (fun p hp =>
      mul_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero) (hpred p hp))]
  trans ∑ p ∈ m.primeFactors,
    ((p ^ (m.factorization p - 1)).factorization ℓ + (p - 1).factorization ℓ)
  · refine sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
      (hpred p hp), Finsupp.add_apply]
  rw [sum_add_distrib]
  congr 1
  rw [sum_eq_single ℓ]
  · by_cases hℓ : ℓ.Prime
    · exact Nat.factorization_pow_self hℓ
    · simp [Nat.factorization_eq_zero_of_not_prime _ hℓ]
  · intro p hp hne
    simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hp).factorization, hne]
  · intro hℓ
    have hz : m.factorization ℓ = 0 := by
      exact not_ne_iff.mp (fun h => hℓ (Finsupp.mem_support_iff.mpr h))
    simp [hz]

theorem demand_eq {n : ℕ} (hn : 0 < n) (ℓ : ℕ) :
    (n * (2 * n).totient).factorization ℓ = demand n ℓ := by
  have hm : 0 < 2 * n := by omega
  rw [Nat.factorization_mul hn.ne' (Nat.totient_pos.mpr hm).ne', Finsupp.add_apply,
    predecessor_formula hm, demand, add_assoc]

/-- Every prime is checked with full multiplicity, allowing split supply. -/
theorem covered_iff {n : ℕ} (hn : 1 < n) :
    Covered n ↔ ∀ ℓ : ℕ, ℓ.Prime →
      demand n ℓ ≤ supply (2 * n - 1) ℓ + supply (2 * n + 1) ℓ := by
  have hm : 0 < 2 * n := by omega
  have hl : 0 < 2 * n - 1 := by omega
  have hr : 0 < 2 * n + 1 := by omega
  have hpos : 0 < n := by omega
  have hs := (sigma_pos hl).ne'
  have ht := (sigma_pos hr).ne'
  rw [Covered, ← Nat.factorization_le_iff_dvd
    (mul_ne_zero hpos.ne' (Nat.totient_pos.mpr hm).ne') (mul_ne_zero hs ht)]
  simp_rw [← demand_eq hpos, ← supply_eq hl, ← supply_eq hr,
    Nat.factorization_mul hs ht]
  constructor
  · exact fun h ℓ _ => h ℓ
  · intro h ℓ
    by_cases hp : ℓ.Prime
    · exact h ℓ hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

theorem conjecture_iff_deficit :
    Conjecture ↔ ∀ n : ℕ, 1 < n → ¬ (2 * n - 1).Prime →
      ∃ ℓ : ℕ, ℓ.Prime ∧ supply (2 * n - 1) ℓ + supply (2 * n + 1) ℓ < demand n ℓ := by
  rw [conjecture_iff_neighbors]
  constructor
  · intro h n hn hc
    have hd : ¬ Covered n := fun H => hc (h n hn H)
    rw [covered_iff hn] at hd
    push Not at hd
    exact hd
  · intro h n hn hd
    by_contra hc
    obtain ⟨ℓ, hp, hlt⟩ := h n hn hc
    exact (not_le_of_gt hlt) ((covered_iff hn).mp hd ℓ hp)

end MO461219

end

section
-- MO461219.Branches


/-!
# Transferring a divisibility constraint

Carry the offset from every center dot. A filled level acts as x ↦ kx + 1,
whereas a level with k identical copies acts as x ↦ kx. We only require
the arithmetic of a valid expansion, so the choice of fold cap is irrelevant.
-/

namespace MO461219

open Finset

/-- Evaluate the affine maps from a rosette prefix, outermost first.
The two coordinates are the number of copies and the number of extra dots. -/
def expand : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (k, c) :: rest, x => k * expand rest x + c

theorem expand_affine (path : List (ℕ × ℕ)) (x : ℕ) :
    expand path x = (path.map Prod.fst).prod * x + expand path 0 := by
  induction path with
  | nil => simp [expand]
  | cons level path ih =>
    rcases level with ⟨k, c⟩
    simp only [List.map_cons, List.prod_cons, expand, ih]
    ring

/-- A divisor at depth h transfers to a residue at the root. -/
theorem expand_mod {d x : ℕ} (path : List (ℕ × ℕ)) (h : d ∣ x) :
    expand path x ≡ expand path 0 [MOD d] := by
  rw [expand_affine path x]
  simpa using ((Nat.modEq_zero_iff_dvd.mpr h).mul_left
    (path.map Prod.fst).prod).add_right (expand path 0)

/-- A factor in a deeper predecessor need not divide the first predecessor.
The example is 59 = 1 + 2(1 + 4(1 + 6 · 1)). -/
theorem nested_example : expand [(2, 1), (4, 1), (6, 1)] 1 = 59 ∧
    3 ∣ 7 - 1 ∧ 7 ∣ 29 - 1 ∧ 29 ∣ 59 - 1 ∧ ¬ 3 ∣ 59 - 1 := by decide

theorem block_identity {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    (q - 1) * block q e + 1 = q ^ (e + 1) := by
  induction e with
  | zero => simp [block, Nat.sub_add_cancel hq]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _,
      mul_add, add_right_comm, ih]
    conv_lhs => lhs; rw [← one_mul (q ^ (e + 1))]
    rw [← add_mul, Nat.add_sub_of_le hq, ← pow_succ']

/-- An exact test, including when a required prime divides q - 1. -/
theorem block_dvd_iff {q : ℕ} (hq : 1 < q) (e d : ℕ) :
    d ∣ block q e ↔ q ^ (e + 1) ≡ 1 [MOD (q - 1) * d] := by
  rw [← block_identity hq.le, Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega),
    Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left (by omega)]

theorem block_dvd_iff_coprime {q d : ℕ} (hq : 1 < q) (e : ℕ)
    (hc : d.Coprime (q - 1)) :
    d ∣ block q e ↔ q ^ (e + 1) ≡ 1 [MOD d] := by
  rw [← block_identity hq.le, Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega),
    Nat.add_sub_cancel]
  exact ⟨fun h => dvd_mul_of_dvd_right h _, hc.dvd_of_dvd_mul_left⟩

theorem block_at_one {q d : ℕ} (h : q ≡ 1 [MOD d]) (e : ℕ) :
    block q e ≡ e + 1 [MOD d] := by
  induction e with
  | zero => simp [block, Nat.ModEq.refl]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
    simpa only [one_pow] using ih.add (h.pow (e + 1))

/-- Any shared divisor, including a prime power, forces a cofactor relation.
Here A q^e is the lower neighbor and m = 2n. -/
theorem lower_transfer {A q e m d : ℕ} (hq : 1 ≤ q) (h : A * q ^ e + 1 = m)
    (hm : d ∣ m) (hs : d ∣ block q e) : d ∣ A + q := by
  have hi : A * ((q - 1) * block q e) + (A + q) = m * q := by
    rw [← h, add_mul, one_mul, mul_assoc, ← pow_succ, ← block_identity hq, mul_add,
      mul_one, add_assoc]
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)).mp
    (hi.symm ▸ dvd_mul_of_dvd_left hm q)

/-- The sign of the cofactor congruence reverses for the upper neighbor. -/
theorem upper_transfer {A q e m d : ℕ} (hq : 1 ≤ q) (h : A * q ^ e = m + 1)
    (hm : d ∣ m) (hs : d ∣ block q e) : A ≡ q [MOD d] := by
  have hi : A * ((q - 1) * block q e) + A = m * q + q := by
    simpa only [mul_one, mul_add, pow_succ, ← mul_assoc] using
      congrArg (fun z => A * z) (block_identity hq e) |>.trans
        (by rw [pow_succ, ← mul_assoc, h, add_mul, one_mul])
  have left : d ∣ A * ((q - 1) * block q e) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _
  have right : d ∣ m * q := dvd_mul_of_dvd_left hm q
  exact Nat.ModEq.add_left_cancel ((Nat.modEq_zero_iff_dvd.mpr left).trans
    (Nat.modEq_zero_iff_dvd.mpr right).symm) (by rw [hi])

end MO461219

end

section
-- MO461219.TwoPart



/-!
# The power of two in a divisor sum

The exceptional prime blocks are Mersenne primes to the first power.
Their excess factors have a telescoping upper bound.
-/

namespace MO461219

open Finset

def twoPart (x : ℕ) := 2 ^ x.factorization 2

theorem twoPart_pos (x : ℕ) : 0 < twoPart x := Nat.ordProj_pos x 2

theorem twoPart_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    twoPart (a * b) = twoPart a * twoPart b :=
  Nat.ordProj_mul 2 ha.ne' hb.ne'

theorem twoPart_le {x : ℕ} (hx : 0 < x) : twoPart x ≤ x :=
  Nat.ordProj_le 2 hx.ne'

theorem twoPart_gap {x : ℕ} (hx : 0 < x) (h : twoPart x ≠ x) :
    3 * twoPart x ≤ x := by
  let t := x / twoPart x
  have ht : 0 < t := Nat.ordCompl_pos 2 hx.ne'
  have ho : ¬2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hx.ne'
  have he : twoPart x * t = x := Nat.ordProj_mul_ordCompl_eq_self x 2
  have ht1 : t ≠ 1 := fun hh => h (by simpa [hh] using he)
  calc
    _ ≤ t * twoPart x := Nat.mul_le_mul_right _ (by omega)
    _ = x := by rw [mul_comm, he]

theorem block_bound {q : ℕ} (hq : 1 < q) (e : ℕ) :
    (q - 1) * block q e < q * q ^ e := by
  rw [← pow_succ', ← block_identity hq.le]
  omega

theorem block_geometric_bound {q b : ℕ} (hb : 2 ≤ b) (hq : b ≤ q) (e : ℕ) :
    (b - 1) * block q e < b * q ^ e := by
  have hle : q ^ e ≤ block q e := by
    rw [block, sum_range_succ]
    exact Nat.le_add_left _ _
  have h := block_bound (show 1 < q by omega) e
  have hdiff' := Nat.mul_le_mul_right (block q e - q ^ e) hq
  have h1 : q - 1 + 1 = q := by omega
  have h2 : b - 1 + 1 = b := by omega
  have h3 : block q e - q ^ e + q ^ e = block q e := by omega
  nlinarith only [h, hdiff', congrArg (· * block q e) h1, congrArg (· * block q e) h2,
    congrArg (b * ·) h3, congrArg (q * ·) h3]

theorem block_odd_index (q s : ℕ) :
    block q (2 * s + 1) = (q + 1) * block (q ^ 2) s := by
  induction s with
  | zero => simp [block, sum_range_succ, add_comm]
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by omega,
      show block q (2 * s + 1 + 1 + 1) =
        block q (2 * s + 1 + 1) + q ^ (2 * s + 1 + 1 + 1) from sum_range_succ _ _,
      show block q (2 * s + 1 + 1) =
        block q (2 * s + 1) + q ^ (2 * s + 1 + 1) from sum_range_succ _ _,
      show block (q ^ 2) (s + 1) = block (q ^ 2) s + (q ^ 2) ^ (s + 1)
        from sum_range_succ _ _, ih, ← pow_mul, show 2 * (s + 1) = 2 * s + 1 + 1 by omega,
      pow_succ q (2 * s + 1 + 1)]
    ring

theorem block_gt_one {q e : ℕ} (hq : 0 < q) (he : 0 < e) : 1 < block q e := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
  have := block_pos q e
  have := Nat.pow_pos hq (n := e + 1)
  omega

theorem block_even_length {q e a : ℕ} (hq : Odd q) (he : 0 < e)
    (h : block q e ∣ 2 ^ a) : Odd e := by
  have h1 : q ≡ 1 [MOD 2] := Nat.odd_iff.mp hq
  have ht := block_at_one h1 e
  have hgt := block_gt_one (show 0 < q by have := Nat.odd_iff.mp hq; omega) he
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hb0 : b ≠ 0 := by intro H; rw [H, pow_zero] at hb; omega
  have h2 : 2 ∣ block q e := hb.symm ▸ dvd_pow_self _ hb0
  have he2 := Nat.modEq_zero_iff_dvd.mp (ht.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
  rw [Nat.odd_iff]
  omega

theorem pure_block {q e : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (he : 0 < e)
    (h : twoPart (block q e) = block q e) :
    e = 1 ∧ ∃ a : ℕ, 2 ≤ a ∧ q + 1 = 2 ^ a := by
  have hd : block q e ∣ 2 ^ (block q e).factorization 2 := dvd_of_eq h.symm
  obtain ⟨s, hs⟩ := block_even_length hq he hd
  rw [show e = 2 * s + 1 by omega, block_odd_index] at hd
  have hd1 := dvd_trans (dvd_mul_right _ _) hd
  have hd2 := dvd_trans (dvd_mul_left _ _) hd
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
  refine ⟨?_, a, ?_, ha⟩
  · by_contra hn
    obtain ⟨r, hr⟩ := block_even_length (show Odd (q ^ 2) from hq.pow) (show 0 < s by omega) hd2
    rw [show s = 2 * r + 1 by omega, block_odd_index] at hd2
    have hd3 := dvd_trans (dvd_mul_right _ _) hd2
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd3
    have hb2 : 2 ≤ b := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [← hb]
      nlinarith
    have h4 : 4 ∣ q ^ 2 + 1 := hb.symm ▸ pow_dvd_pow 2 hb2
    obtain ⟨v,hv⟩ := hq
    obtain ⟨z,hz⟩ := h4
    rw [hv, show (2 * v + 1) ^ 2 + 1 = 4 * (v ^ 2 + v) + 2 by ring] at hz
    omega
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [← ha]; omega)

end MO461219

end

section
-- MO461219.Mersenne


/-!
# Simultaneous bound for the Mersenne factors

For an odd exponent a ≥ 3, (2^a - 1) contributes weight 2^a/(2^a - 1).
Use the sum of the missing fractions to control the whole product.
Their sum for a ≥ b, with step two, is at most 4/(3 · 2^b).
-/

namespace MO461219

open Finset

/-- Weight of a potential exceptional prime. In particular 3 and 7 retain
their weights even when they occur with higher exponent. -/
def weight (q : ℕ) := if twoPart (q + 1) = q + 1 then q + 1 else q

theorem le_weight (q : ℕ) : q ≤ weight q := by unfold weight; split <;> omega

theorem weight_upper (q : ℕ) : weight q ≤ q + 1 := by unfold weight; split <;> omega

theorem odd_mersenne_exp {q a : ℕ} (hq : q.Prime) (h : 3 < q) (ha : q + 1 = 2 ^ a) :
    Odd a := by
  rcases Nat.even_or_odd a with he | ho
  · obtain ⟨b, hb⟩ := he
    have hv : 2 ∣ a := ⟨b, by omega⟩
    have hd : 3 ∣ q := by
      have := Nat.pow_sub_one_dvd_pow_sub_one 2 hv
      rw [← ha, Nat.add_sub_cancel] at this
      exact this
    have := (Nat.dvd_prime hq).mp hd
    omega
  · exact ho

/-- Induct over the actual primes, skipping all indices that are absent. -/
theorem weight_tail (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (b : ℕ) (hb : Odd b)
    (hb3 : 3 ≤ b) (hmin : ∀ q ∈ s, weight q ≠ q → 2 ^ b ≤ q + 1) :
    (3 * 2 ^ b - 4) * (∏ q ∈ s, weight q) ≤ 3 * 2 ^ b * ∏ q ∈ s, q := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert q s hfirst ih =>
    have hout : q ∉ s := fun h => (lt_irrefl _) (hfirst q h)
    have hp := hs q (mem_insert_self _ _)
    have H := ih (fun x hx => hs _ (mem_insert_of_mem hx))
    rw [prod_insert hout, prod_insert hout]
    by_cases hw : weight q = q
    · rw [hw]
      have H' := H b hb hb3 (fun x hx => hmin _ (mem_insert_of_mem hx))
      simpa only [mul_left_comm] using Nat.mul_le_mul_left q H'
    have hq := hmin q (mem_insert_self _ _) hw
    obtain ⟨a, ha, ha'⟩ : ∃ a, q + 1 = 2 ^ a ∧ weight q = 2 ^ a := by
      unfold weight at hw ⊢
      split at hw
      · rename_i he
        rw [if_pos he]
        exact ⟨(q + 1).factorization 2, he.symm, he.symm⟩
      · contradiction
    have hab : b ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have h8 : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega)
    have haodd := odd_mersenne_exp hp (by omega) ha
    have H' : (3 * 2 ^ (a + 2) - 4) * (∏ x ∈ s, weight x) ≤
        3 * 2 ^ (a + 2) * ∏ x ∈ s, x := by
      apply H (a + 2) (by rw [Nat.odd_iff] at haodd ⊢; omega) (by omega)
      intro x hx hwx
      have hxq := hfirst x hx
      have hxp := hs x (mem_insert_of_mem hx)
      unfold weight at hwx
      split at hwx
      · rename_i he
        let c := (x + 1).factorization 2
        have hc : x + 1 = 2 ^ c := he.symm
        have ho := odd_mersenne_exp hxp (by omega) hc
        have hca := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (show 2 ^ a < 2 ^ c by omega)
        rw [hc]
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.odd_iff] at haodd ho
        omega
      · contradiction
    rw [pow_add, show 2 ^ 2 = 4 by decide] at H'
    let F := ∏ x ∈ s, weight x
    let G := ∏ x ∈ s, x
    have ht : (3 * 2 ^ a - 1) * F ≤ 3 * 2 ^ a * G := by
      rw [show 3 * (2 ^ a * 4) - 4 = 4 * (3 * 2 ^ a - 1) by omega,
          show 3 * (2 ^ a * 4) = 4 * (3 * 2 ^ a) by ring, mul_assoc, mul_assoc] at H'
      exact Nat.le_of_mul_le_mul_left H' (by decide)
    have hbig : (3 * 2 ^ a - 4) * (weight q * F) ≤ 3 * 2 ^ a * (q * G) := by
      have hnum : (3 * 2 ^ a - 4) * weight q ≤ q * (3 * 2 ^ a - 1) := by
        rw [ha']
        have h1 : 3 * 2 ^ a - 4 = 3 * q - 1 := by omega
        have h2 : 3 * 2 ^ a - 1 = 3 * q + 2 := by omega
        rw [h1, h2, ← ha]
        nlinarith only [congrArg (· * (q + 1)) (show 3 * q - 1 + 1 = 3 * q by omega)]
      rw [← mul_assoc]
      refine (Nat.mul_le_mul_right F hnum).trans ?_
      rw [mul_assoc]
      simpa only [mul_left_comm] using Nat.mul_le_mul_left q ht
    have h4 : 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb3
    have hGF : q * G ≤ weight q * F :=
      Nat.mul_le_mul (le_weight q) (prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => le_weight x))
    change (3 * 2 ^ b - 4) * (weight q * F) ≤ 3 * 2 ^ b * (q * G)
    have hswap := Nat.mul_le_mul_right (weight q * F - q * G)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hab)
    nlinarith only [hbig, hswap,
      congrArg (· * (weight q * F)) (show 3 * 2 ^ b - 4 + 4 = 3 * 2 ^ b by omega),
      congrArg (· * (weight q * F)) (show 3 * 2 ^ a - 4 + 4 = 3 * 2 ^ a by omega),
      congrArg (2 ^ b * ·) (Nat.sub_add_cancel hGF),
      congrArg (2 ^ a * ·) (Nat.sub_add_cancel hGF)]

theorem weight_bound (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (ho : ∀ q ∈ s, 3 ≤ q) :
    5 * (∏ q ∈ s, weight q) ≤ 8 * ∏ q ∈ s, q := by
  have h : 5 * (∏ q ∈ s.erase 3, weight q) ≤ 6 * ∏ q ∈ s.erase 3, q := by
    have hx : ∀ q ∈ s.erase 3, weight q ≠ q → 2 ^ 3 ≤ q + 1 := by
      intro q hq hw
      have ⟨hne, hm⟩ := mem_erase.mp hq
      have h3 := ho q hm
      unfold weight at hw
      split at hw
      · rename_i hh
        unfold twoPart at hh
        rw [← hh]
        apply Nat.pow_le_pow_right (by decide)
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (show 2 ^ 2 < 2 ^ (q + 1).factorization 2 by omega)
      · contradiction
    have ht := weight_tail (s.erase 3) (fun q hq => hs _ (mem_erase.mp hq).2)
      3 (by decide) (by decide) hx
    norm_num at ht
    omega
  by_cases h3 : 3 ∈ s
  · rw [← mul_prod_erase _ _ h3, ← mul_prod_erase s (fun q => q) h3,
      show weight 3 = 4 by decide +kernel]
    omega
  · rw [erase_eq_of_notMem h3] at h
    omega

end MO461219

namespace MO461219

open Finset

def allowance (q e : ℕ) := weight q * q ^ (e - 1)

theorem le_allowance {q e : ℕ} (he : 0 < e) : q ^ e ≤ allowance q e := by
  calc
    _ = q * q ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he]
    _ ≤ _ := Nat.mul_le_mul_right _ (le_weight q)

theorem pure_allowance {q e : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (he : 0 < e)
    (h : twoPart (block q e) = block q e) : twoPart (block q e) = allowance q e := by
  obtain ⟨rfl, _⟩ := pure_block hq hq3 he h
  rw [show block q 1 = q + 1 by simp [block, sum_range_succ, add_comm]] at h ⊢
  simp [allowance, weight, h]

theorem nonpure_allowance {q e : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (he : 0 < e)
    (h : twoPart (block q e) ≠ block q e) :
    12 * twoPart (block q e) < 5 * allowance q e ∧
    (q ≠ 5 → 8 * twoPart (block q e) < 3 * allowance q e) := by
  have hg := twoPart_gap (block_pos q e) h
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hu : 8 * twoPart (block q e) < 3 * allowance q e ∨ q = 5 := by
    by_cases h9 : 9 ≤ q
    · have ht := block_geometric_bound (by decide : 2 ≤ 9) h9 e
      have := le_allowance (q := q) he
      left; omega
    have hcase : q = 3 ∨ q = 5 ∨ q = 7 := by omega
    rcases hcase with rfl | rfl | rfl
    · have ht := block_bound (by decide : 1 < 3) e
      rw [show 3 ^ e = 3 * 3 ^ (e - 1) by rw [← pow_succ', Nat.sub_add_cancel he]] at ht
      rw [allowance, show weight 3 = 4 by decide +kernel]
      left; omega
    · exact .inr rfl
    · have ht := block_bound (by decide : 1 < 7) e
      rw [show 7 ^ e = 7 * 7 ^ (e - 1) by rw [← pow_succ', Nat.sub_add_cancel he]] at ht
      rw [allowance, show weight 7 = 8 by decide +kernel]
      left; omega
  rcases hu with hgood | rfl
  · omega
  · have ht := block_bound (by decide : 1 < 5) e
    have := le_allowance (q := 5) he
    omega

theorem block_allowance {q e : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (he : 0 < e) :
    twoPart (block q e) ≤ allowance q e := by
  by_cases h : twoPart (block q e) = block q e
  · exact (pure_allowance (hq.odd_of_ne_two (by omega)) h3 he h).le
  · have := (nonpure_allowance hq h3 he h).1
    omega

theorem allowance_bound {x : ℕ} (hx : Odd x) :
    5 * (∏ q ∈ x.primeFactors, allowance q (x.factorization q)) ≤ 8 * x := by
  have hx0 : x ≠ 0 := by have := Nat.odd_iff.mp hx; omega
  have hq : ∀ q ∈ x.primeFactors, 3 ≤ q := by
    intro q h
    have := (Nat.prime_of_mem_primeFactors h).two_le
    have hd := Nat.dvd_of_mem_primeFactors h
    have : q ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp hx; omega
    omega
  have hv := weight_bound x.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) hq
  have hx' : (∏ q ∈ x.primeFactors, q) * (∏ q ∈ x.primeFactors, q ^ (x.factorization q - 1)) = x := by
    rw [← prod_mul_distrib]
    refine Eq.trans (prod_congr rfl (g := fun q => q ^ x.factorization q) ?_)
      (Nat.prod_factorization_pow_eq_self hx0)
    intro q h
    have hp := Nat.prime_of_mem_primeFactors h
    rw [← pow_succ', Nat.sub_add_cancel
      (hp.factorization_pos_of_dvd hx0 (Nat.dvd_of_mem_primeFactors h))]
  unfold allowance
  rw [prod_mul_distrib, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ hv).trans_eq (by rw [mul_assoc, hx'])

end MO461219

end

section
-- MO461219.Allocation


/-!
# Allocation of whole prime powers between the two neighbors

Write m = 2n, L = σ(m - 1), U = σ(m + 1). Reduce L/m to c/r and U/m
to d/s. The factor m φ(m) divides 2 L U precisely when r s P divides
2 H c d, where H = rad(m) and P is the product of the prime predecessors.
If m has an odd prime factor, r and s must be coprime.
-/

namespace MO461219

/-- Numerator and denominator after cancelling a common factor. -/
def num (m L : ℕ) := L / Nat.gcd m L
def den (m L : ℕ) := m / Nat.gcd m L

def radical (m : ℕ) := ∏ p ∈ m.primeFactors, p
def predecessors (m : ℕ) := ∏ p ∈ m.primeFactors, (p - 1)

theorem radical_pos (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem den_dvd (m L : ℕ) : den m L ∣ m :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem den_pos {m : ℕ} (hm : 0 < m) (L : ℕ) : 0 < den m L :=
  Nat.pos_of_dvd_of_pos (den_dvd m L) hm

theorem reduced {m : ℕ} (hm : 0 < m) (L : ℕ) : (den m L).Coprime (num m L) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hm)

theorem den_mul (m L : ℕ) : den m L * L = m * num m L := by
  calc
    _ = den m L * (Nat.gcd m L * num m L) := by
      rw [num, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = _ := by rw [← mul_assoc, den, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem covered_scaled (n : ℕ) : Covered n ↔
    (2 * n) * (2 * n).totient ∣ 2 * (sigma (2 * n - 1) * sigma (2 * n + 1)) := by
  rw [mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  rfl

/-- Every center prime p requires at least 2v_p(m)-1 copies. For
p = 2 an odd center factor supplies the extra even predecessor. -/
theorem center_double {m L U : ℕ} (hm : 0 < m) (hL : 0 < L) (hU : 0 < U)
    (h : m * m.totient ∣ 2 * (L * U)) {p : ℕ} (hp : p.Prime)
    (he : p ≠ 2 ∨ ∃ q ∈ m.primeFactors, q ≠ 2) :
    2 * m.factorization p ≤ L.factorization p + U.factorization p + 1 := by
  have hval := (Nat.factorization_le_iff_dvd
    (mul_ne_zero hm.ne' (Nat.totient_pos.mpr hm).ne')
    (mul_ne_zero (by decide : 2 ≠ 0) (mul_ne_zero hL.ne' hU.ne'))).mpr h p
  rw [Nat.factorization_mul hm.ne' (Nat.totient_pos.mpr hm).ne',
    Nat.factorization_mul (by decide : 2 ≠ 0) (mul_ne_zero hL.ne' hU.ne'),
    Nat.factorization_mul hL.ne' hU.ne', Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, predecessor_formula hm] at hval
  have hpred : Nat.factorization 2 p ≤ ∑ q ∈ m.primeFactors, (q - 1).factorization p := by
    by_cases h2 : p = 2
    · subst p
      obtain ⟨q, hq, hq2⟩ := he.resolve_left (by simp)
      have hq' := Nat.prime_of_mem_primeFactors hq
      have := hq'.one_lt
      have hodd := Nat.odd_iff.mp (hq'.odd_of_ne_two hq2)
      rw [Nat.prime_two.factorization_self]
      exact (Nat.prime_two.factorization_pos_of_dvd (by omega : q - 1 ≠ 0)
        (by omega)).trans_le (Finset.single_le_sum (f := fun q => (q - 1).factorization 2)
          (fun _ _ => Nat.zero_le _) hq)
    · rw [Nat.factorization_eq_zero_of_not_dvd
        (show ¬ p ∣ 2 from fun hdiv => h2 ((Nat.dvd_prime Nat.prime_two).mp hdiv
          |>.resolve_left hp.ne_one))]
      exact Nat.zero_le _
  omega

/-- A prime of m may be split between L and U, but one side alone must
supply at least the entire exponent in m. At 2 we need the extra even
predecessor if m has an odd prime divisor, so powers of two are separated. -/
theorem whole_power {m L U : ℕ} (hm : 0 < m) (hL : 0 < L) (hU : 0 < U)
    (h : m * m.totient ∣ 2 * (L * U)) {p : ℕ} (hp : p.Prime)
    (he : p ≠ 2 ∨ ∃ q ∈ m.primeFactors, q ≠ 2) :
    p ^ m.factorization p ∣ L ∨ p ^ m.factorization p ∣ U := by
  have := center_double hm hL hU h hp he
  rw [hp.pow_dvd_iff_le_factorization hL.ne', hp.pow_dvd_iff_le_factorization hU.ne']
  omega

theorem den_prime_iff {m L p : ℕ} (hm : 0 < m) (hL : 0 < L) (hp : p.Prime) :
    p ∣ den m L ↔ ¬ p ^ m.factorization p ∣ L := by
  rw [hp.pow_dvd_iff_le_factorization hL.ne']
  have he : p ∣ den m L ↔ 0 < (den m L).factorization p := by
    simpa only [pow_one, Nat.succ_le_iff] using (hp.pow_dvd_iff_le_factorization (den_pos hm L).ne' (k := 1))
  rw [he, den, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hm.ne' hL.ne', Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

theorem den_coprime {m L U : ℕ} (hm : 0 < m) (hL : 0 < L) (hU : 0 < U)
    (h : m * m.totient ∣ 2 * (L * U)) (he : ∃ q ∈ m.primeFactors, q ≠ 2) :
    (den m L).Coprime (den m U) := by
  apply Nat.coprime_of_dvd
  intro p hp hl hu
  exact (whole_power hm hL hU h hp (.inr he)).elim
    ((den_prime_iff hm hL hp).mp hl) ((den_prime_iff hm hU hp).mp hu)

/-- The remaining test depends on the support of the center and the two
reduced fractions. No squarefree hypothesis is needed. -/
theorem fraction_iff {m : ℕ} (hm : 0 < m) (L U : ℕ) :
    m * m.totient ∣ 2 * (L * U) ↔
      den m L * den m U * predecessors m ∣
        2 * radical m * num m L * num m U := by
  let k := radical m * (den m L * den m U)
  have hk : 0 < k := Nat.mul_pos (radical_pos m) (Nat.mul_pos (den_pos hm L) (den_pos hm U))
  have hφ : m.totient * radical m = m * predecessors m :=
    Nat.totient_mul_prod_primeFactors m
  have lhs : k * (m * m.totient) = m ^ 2 * (den m L * den m U * predecessors m) := by
    calc
      _ = m * (den m L * den m U) * (m.totient * radical m) := by unfold k; ring
      _ = _ := by rw [hφ]; ring
  have rhs : k * (2 * (L * U)) = m ^ 2 * (2 * radical m * num m L * num m U) := by
    calc
      _ = 2 * radical m * (den m L * L) * (den m U * U) := by unfold k; ring
      _ = _ := by rw [den_mul, den_mul]; ring
  rw [← Nat.mul_dvd_mul_iff_left hk, lhs, rhs, Nat.mul_dvd_mul_iff_left (by positivity)]

end MO461219

end

section
-- MO461219.PowersOfTwo



/-!
# Powers of two

When both divisor sums have odd factors, one non-Mersenne block can
cost a factor 5/12, and the other costs at most 3/8 since the prime 5
cannot occur twice. This cancels the 8/5 in the simultaneous bound
and leaves a strict upper bound of 1/4.
-/

namespace MO461219

open Finset

/-- The weights are multiplied only once per prime, even for high exponents. -/
def budget (x : ℕ) := ∏ q ∈ x.primeFactors, allowance q (x.factorization q)

theorem twoPart_sigma {x : ℕ} (hx : 0 < x) :
    twoPart (sigma x) = ∏ q ∈ x.primeFactors, twoPart (block q (x.factorization q)) := by
  unfold twoPart
  rw [supply_eq hx, supply, prod_pow_eq_pow_sum]

theorem odd_block_facts {x q : ℕ} (hx : Odd x) (h : q ∈ x.primeFactors) :
    q.Prime ∧ 3 ≤ q ∧ 0 < x.factorization q := by
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  have hm := Nat.odd_iff.mp hx
  have hq : q ≠ 2 := by rintro rfl; omega
  have := hp.two_le
  exact ⟨hp, by omega, hp.factorization_pos_of_dvd (by omega) hd⟩

theorem twoPart_le_budget {x : ℕ} (hx : Odd x) : twoPart (sigma x) ≤ budget x := by
  have := Nat.odd_iff.mp hx
  rw [twoPart_sigma (by omega : 0 < x), budget]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro q h
  obtain ⟨hp, h3, he⟩ := odd_block_facts hx h
  exact block_allowance hp h3 he

theorem twoPart_sigma_bound {x : ℕ} (hx : Odd x) :
    5 * twoPart (sigma x) ≤ 8 * x :=
  (Nat.mul_le_mul_left _ (twoPart_le_budget hx)).trans (allowance_bound hx)

theorem budget_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x.Coprime y) :
    budget (x * y) = budget x * budget y := by
  unfold budget
  rw [Nat.primeFactors_mul hx.ne' hy.ne', prod_union h.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have hd : ¬p ∣ y := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (h.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have hd : ¬p ∣ x := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (h.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, zero_add]

private theorem product_loss {s : Finset ℕ} {f g : ℕ → ℕ} {q a b : ℕ}
    (hf : ∀ p ∈ s, 0 < f p) (hle : ∀ p ∈ s, f p ≤ g p)
    (hq : q ∈ s) (h : a * f q < b * g q) :
    a * (∏ p ∈ s, f p) < b * ∏ p ∈ s, g p := by
  rw [← mul_prod_erase s f hq, ← mul_prod_erase s g hq, ← mul_assoc, ← mul_assoc]
  have hp : 0 < ∏ p ∈ s.erase q, g p := prod_pos fun p hm =>
    (hf p (mem_erase.mp hm).2).trans_le (hle p (mem_erase.mp hm).2)
  exact Nat.mul_lt_mul_of_lt_of_le h
    (prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => hle p (mem_erase.mp hm).2)) hp

theorem odd_factor_loss {x : ℕ} (hx : Odd x) (h : twoPart (sigma x) ≠ sigma x) :
    12 * twoPart (sigma x) < 5 * budget x ∧
    (¬ 5 ∣ x → 8 * twoPart (sigma x) < 3 * budget x) := by
  have h0 : 0 < x := by have := Nat.odd_iff.mp hx; omega
  rw [twoPart_sigma h0, sigma_blocks h0] at h
  rw [twoPart_sigma h0, budget]
  obtain ⟨q, hq, hn⟩ : ∃ q ∈ x.primeFactors,
      twoPart (block q (x.factorization q)) ≠ block q (x.factorization q) := by
    by_contra! he
    exact h (prod_congr rfl he)
  obtain ⟨hp, h3, he⟩ := odd_block_facts hx hq
  have hn' := nonpure_allowance hp h3 he hn
  have hle : ∀ p ∈ x.primeFactors, twoPart (block p (x.factorization p)) ≤
      allowance p (x.factorization p) := by
    intro p hm
    obtain ⟨hpp, hp3, hpe⟩ := odd_block_facts hx hm
    exact block_allowance hpp hp3 hpe
  refine ⟨product_loss (fun _ _ => twoPart_pos _) hle hq hn'.1, fun h5 =>
    product_loss (fun _ _ => twoPart_pos _) hle hq (hn'.2 ?_)⟩
  exact fun hq5 => h5 (hq5 ▸ Nat.dvd_of_mem_primeFactors hq)

private theorem combine_loss {a b c d w : ℕ}
    (ha : 12 * a < 5 * c) (hb : 8 * b < 3 * d) (hw : 5 * (c * d) ≤ 8 * w) :
    4 * (a * b) < w := by
  have hm := Nat.mul_lt_mul_of_lt_of_le ha hb.le (by omega)
  nlinarith only [hm, hw]

theorem two_odd_factors {x y : ℕ} (hx : Odd x) (hy : Odd y) (hc : x.Coprime y)
    (hl : twoPart (sigma x) ≠ sigma x) (hr : twoPart (sigma y) ≠ sigma y) :
    4 * (twoPart (sigma x) * twoPart (sigma y)) < x * y := by
  have h0 : 0 < x := by have := Nat.odd_iff.mp hx; omega
  have h1 : 0 < y := by have := Nat.odd_iff.mp hy; omega
  have hw : 5 * budget (x * y) ≤ 8 * (x * y) :=
    allowance_bound (Nat.odd_mul.mpr ⟨hx, hy⟩)
  rw [budget_mul h0 h1 hc] at hw
  have hL := odd_factor_loss hx hl
  have hR := odd_factor_loss hy hr
  by_cases h5 : 5 ∣ y
  · have h5' : ¬ 5 ∣ x := Nat.prime_five.coprime_iff_not_dvd.mp (hc.of_dvd_right h5).symm
    rw [mul_comm (budget x)] at hw
    rw [mul_comm (twoPart (sigma x))]
    exact combine_loss hR.1 (hL.2 h5') hw
  · exact combine_loss hL.1 (hR.2 h5) hw

theorem sigma_lower {x : ℕ} (hx : 1 < x) : x + 1 ≤ sigma x := by
  have h1 : 1 ∈ x.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hx⟩
  have hs := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h1
  rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

theorem sigma_strict {x : ℕ} (hx : 1 < x) (hc : ¬x.Prime) : x + 1 < sigma x := by
  have h := sigma_lower hx
  rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h ⊢
  rw [← Nat.sum_properDivisors_eq_one_iff_prime] at hc
  omega

theorem nonpure_near_power {x k : ℕ} (hx : Odd x)
    (hlo : 2 ^ k < sigma x) (hhi : 8 * x < 5 * 2 ^ (k + 1)) :
    twoPart (sigma x) ≠ sigma x := by
  intro he
  rw [← he] at hlo
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo
  have hle : 2 ^ (k + 1) ≤ twoPart (sigma x) := Nat.pow_le_pow_right (by decide) hk
  have := twoPart_sigma_bound hx
  omega

/-- No upper bound on the exponent or on the prime counts of either neighbor. -/
theorem power_two {k : ℕ} (hk : 1 ≤ k) (h : Covered (2 ^ k)) :
    (2 * 2 ^ k - 1).Prime := by
  by_cases he : k = 1
  · subst k; decide
  have hk2 : 2 ≤ k := by omega
  have hn : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  let x := 2 * 2 ^ k - 1
  let y := 2 * 2 ^ k + 1
  have hx : Odd x := Nat.odd_iff.mpr (by unfold x; omega)
  have hy : Odd y := Nat.odd_iff.mpr (by unfold y; omega)
  have hx1 : 1 < x := by unfold x; omega
  have hy1 : 1 < y := by unfold y; omega
  by_contra hc
  have hl : twoPart (sigma x) ≠ sigma x := by
    apply nonpure_near_power (k := k + 1) hx
    · have := sigma_strict hx1 hc
      rw [pow_succ']
      unfold x at *
      omega
    · rw [pow_succ', pow_succ']
      unfold x; omega
  have hr : twoPart (sigma y) ≠ sigma y := by
    apply nonpure_near_power (k := k + 1) hy
    · have := sigma_lower hy1
      rw [pow_succ']
      unfold y at *
      omega
    · rw [pow_succ', pow_succ']
      unfold y; omega
  have hxy : x.Coprime y := neighbors_coprime (by omega : 1 < 2 ^ k)
  have hlt := two_odd_factors hx hy hxy hl hr
  have hφ : (2 * 2 ^ k).totient = 2 ^ k := by
    rw [← pow_succ', Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 by rfl, mul_one]
  change 2 ^ k * (2 * 2 ^ k).totient ∣ sigma x * sigma y at h
  rw [hφ, ← pow_add] at h
  have hL := sigma_pos (show 0 < x by omega)
  have hU := sigma_pos (show 0 < y by omega)
  have hm : 2 ^ (k + k) ∣ twoPart (sigma x * sigma y) :=
    (Nat.prime_two.pow_dvd_iff_dvd_ordProj (Nat.mul_pos hL hU).ne').mp h
  rw [twoPart_mul hL hU, pow_add] at hm
  have hle := Nat.le_of_dvd (Nat.mul_pos (twoPart_pos _) (twoPart_pos _)) hm
  have eq : x + 1 = 2 * 2 ^ k := by unfold x; omega
  unfold y at hlt
  nlinarith only [hlt, hle, congrArg (· * (2 * 2 ^ k + 1)) eq, eq]

theorem power_two_original {k : ℕ} (hn : 1 < 2 ^ k)
    (h : (2 * (2 ^ k) ^ 2).totient ∣ sigma (4 * (2 ^ k) ^ 2 - 1)) :
    (2 * 2 ^ k - 1).Prime := by
  rw [totient_identity hn, sigma_identity hn] at h
  exact power_two (show 1 ≤ k by by_contra! hz; rw [show k = 0 by omega, pow_zero] at hn; omega) h

end MO461219

end

section
-- MO461219.Order




/-!
# Order restrictions for odd prime powers

If a block supplies p and the length is coprime to p-1, the base must
be one modulo p. In that case the whole p-part of the sum is supplied
by the length alone.
-/

namespace MO461219

theorem block_order {q e p : ℕ} (hq : 1 < q) (hp : p.Prime) (h : p ∣ block q e) :
    orderOf (q : ZMod p) ∣ e + 1 ∧ orderOf (q : ZMod p) ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow : q ^ (e + 1) ≡ 1 [MOD p] :=
    Nat.ModEq.of_dvd (dvd_mul_left p _) ((block_dvd_iff hq e p).mp h)
  have hm : (q : ZMod p) ^ (e + 1) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hpow
  have hne : (q : ZMod p) ≠ 0 := by
    intro h0
    simp [h0] at hm
  exact ⟨orderOf_dvd_of_pow_eq_one hm, ZMod.orderOf_dvd_card_sub_one hne⟩

theorem block_order_one {q e p : ℕ} (hq : 1 < q) (hp : p.Prime)
    (hc : (e + 1).Coprime (p - 1)) (h : p ∣ block q e) : p ∣ q - 1 := by
  obtain ⟨hl, hr⟩ := block_order hq hp h
  have he := (hc.of_dvd_left hl).eq_one_of_dvd hr
  have h1 : (q : ZMod p) = 1 := orderOf_eq_one_iff.mp he
  rw [← Nat.modEq_iff_dvd' hq.le]
  exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using h1)).symm

theorem block_lte {q p : ℕ} (hq : 1 < q) (hp : p.Prime) (ho : Odd p)
    (h : p ∣ q - 1) (e : ℕ) :
    (block q e).factorization p = (e + 1).factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnot : ¬p ∣ q := by
    intro hd
    have hh := Nat.dvd_sub hd h
    rw [Nat.sub_sub_self hq.le] at hh
    exact hp.not_dvd_one hh
  have ht := padicValNat.pow_sub_pow ho hq h hnot (Nat.succ_ne_zero e)
  rw [one_pow, ← block_identity hq.le, Nat.add_sub_cancel,
    padicValNat.mul (by omega) (block_pos q e).ne'] at ht
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  exact Nat.add_left_cancel ht

/-- A complete valuation formula away from order one. -/
theorem block_lte_order {q p e d : ℕ} (hq : 1 < q) (hp : p.Prime) (ho : Odd p)
    (hd : d = orderOf (q : ZMod p)) (hd1 : 1 < d) (hlen : d ∣ e + 1) :
    (block q e).factorization p = (q ^ d - 1).factorization p + (e + 1).factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow : (q : ZMod p) ^ d = 1 := hd.symm ▸ pow_orderOf_eq_one _
  have hq1 : 1 < q ^ d := one_lt_pow₀ hq (by omega)
  have h1 : p ∣ q ^ d - 1 := by
    rw [← Nat.modEq_iff_dvd' hq1.le]
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hpow)).symm
  have hnot : ¬p ∣ q ^ d := by
    intro hh
    have := Nat.dvd_sub hh h1
    rw [Nat.sub_sub_self hq1.le] at this
    exact hp.not_dvd_one this
  have hne : (q : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have hdvd : d ∣ p - 1 := hd.symm ▸ ZMod.orderOf_dvd_card_sub_one hne
  have hnd : ¬ p ∣ d := fun h => (Nat.not_dvd_of_pos_of_lt
    (by have := hp.one_lt; omega : 0 < p - 1) (by have := hp.one_lt; omega : p - 1 < p)) (h.trans hdvd)
  have hbase : ¬p ∣ q - 1 := by
    intro h
    have hm := (Nat.modEq_iff_dvd' hq.le).mpr h
    have hv : (q : ZMod p) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hm.symm
    have := orderOf_eq_one_iff.mpr hv
    omega
  obtain ⟨a, ha⟩ := hlen
  have ha0 : a ≠ 0 := by intro h; rw [h, mul_zero] at ha; omega
  have hv := padicValNat.pow_sub_pow ho hq1 h1 hnot ha0
  rw [one_pow, ← pow_mul, ← ha, ← block_identity hq.le, Nat.add_sub_cancel,
    ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    Nat.factorization_mul (by omega) (block_pos q e).ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hbase, zero_add] at hv
  rw [hv, ha, Nat.factorization_mul (by omega : d ≠ 0) ha0,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]

end MO461219

end

section
-- MO461219.OddPart



/-!
# A necessary pure block for an odd prime power

Write the p-part of S as P. For an impure block P is at most half
the size of S. Usually we can strengthen this to 2P < q^e, with only
the case S = 2P needing separate consideration.
-/

namespace MO461219

open Finset

def part (p x : ℕ) := p ^ x.factorization p

theorem part_pos (p x : ℕ) : 0 < part p x := Nat.ordProj_pos x p

theorem part_sigma {x : ℕ} (hx : 0 < x) (p : ℕ) :
    part p (sigma x) = ∏ q ∈ x.primeFactors, part p (block q (x.factorization q)) := by
  unfold part
  rw [supply_eq hx, supply, prod_pow_eq_pow_sum]

theorem block_mod_base {q e : ℕ} : block q e ≡ 1 [MOD q] := by
  induction e with
  | zero => simp [block, Nat.ModEq.refl]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
    simpa only [add_zero] using ih.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self q (by omega : e + 1 ≠ 0)))

theorem block_coprime {q e : ℕ} : q.Coprime (block q e) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, block_mod_base.gcd_eq, Nat.gcd_one_left]

theorem block_two_part_eq {p q e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hq : Odd q) (hq3 : 3 ≤ q) (he : 0 < e)
    (h : block q e = 2 * part p (block q e)) : e = 1 := by
  have hb : Odd e := by
    have h2 : 2 ∣ block q e := ⟨_, h⟩
    have hodd : q ≡ 1 [MOD 2] := Nat.odd_iff.mp hq
    have h2' := Nat.modEq_zero_iff_dvd.mp
      ((block_at_one hodd e).symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
    rw [Nat.odd_iff]; omega
  obtain ⟨s,hs⟩ := hb
  rw [show e = 2 * s + 1 by omega, block_odd_index] at h
  obtain ⟨r,hr⟩ := hq
  have half : q + 1 = 2 * (r + 1) := by omega
  let k := (block q (2 * s + 1)).factorization p
  have ht : (r + 1) * block (q ^ 2) s = p ^ k := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← mul_assoc, ← half]
    simpa only [k, part, block_odd_index] using h
  by_contra hn
  have hs0 : 0 < s := by omega
  have hpr : p ∣ r + 1 := by
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp
      (show r + 1 ∣ p ^ k by rw [← ht]; exact dvd_mul_right _ _)
    rw [ha]
    apply dvd_pow_self
    intro h0
    rw [h0, pow_zero] at ha
    omega
  have hq1 : p ∣ q ^ 2 - 1 := by
    have hd : p ∣ q + 1 := half.symm ▸ dvd_mul_of_dvd_right hpr 2
    rw [show q ^ 2 - 1 = (q + 1) * (q - 1) by simpa using Nat.sq_sub_sq q 1]
    exact dvd_mul_of_dvd_left hd _
  have hdiv : block (q ^ 2) s ∣ p ^ k := by rw [← ht]; exact dvd_mul_left _ _
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have heq := block_lte (by nlinarith : 1 < q ^ 2) hp ho hq1 s
  rw [hb, Nat.factorization_pow_self hp] at heq
  have hle : block (q ^ 2) s ≤ s + 1 := by
    rw [hb, heq]; exact Nat.ordProj_le _ (by omega)
  have hbound : s + 1 < block (q ^ 2) s := by
    have hpow := Nat.pow_le_pow_left (show 2 ≤ q ^ 2 by nlinarith) s
    have hs' : s < 2 ^ s := Nat.lt_two_pow_self
    rw [show block (q ^ 2) s = block (q ^ 2) (s - 1) + (q ^ 2) ^ s by
      cases s with
      | zero => omega
      | succ s => exact sum_range_succ _ _]
    have := block_pos (q ^ 2) (s - 1)
    omega
  omega

/-- Without a pure block the p-part is at most two thirds of the input
prime power. The exact exceptional shape q+1 = 2p^j is harmless here. -/
theorem impure_block {p q e : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (h3 : 3 ≤ q) (he : 0 < e) (hn : part p (block q e) ≠ block q e) :
    3 * part p (block q e) ≤ 2 * q ^ e := by
  let t := block q e / part p (block q e)
  have ht : 0 < t := Nat.ordCompl_pos p (block_pos q e).ne'
  have hu : part p (block q e) * t = block q e := Nat.ordProj_mul_ordCompl_eq_self _ _
  have h1 : t ≠ 1 := fun h => hn (by simpa only [h, mul_one] using hu)
  by_cases h2 : t = 2
  · have hs : block q e = 2 * part p (block q e) := by rw [mul_comm, ← h2]; exact hu.symm
    have := block_two_part_eq hp ho (hq.odd_of_ne_two (by omega)) h3 he hs
    subst e
    rw [show block q 1 = q + 1 by simp [block, sum_range_succ, add_comm]] at hs ⊢
    rw [pow_one]
    omega
  · have hlo : 3 * part p (block q e) ≤ block q e := by
      exact (Nat.mul_le_mul_right _ (show 3 ≤ t by omega)).trans_eq ((mul_comm _ _).trans hu)
    have hi := block_geometric_bound (by decide : 2 ≤ 3) h3 e
    omega

/-- A pure block needs a common prime factor of the exponent length
and the immediate predecessor of the target prime. -/
theorem pure_order_obstruction {p q e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hq : 1 < q) (hqo : Odd q) (he : 0 < e)
    (h : part p (block q e) = block q e) :
    Odd (e + 1) ∧ ¬ (e + 1).Coprime (p - 1) := by
  have hodd : Odd (block q e) := by
    rw [← h, part]; exact ho.pow
  have hb := block_at_one (show q ≡ 1 [MOD 2] from Nat.odd_iff.mp hqo) e
  have hh : Odd (e + 1) := Nat.odd_iff.mpr (Eq.trans (show (e + 1) % 2 = block q e % 2 from hb.symm) (Nat.odd_iff.mp hodd))
  refine ⟨hh, fun hc => ?_⟩
  have hpdiv : p ∣ block q e := by
    have ht := block_gt_one (by omega : 0 < q) he
    have hne : (block q e).factorization p ≠ 0 := by
      intro hz
      rw [part, hz, pow_zero] at h; omega
    exact (hp.dvd_iff_one_le_factorization (block_pos q e).ne').mpr (by omega)
  have hh' := block_lte hq hp ho (block_order_one hq hp hc hpdiv) e
  have hbound : block q e ≤ e + 1 := by
    rw [← h, part, hh']
    exact Nat.ordProj_le p (by omega)
  have hpow := Nat.pow_le_pow_left (show 2 ≤ q from hq) e
  have hs : e < 2 ^ e := Nat.lt_two_pow_self
  rw [show block q e = block q (e - 1) + q ^ e by
    cases e with
    | zero => omega
    | succ e => exact sum_range_succ _ _] at hbound
  have := block_pos q (e - 1)
  omega

end MO461219

end

section
-- MO461219.PrimePowers


/-!
# Odd prime powers

A counterexample at n = p^k requires an exact block with divisor sum
a power of p and with an odd length sharing a prime with p-1.
-/

namespace MO461219

open Finset

def PureAt (p x : ℕ) : Prop :=
  ∃ q ∈ x.primeFactors, part p (block q (x.factorization q)) = block q (x.factorization q)

/-- No bound on the number or exponents of the factors. -/
theorem impure_sigma_bound {x p : ℕ} (hx : Odd x) (hp : p.Prime) (ho : Odd p)
    (h : ¬ PureAt p x) :
    3 ^ x.primeFactors.card * part p (sigma x) ≤ 2 ^ x.primeFactors.card * x := by
  have hx0 : 0 < x := hx.pos
  have hi := prod_le_prod (s := x.primeFactors)
    (f := fun q => 3 * part p (block q (x.factorization q)))
    (g := fun q => 2 * q ^ x.factorization q) (fun _ _ => Nat.zero_le _) (by
      intro q hq
      obtain ⟨hq', h3, he⟩ := odd_block_facts hx hq
      exact impure_block hp ho hq' h3 he (fun H => h ⟨q,hq,H⟩))
  have hprod : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx0.ne'
  simp only [prod_mul_distrib, prod_const, ← part_sigma hx0, hprod] at hi
  exact hi

private theorem impure_many {n x p : ℕ} (hn : 5 ≤ n) (hx : Odd x)
    (hl : x ≤ 2 * n + 1) (hp : p.Prime) (ho : Odd p) (h : ¬ PureAt p x)
    (hc : 2 ≤ x.primeFactors.card) : part p (sigma x) < n := by
  have hi := impure_sigma_bound hx hp ho h
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hc
  rw [hr, pow_add, pow_add] at hi
  have h1 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) _
  have h2 : 2 ^ r * (9 * part p (sigma x)) ≤ 2 ^ r * (4 * x) := by
    have := Nat.mul_le_mul_right (part p (sigma x)) (Nat.mul_le_mul_left (3 ^ 2) h1)
    exact (by simpa only [show 3 ^ 2 = 9 by decide, show 2 ^ 2 = 4 by decide,
      mul_left_comm, mul_assoc, mul_comm] using this.trans hi)
  have := Nat.le_of_mul_le_mul_left h2 (by positivity)
  omega

/-- A whole side that is itself an exact prime power cannot supply n,
apart from the prime lower neighbor. -/
theorem single_block {n x : ℕ} (hn : 5 ≤ n)
    (hs : x + 1 = 2 * n ∨ x = 2 * n + 1)
    (hc : x.primeFactors.card = 1) (hd : n ∣ sigma x) : (2 * n - 1).Prime := by
  obtain ⟨q, hq⟩ := card_eq_one.mp hc
  have hmem : q ∈ x.primeFactors := hq.symm ▸ mem_singleton_self _
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hx : 0 < x := by omega
  let e := x.factorization q
  have he : 0 < e := hp.factorization_pos_of_dvd hx.ne' (Nat.dvd_of_mem_primeFactors hmem)
  have hqpow : q ^ e = x := by
    have hprod : (∏ t ∈ x.primeFactors, t ^ x.factorization t) = x :=
      Nat.prod_factorization_pow_eq_self hx.ne'
    rw [hq, prod_singleton] at hprod
    exact hprod
  by_cases h1 : e = 1
  · rw [h1, pow_one] at hqpow
    subst x
    rcases hs with hl | hu
    · rwa [show 2 * n - 1 = q by omega]
    · rw [sigma_prime hp, hu, show 2 * n + 1 + 1 = 2 * n + 2 by omega,
        Nat.dvd_add_right (dvd_mul_left n 2)] at hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
  have hsq := Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)
  rw [hqpow] at hsq
  have hsmall : q + 1 < n := by
    by_contra! h
    nlinarith only [hsq, hn, h, show x ≤ 2 * n + 1 by omega]
  have hb : n ∣ block q e := by rw [← sigma_prime_pow hp, hqpow]; exact hd
  have hbig := hp.one_lt
  rcases hs with hl | hu
  · have hdiv := lower_transfer hp.one_lt.le
      (show 1 * q ^ e + 1 = 2 * n by rw [one_mul, hqpow, hl]) (dvd_mul_left _ _) hb
    have := Nat.le_of_dvd (by omega : 0 < 1 + q) hdiv
    omega
  · have hdiv := upper_transfer hp.one_lt.le
      (show 1 * q ^ e = 2 * n + 1 by rw [one_mul, hqpow, hu]) (dvd_mul_left _ _) hb
    have := hdiv.eq_of_lt_of_lt (by omega) (by omega)
    omega

theorem needs_pure {p k x : ℕ} (hp : p.Prime) (ho : Odd p) (hn : 5 ≤ p ^ k)
    (hs : x + 1 = 2 * p ^ k ∨ x = 2 * p ^ k + 1)
    (hc : ¬ (2 * p ^ k - 1).Prime) (hd : p ^ k ∣ sigma x) :
    PureAt p x := by
  have hx : 1 < x := by omega
  have hodd : Odd x := Nat.odd_iff.mpr (by omega)
  have hcard := card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
  by_contra hno
  by_cases h1 : x.primeFactors.card = 1
  · exact hc (single_block hn hs h1 hd)
  have hlt := impure_many hn hodd (by omega) hp ho hno (by omega)
  have hs0 := sigma_pos (show 0 < x by omega)
  have hle : p ^ k ≤ part p (sigma x) :=
    Nat.le_of_dvd (part_pos p _) ((hp.pow_dvd_iff_dvd_ordProj hs0.ne').mp hd)
  omega

theorem prime_power_obstruction {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (h : Covered (p ^ k)) (hc : ¬ (2 * p ^ k - 1).Prime) :
    ∃ x ∈ ({2 * p ^ k - 1, 2 * p ^ k + 1} : Finset ℕ),
      p ^ k ∣ sigma x ∧ PureAt p x := by
  have hodd : Odd (p ^ k) := ho.pow
  have hlo := one_lt_pow₀ hp.one_lt hk.ne'
  have hn : 5 ≤ p ^ k := by
    have := Nat.odd_iff.mp hodd
    by_contra! hsmall
    have he : p ^ k = 3 := by omega
    rw [he] at hc; exact hc Nat.prime_five
  have hd := whole_power (by omega : 0 < 2 * p ^ k)
    (sigma_pos (by omega : 0 < 2 * p ^ k - 1))
    (sigma_pos (by omega : 0 < 2 * p ^ k + 1)) ((covered_scaled _).mp h) hp
    (.inl (by have := Nat.odd_iff.mp ho; omega))
  have hk' : p ^ k ∣ 2 * p ^ k := dvd_mul_left _ _
  have ht := (hp.pow_dvd_iff_le_factorization (by omega : 2 * p ^ k ≠ 0)).mp hk'
  have hu := Nat.pow_dvd_pow p ht
  rcases hd with hm | hm
  · have hh := hu.trans hm
    exact ⟨_, mem_insert_self _ _, hh, needs_pure hp ho hn (.inl (by omega)) hc hh⟩
  · have hh := hu.trans hm
    exact ⟨_, mem_insert_of_mem (mem_singleton_self _), hh,
      needs_pure hp ho hn (.inr rfl) hc hh⟩

theorem power_with_restricted_lengths {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (hr : ∀ x ∈ ({2 * p ^ k - 1, 2 * p ^ k + 1} : Finset ℕ),
      ∀ q ∈ x.primeFactors, Odd (x.factorization q + 1) →
        (x.factorization q + 1).Coprime (p - 1))
    (h : Covered (p ^ k)) : (2 * p ^ k - 1).Prime := by
  by_contra hc
  obtain ⟨x,hx,_,q,hq,hb⟩ := prime_power_obstruction hp ho hk h hc
  have hodd : Odd x := by
    simp only [mem_insert, mem_singleton] at hx
    have := one_lt_pow₀ hp.one_lt hk.ne'
    rw [Nat.odd_iff]
    omega
  obtain ⟨hq', h3, he⟩ := odd_block_facts hodd hq
  obtain ⟨hl, hd⟩ := pure_order_obstruction hp ho hq'.one_lt (hq'.odd_of_ne_two (by omega)) he hb
  exact hd (hr _ hx _ hq hl)

/-- Includes powers of 3, 5, 17, 257, 65537 and any further Fermat prime. -/
theorem fermat_prime_power {p k a : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (hpred : p - 1 = 2 ^ a) (h : Covered (p ^ k)) : (2 * p ^ k - 1).Prime := by
  apply power_with_restricted_lengths hp ho hk _ h
  intro x _ q _ hodd
  rw [hpred]
  exact (Nat.coprime_two_right.mpr hodd).pow_right a

end MO461219

end

section
-- MO461219.Odd.Length


/-!
# The part of a block away from an odd prime

A block of length l on a base at least 3 is either a power of p,
with l a prime dividing p-1, or its part coprime to p is at least l.
-/

namespace MO461219.OddPower

open Finset

variable {q e p d g : ℕ}

def rest (p S : ℕ) := S / part p S

theorem rest_pos {S : ℕ} (p : ℕ) (hs : 0 < S) : 0 < rest p S :=
  Nat.ordCompl_pos p hs.ne'

theorem part_rest (p S : ℕ) : part p S * rest p S = S :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

theorem rest_dvd (p S : ℕ) : rest p S ∣ S := Nat.ordCompl_dvd _ _

theorem rest_mul (p x y : ℕ) : rest p (x*y) = rest p x * rest p y :=
  Nat.ordCompl_mul _ _ _

theorem split_block (hq : 1 < q) (hg : 0 < g) (hd : 0 < d)
    (he : e+1 = g*d) :
    block q e = block q (g-1) * block (q^g) (d-1) := by
  have h₁ := block_identity hq.le (g-1)
  rw [Nat.sub_add_cancel hg] at h₁
  have hqg : 1 < q^g := one_lt_pow₀ hq hg.ne'
  have h₂ := block_identity hqg.le (d-1)
  rw [Nat.sub_add_cancel hd, ← pow_mul, ← he, ← block_identity hq.le] at h₂
  have h₃ : q^g-1 = (q-1)*block q (g-1) := by omega
  rw [h₃,mul_assoc] at h₂
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q-1) (Nat.add_right_cancel h₂.symm)

theorem square_lower (hq : 3 ≤ q) (hg : 1 ≤ g) :
    g^2 ≤ block q (g-1) := by
  induction g, hg using Nat.le_induction with
  | base => simp [block]
  | succ g hg ih =>
    have h : 2*g + 1 ≤ q^g := by
      clear ih
      induction g, hg using Nat.le_induction with
      | base => simpa using hq
      | succ g hg ih =>
        rw [pow_succ]
        have := Nat.mul_le_mul ih hq
        omega
    rw [Nat.add_sub_cancel,show block q g = block q (g-1) + q^g by
      have := sum_range_succ (fun i => q^i) g
      unfold block
      rwa [Nat.sub_add_cancel hg]]
    nlinarith only [h,ih]

theorem cube_pow (hg : 2 ≤ g) : g^3 ≤ 3^g := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g hg ih =>
    by_cases ht : g = 2
    · subst g; decide
    rw [pow_succ 3]
    have h₃ : 3*(g+1) ≤ 4*g := by omega
    have h₄ := Nat.pow_le_pow_left h₃ 3
    rw [mul_pow,mul_pow] at h₄
    omega

theorem composite_length (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q) (he : 0 < e)
    (hcom : ¬ (e+1).Prime) : e+1 ≤ rest p (block q e) := by
  let d := (e+1).minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (by omega : e+1 ≠ 1)).two_le
  obtain ⟨g,hg'⟩ := Nat.minFac_dvd (e+1)
  have hdg : e+1 = d*g := hg'
  have hdg' : d ≤ g := Nat.le_of_mul_le_mul_left (by
    rw [← hdg,← sq]
    exact Nat.minFac_sq_le_self (by omega) hcom) (by omega)
  have hg : 2 ≤ g := by omega
  have hqg : 1 < q^g := one_lt_pow₀ (by omega : 1 < q) (by omega)
  rw [split_block (by omega : 1 < q) (by omega : 0 < g) (by omega : 0 < d)
    (hdg.trans (mul_comm _ _)),rest_mul]
  by_cases h : p ∣ block q (g-1)
  · have hpow : p ∣ q^g-1 := by
      have hi := block_identity (by omega : 1 ≤ q) (g-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ g)] at hi
      rw [← hi,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_right h _
    have hpart : part p (block (q^g) (d-1)) ≤ d := by
      unfold part
      rw [block_lte hqg hp ho hpow, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      exact Nat.ordProj_le _ (by omega)
    have hlarge : d * (e+1) ≤ block (q^g) (d-1) := by
      have hl : q^g ≤ (q^g)^(d-1) := le_self_pow₀ hqg.le (by omega)
      have hlo : (q^g)^(d-1) ≤ block (q^g) (d-1) := by
        rw [block,sum_range_succ];exact Nat.le_add_left _ _
      rw [hdg,← mul_assoc]
      exact (Nat.mul_le_mul_right g (Nat.mul_le_mul hdg' hdg')).trans
        (by
          rw [← sq,← pow_succ]
          exact (cube_pow hg).trans ((Nat.pow_le_pow_left hq g).trans (hl.trans hlo)))
    have hrest : e+1 ≤ rest p (block (q^g) (d-1)) := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < d)
      exact hlarge.trans ((part_rest _ _).symm.le.trans (Nat.mul_le_mul_right _ hpart))
    exact hrest.trans (Nat.le_mul_of_pos_left _ (rest_pos _ (block_pos _ _)))
  · have hi : rest p (block q (g-1)) = block q (g-1) := by
      simp [rest,part,Nat.factorization_eq_zero_of_not_dvd h]
    rw [hi,hdg]
    exact (Nat.mul_le_mul_right g hdg').trans (by
      rw [← sq]
      exact (square_lower hq (by omega)).trans
        (Nat.le_mul_of_pos_right _ (rest_pos _ (block_pos _ _))))

theorem prime_length_divisor {r : ℕ} (hq : 1 < q) (hl : (e+1).Prime)
    (hr : r.Prime) (hs : r ∣ block q e) : r = e+1 ∨ e+1 ∣ r-1 := by
  by_cases hh : (e+1).Coprime (r-1)
  · left
    have hd := block_order_one hq hr hh hs
    have hmod := (Nat.modEq_iff_dvd' hq.le).mpr hd
    have hh' := (block_at_one hmod.symm e).symm.trans hs.modEq_zero_nat
    exact (Nat.prime_dvd_prime_iff_eq hr hl).mp (Nat.modEq_zero_iff_dvd.mp hh')
  · exact .inr (not_not.mp (mt hl.coprime_iff_not_dvd.mpr hh))

theorem length_le_rest (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q)
    (he : 0 < e) (h : rest p (block q e) ≠ 1) : e+1 ≤ rest p (block q e) := by
  by_cases hl : (e+1).Prime
  · obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h
    have hb := Nat.le_of_dvd (rest_pos p (block_pos q e)) hd
    rcases prime_length_divisor (by omega : 1 < q) hl hr (hd.trans (rest_dvd p _)) with hh|hh
    · omega
    have := hr.one_lt
    have := Nat.le_of_dvd (by omega : 0 < r-1) hh
    omega
  · exact composite_length hp ho hq he hl

theorem prime_length (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q) (hqo : Odd q)
    (he : 0 < e) (h : rest p (block q e) = 1) :
    (e+1).Prime ∧ 3 ≤ e+1 ∧ e+1 ∣ p-1 := by
  have hl : (e+1).Prime := by
    by_contra hno
    have := composite_length hp ho hq he hno
    omega
  have hs := part_rest p (block q e)
  rw [h,mul_one] at hs
  obtain ⟨h₁,h₂⟩ := pure_order_obstruction hp ho (by omega : 1 < q) hqo he hs
  have := Nat.odd_iff.mp h₁
  exact ⟨hl,by omega,not_not.mp (mt hl.coprime_iff_not_dvd.mpr h₂)⟩

end MO461219.OddPower

end

section
-- MO461219.Odd.Signed


/-!
# Congruences up to sign

These track the two neighbors at once, retaining their offsets.
-/

namespace MO461219.OddPower

def Signed (m a b : ℕ) : Prop :=
  a ≡ b [MOD m] ∨ a+b ≡ 0 [MOD m]

namespace Signed

variable {m a b c d : ℕ}

theorem trans (h : Signed m a b) (g : Signed m b c) : Signed m a c := by
  rcases h with h|h <;> rcases g with g|g
  · exact .inl (h.trans g)
  · exact .inr ((h.add_right c).trans g)
  · exact .inr ((g.symm.add_left a).trans h)
  · rw [add_comm b c] at g
    exact .inl (Nat.ModEq.add_right_cancel' b (h.trans g.symm))

theorem symm (h : Signed m a b) : Signed m b a := by
  rcases h with h|h
  · exact .inl h.symm
  · exact .inr (by rwa [add_comm])

theorem mul_left (h : Signed m a b) (x : ℕ) : Signed m (x*a) (x*b) := by
  rcases h with h|h
  · exact .inl (h.mul_left _)
  · exact .inr (by rw [← mul_add];simpa using h.mul_left x)

theorem mul_right (h : Signed m a b) (x : ℕ) : Signed m (a*x) (b*x) := by
  rw [mul_comm a x, mul_comm b x]
  exact h.mul_left _

theorem mul (h : Signed m a b) (g : Signed m c d) : Signed m (a*c) (b*d) :=
  (h.mul_right c).trans (g.mul_left b)

theorem pow (h : Signed m a b) (x : ℕ) : Signed m (a^x) (b^x) := by
  induction x with
  | zero => exact .inl (by simp [Nat.ModEq])
  | succ x ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem size (h : Signed m a b) (hne : a ≠ b) : m ≤ a+b := by
  have hpos : 0 < a+b := by omega
  rcases h with h|h
  · by_contra! ht
    exact hne (h.eq_of_lt_of_lt (by omega) (by omega))
  · exact Nat.le_of_dvd hpos (Nat.modEq_zero_iff_dvd.mp h)

theorem eq (h : Signed m a b) (ht : a+b < m) : a = b :=
  by_contra (fun hne => (Nat.not_le.mpr ht) (h.size hne))

end Signed

variable {x k q e p t j : ℕ}

def Neighbor (x p k : ℕ) : Prop := x+1 = 2*p^k ∨ x = 2*p^k+1

theorem Neighbor.modEq {m : ℕ} (hs : Neighbor x p k) (hd : m ∣ x) :
    Signed m (2*p^k) 1 := by
  rcases hs with hs|hs
  · left
    rw [← hs]
    exact Nat.add_modEq_right_iff.mpr hd
  · right
    rw [← hs]
    exact hd.modEq_zero_nat

theorem base_mod (hs : Neighbor x p k) (hd : q ∣ x)
    (hblk : block q e = t*p^j) : Signed q (2^j) (t^k) := by
  have h₁ : Signed q (2^j * p^(k*j) * t^k) (t^k) := by
    simpa only [mul_pow, ← pow_mul, one_pow, one_mul] using
      (((hs.modEq hd).pow j).mul_right (t^k))
  have h₂ : t*p^j ≡ 1 [MOD q] := hblk ▸ block_mod_base (q := q) (e := e)
  have h₃ : 2^j * p^(k*j) * t^k ≡ 2^j [MOD q] := by
    rw [mul_assoc, mul_comm _ (t^k), mul_comm k j, pow_mul, ← mul_pow]
    simpa only [one_pow, mul_one] using (h₂.pow k).mul_left (2^j)
  exact Signed.trans (.inl h₃.symm) h₁

theorem pure_base (hs : Neighbor x p k) (hd : q ∣ x)
    (hblk : block q e = p^j) (hj : 0 < j) : q ≤ 2^j+1 := by
  have ht := base_mod hs hd (hblk.trans (one_mul _).symm)
  rw [one_pow] at ht
  exact ht.size (one_lt_pow₀ (by decide : 1 < 2) hj.ne').ne'

theorem pure_upper (hs : Neighbor x p k) (hd : q ∣ x)
    (hblk : block q e = p^j) (hj : 0 < j) (hq : 3 ≤ q) : p < 3^(e+1) := by
  have hb := block_bound (by omega : 1 < q) e
  have h₁ : p^j < q^(e+1) := by
    rw [← hblk, pow_succ']
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < q-1)).trans_lt hb
  have h₂ : q ≤ 3^j := (pure_base hs hd hblk hj).trans
    (Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by decide : 2 < 3) hj.ne'))
  apply (Nat.pow_lt_pow_iff_left hj.ne').mp
  rw [← pow_mul, mul_comm, pow_mul]
  exact h₁.trans_le (Nat.pow_le_pow_left h₂ _)

end MO461219.OddPower

end

section
-- MO461219.Odd.Pure


/-!
# Pure blocks on a neighbor of 2p^k

Write k=aj+b with 0≤b<j and 1+q+...+q^e=p^j.
Modulo q^e we have (1-q)p^j = 1. A small a would force the
integer equality 2p^b = (q-1)^a, which violates exact multiplicity.
-/

namespace MO461219.OddPower

variable {x k q e p j a b : ℕ}

theorem pure_mod (hs : Neighbor x p k) (hd : q^e ∣ x)
    (hq : 3 ≤ q) (hblk : block q e = p^j) (hk : j*a+b = k) :
    Signed (q^e) (2*p^b) ((q-1)^a) := by
  have h₁ : Signed (q^e) ((q-1)*p^j) 1 := by
    right
    rw [← hblk,block_identity (by omega : 1 ≤ q)]
    exact (Nat.pow_dvd_pow q (Nat.le_succ _)).modEq_zero_nat
  have h₂ : Signed (q^e) ((q-1)^a*(2*p^k)) ((q-1)^a) := by
    simpa only [mul_one] using (hs.modEq hd).mul_left ((q-1)^a)
  have h₃ : Signed (q^e) ((q-1)^a*(2*p^k)) (2*p^b) := by
    rw [← hk, pow_add, pow_mul, show (q-1)^a * (2*((p^j)^a*p^b)) =
      ((q-1)*p^j)^a * (2*p^b) by rw [mul_pow];ring]
    simpa only [one_pow,one_mul] using (h₁.pow a).mul_right (2*p^b)
  exact h₃.symm.trans h₂

theorem pure_equal (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q)
    (he : 0 < e) (hblk : block q e = p^j) (h : 2*p^b = (q-1)^a) :
    b = 0 ∧ a = 1 ∧ q = 3 := by
  have hb : b = 0 := by
    by_contra hb
    have hd : p ∣ (q-1)^a := h ▸ dvd_mul_of_dvd_right (dvd_pow_self p hb) 2
    have hl := block_lte (by omega : 1 < q) hp ho (hp.dvd_of_dvd_pow hd) e
    rw [hblk,Nat.factorization_pow_self hp] at hl
    have hle : block q e ≤ e+1 := by
      rw [hblk,hl]; exact Nat.ordProj_le _ (by omega)
    have hgt := square_lower hq (show 1 ≤ e+1 by omega)
    rw [Nat.add_sub_cancel] at hgt
    nlinarith
  rw [hb, pow_zero,mul_one] at h
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h)
  have hqa : q-1 ≤ (q-1)^a := le_self_pow₀ (by omega) ha.ne'
  have heq : q = 3 := by omega
  rw [heq] at h
  exact ⟨hb, ((Nat.pow_right_injective (by decide : 2 ≤ 2)) (by
    change 2^a = 2^1;rw [pow_one];exact h.symm)),heq⟩

theorem pure_exponent (hs : Neighbor x p k) (hd : q^e ∣ x) (hex : ¬ q^(e+1) ∣ x)
    (hp : p.Prime) (ho : Odd p) (hp7 : 7 ≤ p) (hq : 3 ≤ q) (he : 0 < e)
    (hblk : block q e = p^j) (hj : 0 < j) : j*e ≤ k := by
  let a := k / j
  let b := k % j
  have hk : j*a+b = k := Nat.div_add_mod _ _
  have hb : b < j := Nat.mod_lt _ hj
  suffices h : e ≤ a from (Nat.mul_le_mul_left j h).trans (by omega)
  by_contra! ha
  have hl : 2*p^b + (q-1)^a < q^e := by
    have hi : 7*p^b ≤ p^j := (Nat.mul_le_mul_right _ hp7).trans
      (by rw [← pow_succ'];exact Nat.pow_le_pow_right hp.pos hb)
    rw [← hblk] at hi
    have hg := block_geometric_bound (by decide : 2 ≤ 3) hq e
    have hr : 3*(q-1)^a ≤ q^e := by
      have := Nat.mul_le_mul hq (Nat.pow_le_pow_left (Nat.sub_le q 1) a)
      rw [← pow_succ'] at this
      exact this.trans (Nat.pow_le_pow_right (by omega) ha)
    omega
  have hh := (pure_mod hs hd hq hblk hk).eq hl
  obtain ⟨hb₀,ha₁,hq₃⟩ := pure_equal hp ho hq he hblk hh
  have heq : j = k := by simpa only [hb₀,ha₁,mul_one,add_zero] using hk
  subst q
  have h : 2*p^k+1 = 3^(e+1) := by
    rw [← heq,← hblk]
    exact block_identity (by decide : 1 ≤ 3) _
  rcases hs with hs|hs
  · have h3 : 3 ∣ x := (dvd_pow_self _ he.ne').trans hd
    have hd₁ : 3 ∣ 2*p^k+1 := h.symm ▸ dvd_pow_self _ (by omega)
    omega
  · exact hex (dvd_of_eq (hs.trans h).symm)

end MO461219.OddPower

end

section
-- MO461219.Odd.Gap



/-!
# Separation of pure blocks of equal length

Modulo p the two bases are powers of one another. Lift to the entire
smaller block sum p^j since the common length is prime to p.
-/

namespace MO461219.OddPower

variable {p q r e j i a b l : ℕ}

theorem lift_lt (hp : p.Prime) (ho : Odd p) (hab : a < b) (hle : 0 < l)
    (hpl : ¬ p ∣ l) (hpa : ¬p ∣ b) (hm : a ≡ b [MOD p])
    (hh : a^l ≡ b^l [MOD p^j]) : a ≡ b [MOD p^j] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hi := padicValNat.pow_sub_pow ho hab ((Nat.modEq_iff_dvd' hab.le).mp hm)
    hpa hle.ne'
  rw [← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
      ← Nat.factorization_def _ hp,Nat.factorization_eq_zero_of_not_dvd hpl,add_zero] at hi
  have hlt := Nat.pow_lt_pow_left hab hle.ne'
  rw [Nat.modEq_iff_dvd' hlt.le,hp.pow_dvd_iff_le_factorization (by omega),hi] at hh
  rw [Nat.modEq_iff_dvd' hab.le,hp.pow_dvd_iff_le_factorization (by omega)]
  exact hh

theorem lift (hp : p.Prime) (ho : Odd p) (hle : 0 < l)
    (hpl : ¬ p ∣ l) (hm : a ≡ b [MOD p]) (hj : 0 < j)
    (ha : a^l ≡ 1 [MOD p^j]) (hb : b^l ≡ 1 [MOD p^j]) : a ≡ b [MOD p^j] := by
  have hn (t : ℕ) (h : t^l ≡ 1 [MOD p^j]) : ¬p ∣ t := by
    intro ht
    have htp : t^l ≡ 0 [MOD p] := (ht.trans (dvd_pow_self t hle.ne')).modEq_zero_nat
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      ((h.symm.of_dvd (dvd_pow_self p hj.ne')).trans htp))
  rcases lt_trichotomy a b with he | he | he
  · exact lift_lt hp ho he hle hpl (hn b hb) hm (ha.trans hb.symm)
  · rw [he]
  · exact (lift_lt hp ho he hle hpl (hn a ha) hm.symm (hb.trans ha.symm)).symm

theorem power_residue (hp : p.Prime) (ho : Odd p) (hl : l.Prime)
    (hpl : ¬p ∣ l) (hj : 0 < j) (hq : ¬ q ≡ 1 [MOD p])
    (hq' : q^l ≡ 1 [MOD p^j]) (hr' : r^l ≡ 1 [MOD p^j]) :
    ∃ u < l, q^u ≡ r [MOD p^j] := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact l.Prime := ⟨hl⟩
  letI : NeZero l := ⟨hl.ne_zero⟩
  have h (v : ℕ) (hv : v^l ≡ 1 [MOD p^j]) : (v : ZMod p)^l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (hv.of_dvd (dvd_pow_self p hj.ne'))
  have hne : (q : ZMod p) ≠ 1 := by
    intro he
    exact hq ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using he))
  have hpr : IsPrimitiveRoot (q : ZMod p) l := by
    simpa only [orderOf_eq_prime (h q hq') hne] using IsPrimitiveRoot.orderOf (q : ZMod p)
  obtain ⟨u,hu,hu'⟩ := hpr.eq_pow_of_pow_eq_one (h r hr')
  have hm : q^u ≡ r [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hu')
  refine ⟨u,hu,lift hp ho hl.pos hpl hm hj ?_ hr'⟩
  rw [← pow_mul,mul_comm u l,pow_mul]
  simpa using hq'.pow u

theorem block_strict {q : ℕ} (he : 0 < e) : q^e < block q e := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show block q (e+1) = block q e + q^(e+1) from Finset.sum_range_succ _ _]
  change q^(e+1) < block q e + q^(e+1)
  have := block_pos q e
  omega

theorem gap (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q) (hqr : q < r) (hr : r.Prime)
    (he : 0 < e) (hl : (e+1).Prime) (hpl : e+1 ∣ p-1)
    (hj : 0 < j) (h₁ : block q e = p^j) (h₂ : block r e = p^i) :
    p^j ≤ r ∧ j*e < i := by
  have hp1 := hp.one_lt
  have hlt : e+1 < p := by have := Nat.le_of_dvd (by omega : 0 < p-1) hpl;omega
  have hnd : ¬p ∣ e+1 := Nat.not_dvd_of_pos_of_lt (by omega) hlt
  have hs : block q e ≤ block r e := by
    apply Finset.sum_le_sum
    exact fun t _ => Nat.pow_le_pow_left hqr.le t
  have hi : j ≤ i := by rw [h₁,h₂] at hs;exact (Nat.pow_le_pow_iff_right hp1).mp hs
  have hn : ¬ q ≡ 1 [MOD p] := by
    intro hh
    have hd : p ∣ block q e := by rw [h₁];exact dvd_pow_self _ hj.ne'
    exact hnd (Nat.modEq_zero_iff_dvd.mp ((block_at_one hh e).symm.trans hd.modEq_zero_nat))
  have aux (t : ℕ) (ht : 1 < t) (hb : p^j ∣ block t e) : t^(e+1) ≡ 1 [MOD p^j] :=
    ((block_dvd_iff ht _ _).mp hb).of_dvd (dvd_mul_left _ _)
  obtain ⟨u,hu,hm⟩ := power_residue hp ho hl hnd hj hn
    (aux q (by omega) (dvd_of_eq h₁.symm)) (aux r hr.one_lt (h₂.symm ▸ Nat.pow_dvd_pow _ hi))
  have hqpow : q^u < p^j := (Nat.pow_le_pow_right (by omega : 0 < q) (show u ≤ e by omega)).trans_lt
    ((block_strict he).trans_eq h₁)
  have hb : p^j ≤ r := by
    by_contra! ht
    have heq := hm.eq_of_lt_of_lt hqpow ht
    by_cases hu0 : u = 0
    · simp [hu0] at heq;omega
    have hd : q ∣ r := heq ▸ dvd_pow_self q hu0
    exact (by omega : q ≠ 1) ((Nat.dvd_prime hr).mp hd |>.resolve_right hqr.ne)
  refine ⟨hb,(Nat.pow_lt_pow_iff_right hp1).mp ?_⟩
  rw [pow_mul,← h₂]
  exact (Nat.pow_le_pow_left hb e).trans_lt (block_strict he)

end MO461219.OddPower

end

section
-- MO461219.Odd.Groups


/-!
# Grouping by pure length

Each group of pure blocks of length d costs strictly less than k/(d-2)
of the total exponent. Besides its least base, the whole group adds a
factor at most (p-1)/(p-2) to the abundancy.
-/

namespace MO461219.OddPower

open Finset

variable {x p k q r d e : ℕ}

def length (x q : ℕ) := x.factorization q + 1
def val (x p q : ℕ) := (block q (x.factorization q)).factorization p
def extra (x p q : ℕ) := rest p (block q (x.factorization q))

def pureSet (x p : ℕ) := x.primeFactors.filter (fun q => extra x p q = 1)
def otherSet (x p : ℕ) := x.primeFactors.filter (fun q => extra x p q ≠ 1)
def lengths (x p : ℕ) := (pureSet x p).image (length x)
def group (x p d : ℕ) := (pureSet x p).filter (fun q => length x q = d)

theorem extra_pos (x p q : ℕ) : 0 < extra x p q := rest_pos _ (block_pos _ _)

theorem block_eq (x p q : ℕ) :
    block q (x.factorization q) = extra x p q * p^(val x p q) := by
  rw [mul_comm];exact (part_rest p _).symm

/-- The common part of the unscaled and scaled block arguments. -/
structure Basic (x p : ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  odd_x : Odd x

namespace Basic

variable (C : Basic x p)
include C

theorem three : 3 ≤ p := by
  have := C.prime.two_le
  have := Nat.odd_iff.mp C.odd
  omega

theorem pure_info (h : q ∈ pureSet x p) :
    q.Prime ∧ 3 ≤ q ∧ 0 < val x p q ∧
    block q (x.factorization q) = p^(val x p q) ∧
    (length x q).Prime ∧ 3 ≤ length x q ∧ length x q ∣ p-1 := by
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  obtain ⟨hqp,hq,he⟩ := odd_block_facts C.odd_x hm
  have heq := block_eq x p q
  rw [ht,one_mul] at heq
  have hj : 0 < val x p q := by
    have hi := block_gt_one (by omega : 0 < q) he
    by_contra! hn
    rw [heq,show val x p q = 0 by omega,pow_zero] at hi
    omega
  exact ⟨hqp,hq,hj,heq,prime_length C.prime C.odd hq (hqp.odd_of_ne_two (by omega)) he ht⟩

theorem length_facts (hd : d ∈ lengths x p) :
    d.Prime ∧ 3 ≤ d ∧ d ∣ p-1 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  exact (C.pure_info hq).2.2.2.2

theorem separate (hq : q ∈ group x p d) (hr : r ∈ group x p d) (hqr : q < r) :
    p^(val x p q) ≤ r ∧ val x p q * (d-1) < val x p r := by
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  obtain ⟨hm',he'⟩ := mem_filter.mp hr
  obtain ⟨_,h3,hj,hb,hl,h3',hd⟩ := C.pure_info hm
  obtain ⟨hr',_,_,hb',_⟩ := C.pure_info hm'
  have hle : x.factorization q = x.factorization r := by unfold length at he he';omega
  have heq : x.factorization q = d-1 := by unfold length at he;omega
  rw [← hle] at hb'
  rw [← heq]
  apply gap C.prime C.odd h3 hqr hr' _ hl hd hj hb hb'
  unfold length at h3';omega

theorem group_sum_aux {s : Finset ℕ} (hsub : s ⊆ group x p d) (hs : s.Nonempty) :
    (d-2)*(∑ q ∈ s, val x p q) < (d-1)*val x p (s.max' hs) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let r := s.max' hs
    have hr : r ∈ s := s.max'_mem hs
    obtain ⟨hm,he⟩ := mem_filter.mp (hsub hr)
    obtain ⟨_,_,hj,_,_,hd,_⟩ := C.pure_info hm
    have hde : d-1 = d-2+1 := by omega
    change _ < (d-1)*val x p r
    rw [← sum_erase_add _ (val x p) hr, mul_add, hde, add_mul, one_mul]
    rcases (s.erase r).eq_empty_or_nonempty with hz|ht
    · rw [hz,sum_empty,mul_zero];omega
    let q := (s.erase r).max' ht
    have hq : q ∈ s.erase r := (s.erase r).max'_mem ht
    have hqr : q < r := lt_of_le_of_ne (s.le_max' q (mem_of_mem_erase hq)) (mem_erase.mp hq).1
    have ht' := ih _ (erase_ssubset hr) ((erase_subset _ _).trans hsub) ht
    have hb := (C.separate (hsub (mem_of_mem_erase hq)) (hsub hr) hqr).2
    rw [mul_comm] at hb
    change _ < (d-1)*val x p q at ht'
    omega

end Basic

structure Context (x p k : ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  seven : 7 ≤ p
  pos : 0 < k
  side : Neighbor x p k

namespace Context

variable (C : Context x p k)
include C

theorem odd_x : Odd x := by
  have := C.side
  unfold Neighbor at this
  rw [Nat.odd_iff];omega

theorem basic : Basic x p := ⟨C.prime,C.odd,C.odd_x⟩

theorem pure_info (h : q ∈ pureSet x p) :
    q.Prime ∧ 3 ≤ q ∧ 0 < val x p q ∧
    block q (x.factorization q) = p^(val x p q) ∧
    (length x q).Prime ∧ 3 ≤ length x q ∧ length x q ∣ p-1 :=
  C.basic.pure_info h

theorem pure_cost (h : q ∈ pureSet x p) : val x p q * x.factorization q ≤ k := by
  obtain ⟨hp,hq,hj,hb,_,hl,_⟩ := C.pure_info h
  have he : 0 < x.factorization q := by unfold length at hl;omega
  have hn : ¬ q^(x.factorization q+1) ∣ x := by
    rw [hp.pow_dvd_iff_le_factorization C.odd_x.pos.ne'];omega
  exact pure_exponent C.side (Nat.ordProj_dvd _ _) hn C.prime C.odd C.seven hq he hb hj

theorem length_info (hd : d ∈ lengths x p) :
    d.Prime ∧ 3 ≤ d ∧ d ∣ p-1 ∧ p < 3^d := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  obtain ⟨_,h3,hj,hb,hl,hl3,hdiv⟩ := C.pure_info hq
  exact ⟨hl,hl3,hdiv,pure_upper C.side (Nat.dvd_of_mem_primeFactors
    (mem_filter.mp hq).1) hb hj h3⟩

theorem group_sum (hd : d ∈ lengths x p) :
    (d-2)*(∑ q ∈ group x p d, val x p q) < k := by
  obtain ⟨q,hq,he⟩ := mem_image.mp hd
  have hs : (group x p d).Nonempty := ⟨q,mem_filter.mpr ⟨hq,he⟩⟩
  refine (C.basic.group_sum_aux (Subset.refl _) hs).trans_le ?_
  obtain ⟨hm,hl⟩ := mem_filter.mp ((group x p d).max'_mem hs)
  unfold length at hl
  rw [show d-1 = x.factorization ((group x p d).max' hs) by omega,mul_comm]
  exact C.pure_cost hm

theorem pure_sum (hne : (lengths x p).Nonempty) (hd : ∀ l ∈ lengths x p, d ≤ l) :
    (d-2)*(∑ q ∈ pureSet x p, val x p q) < (lengths x p).card*k := by
  have hf := sum_fiberwise_of_maps_to (s := pureSet x p) (t := lengths x p) (g := length x)
    (fun q hq => mem_image_of_mem _ hq) (val x p)
  rw [← hf,mul_sum]
  have := sum_lt_sum_of_nonempty (f := fun l => (d-2)*(∑ q ∈ group x p l, val x p q))
    (g := fun _ => k) hne (fun l hl =>
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hd _ hl) 2)).trans_lt (C.group_sum hl))
  simpa only [group,sum_const,smul_eq_mul] using this

end Context

end MO461219.OddPower

end

section
-- MO461219.Odd.Lengths


/-!
# Counting distinct lengths

Each pure length is an odd prime dividing the same p-1. The offset of
the neighbor also gives p < 3^d for each length d. We treat short lengths
by elementary inequalities on repunits with base at most 2^j+1.
-/

namespace MO461219.OddPower

open Finset

variable {x p k q d j : ℕ}

theorem power_base_sq (hj : 2 ≤ j) : (2^j + 1)^2 ≤ 5^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    rw [pow_succ 2, pow_succ 5]
    nlinarith only [ih,Nat.zero_le (2^j)]

theorem base_bound_sq {e : ℕ} (hq : 3 ≤ q) (hj : 2 ≤ j)
    (he : block q e = p^j) (hu : q ≤ 2^j+1) :
    2*p^2 < 3*5^e := by
  have h₁ : q^2 ≤ 5^j := (Nat.pow_le_pow_left hu 2).trans (power_base_sq hj)
  have h₂ : 2*p^j < 3*q^e := by rw [← he];exact block_geometric_bound (by decide) hq e
  have h₃ : 2^j*3^2 ≤ 3^j*2^2 := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hj
    rw [hl,pow_add,pow_add]
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) l
    nlinarith only [this]
  have h₄ := Nat.pow_lt_pow_left h₂ (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm e 2,pow_mul q] at h₄
  have h₅ := Nat.pow_le_pow_left h₁ e
  rw [← pow_mul 5,mul_comm j e] at h₅
  apply (Nat.pow_lt_pow_iff_left (show j ≠ 0 by omega)).mp
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm 2 j]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^2)
  nlinarith only [Nat.mul_lt_mul_of_pos_left h₄ (by positivity : 0 < 2^j),
    Nat.mul_le_mul_left (2^j*3^2) h₅,Nat.mul_le_mul_right (5^(e*j)) h₃]

namespace Basic

variable (C : Basic x p)
include C

theorem product_lengths {s : Finset ℕ} (h : s ⊆ lengths x p) :
    2 * ∏ l ∈ s, l < p := by
  have hp := C.three
  have hsub : insert 2 s ⊆ (p-1).primeFactors := by
    intro l hl
    apply Nat.mem_primeFactors.mpr
    rcases mem_insert.mp hl with h₂|hs
    · subst l
      have := Nat.odd_iff.mp C.odd
      exact ⟨Nat.prime_two,by omega,by omega⟩
    · obtain ⟨hlp,_,hd⟩ := C.length_facts (h hs)
      exact ⟨hlp,hd,by omega⟩
  have hdiv := (prod_dvd_prod_of_subset _ _ (fun a => a) hsub).trans (Nat.prod_primeFactors_dvd (p-1))
  have hnot : 2 ∉ s := by
    intro h₂
    have := (C.length_facts (h h₂)).2.1
    omega
  rw [prod_insert hnot] at hdiv
  have := Nat.le_of_dvd (by omega : 0 < p-1) hdiv
  omega

theorem count_lower (hd : ∀ l ∈ lengths x p, d ≤ l) :
    2*d^(lengths x p).card < p := by
  have hle := prod_le_prod (s := lengths x p) (f := fun _ => d) (g := fun i => i)
    (fun _ _ => Nat.zero_le _) hd
  rw [prod_const] at hle
  exact (Nat.mul_le_mul_left 2 hle).trans_lt (C.product_lengths (Subset.refl _))

end Basic

namespace Context

variable (C : Context x p k)
include C

theorem length_cases (hd : d ∈ lengths x p) :
    (p = block 3 (d-1)) ∨ (2*p^2 < 3*5^(d-1)) := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  obtain ⟨_,h₃,hj,hb,_⟩ := C.pure_info hq
  have hu := pure_base C.side (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1) hb hj
  rw [length,Nat.add_sub_cancel]
  by_cases he : val x p q = 1
  · left
    rw [he,pow_one] at hb hu
    rw [show q = 3 by omega] at hb ⊢
    exact hb.symm
  · right
    exact base_bound_sq h₃ (by omega : 2 ≤ val x p q) hb hu

theorem length_three (hd : 3 ∈ lengths x p) : p = 13 := by
  rcases C.length_cases hd with h|h
  · exact h.trans (by decide)
  · have := C.seven
    norm_num at h
    nlinarith

theorem length_five (hd : 5 ∈ lengths x p) : p = 11 := by
  rcases C.length_cases hd with h|h
  · have he : p = 121 := h.trans (by decide)
    exact False.elim ((by decide : ¬Nat.Prime 121) (he ▸ C.prime))
  · have := C.seven
    norm_num at h
    have hlt : p < 31 := by nlinarith
    have ht : ∀ y : Fin 31, y.val.Prime → 7 ≤ y.val → 5 ∣ y.val-1 → y.val = 11 :=
      by decide +kernel
    exact ht ⟨p,hlt⟩ C.prime C.seven (C.length_info hd).2.2.1

theorem eleven (hne : (lengths x p).Nonempty) : 11 ≤ p := by
  by_contra! hlt
  have hp := C.prime
  have h7 := C.seven
  obtain ⟨l,hl⟩ := hne
  obtain ⟨hlp,h3,hd,_⟩ := C.length_info hl
  have ht : ∀ y : Fin 11, y.val.Prime → 7 ≤ y.val → y.val = 7 := by decide +kernel
  have h : p = 7 := ht ⟨p,hlt⟩ hp h7
  have hd' : l ∣ 6 := by simpa [h] using hd
  have := Nat.le_of_dvd (by decide : 0 < 6) hd'
  have hle : l = 3 := by
    rcases (by omega : l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6) with rfl|rfl|rfl|rfl <;>
      first | rfl | contradiction
  have := C.length_three (hle ▸ hl)
  omega

theorem product_lengths {s : Finset ℕ} (h : s ⊆ lengths x p) :
    2 * ∏ l ∈ s, l < p :=
  C.basic.product_lengths h

theorem count_lower (hd : ∀ l ∈ lengths x p, d ≤ l) :
    2*d^(lengths x p).card < p :=
  C.basic.count_lower hd

theorem count_seven (h : 7 ∈ lengths x p) (hd : ∀ l ∈ lengths x p, 7 ≤ l) :
    (lengths x p).card ≤ 2 := by
  have hu : p ≤ 1093 := by
    rcases C.length_cases h with he|he
    · exact (he.trans (by decide : block 3 (7-1) = 1093)).le
    · norm_num at he
      nlinarith
  by_contra! hg
  have hpred (l : ℕ) (hl : l ∈ (lengths x p).erase 7) : 9 ≤ l := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hl
    have := hd l hm
    have := Nat.odd_iff.mp ((C.length_info hm).1.odd_of_ne_two (by omega))
    omega
  have hi := prod_le_prod (s := (lengths x p).erase 7) (f := fun _ => 9) (g := fun i => i)
    (fun _ _ => Nat.zero_le _) hpred
  rw [prod_const] at hi
  have hsz := card_erase_add_one h
  have hlow := (Nat.pow_le_pow_right (by decide : 0 < 9)
    (show 2 ≤ ((lengths x p).erase 7).card by omega)).trans hi
  have hlo := C.product_lengths (Subset.refl _)
  rw [← mul_prod_erase _ (fun a => a) h] at hlo
  omega

theorem count_eleven (h : 11 ∈ lengths x p) (hd : ∀ l ∈ lengths x p, 11 ≤ l) :
    (lengths x p).card ≤ 3 := by
  have hp := C.prime
  rcases C.length_cases h with he|he
  · have ht : p = 88573 := he.trans (by decide)
    exact False.elim ((Nat.not_prime_mul (by decide : 23 ≠ 1) (by decide : 3851 ≠ 1))
      (show Nat.Prime 88573 by rwa [←ht]))
  · norm_num at he
    by_contra! hh
    have := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 11)
      (show 4 ≤ (lengths x p).card from hh))).trans_lt (C.count_lower hd)
    nlinarith

end Context

end MO461219.OddPower

end

section
-- MO461219.Odd.Count


/-!
# A bound for the least pure length

For r different lengths with least d≥7 we have d≥2r+3.
-/

namespace MO461219.OddPower

open Finset

variable {x p k q d j r : ℕ}

theorem exponential (hr : 5 ≤ r) : 3*9^r ≤ 2*11^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    rw [pow_succ,pow_succ]
    omega

namespace Context

variable (C : Context x p k)
include C

theorem least_ge (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l) (h7 : 7 ≤ d) :
    2*(lengths x p).card+3 ≤ d := by
  by_cases he : d = 7
  · subst d
    have := C.count_seven h hd
    omega
  obtain ⟨hl,_,_,h3⟩ := C.length_info h
  have hodd := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
  have h11 : 11 ≤ d := by
    by_contra! hno
    have he9 : d = 9 := by omega
    exact (by decide : ¬ Nat.Prime 9) (he9 ▸ hl)
  by_contra! hsmall
  let r := (lengths x p).card
  have hh : d ≤ 2*r+1 := by unfold r;omega
  have h5 : 5 ≤ r := by omega
  have ha : 3^d ≤ 3*9^r := by
    rw [show 9=3^2 by decide,← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hh
  have hb := C.count_lower (d := 11) (fun l hl => h11.trans (hd l hl))
  exact ((h3.trans_le ha).trans_le (exponential h5)).not_ge hb.le

theorem short (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l) (h7 : d < 7) :
    (lengths x p).card = 1 ∧ (d=3 ∧ p=13 ∨ d=5 ∧ p=11) := by
  obtain ⟨hl,h3,_⟩ := C.length_info h
  have hodd := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
  have hpair : d=3 ∧ p=13 ∨ d=5 ∧ p=11 := by
    rcases (by omega : d = 3 ∨ d = 5) with rfl|rfl
    · exact .inl ⟨rfl,C.length_three h⟩
    · exact .inr ⟨rfl,C.length_five h⟩
  have hpos := card_pos.mpr (show (lengths x p).Nonempty from ⟨d,h⟩)
  refine ⟨?_,hpair⟩
  by_contra hh
  have hgt := (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left h3 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < d) (show 2 ≤ (lengths x p).card by omega)))).trans_lt
      (C.count_lower hd)
  omega

theorem count_four (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l)
    (hr : 4 ≤ (lengths x p).card) : 13 ≤ d := by
  have h7 : 7 ≤ d := le_of_not_gt (fun hsmall => by
    have := C.short h hd hsmall
    omega)
  have hge := C.least_ge h hd h7
  have hl := (C.length_info h).1
  have := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
  by_contra! hn
  have he : d = 11 := by omega
  subst d
  have := C.count_eleven h hd
  omega

theorem length_three_base (hq : q ∈ pureSet x p) (h₃ : length x q = 3) :
    q = 3 ∧ val x p q = 1 ∧ x.factorization q = 2 := by
  have he : x.factorization q = 2 := by unfold length at h₃;omega
  obtain ⟨_,h3,hj,hb,_⟩ := C.pure_info hq
  have hu := pure_base C.side (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1) hb hj
  have hj1 : val x p q = 1 := by
    by_contra hh
    have hx := base_bound_sq h3 (by omega : 2 ≤ val x p q) hb hu
    rw [he] at hx
    have := C.seven
    nlinarith
  rw [hj1,pow_one] at hu
  exact ⟨by omega,hj1,he⟩

theorem three_sum (h : 3 ∈ lengths x p) :
    (∑ q ∈ pureSet x p, val x p q) = 1 ∧ 3 ≤ k ∧ x = 2*p^k+1 := by
  have hp := C.length_three h
  have hd : ∀ l ∈ lengths x p, 3 ≤ l := fun l hl => (C.length_info hl).2.1
  obtain ⟨hc,_⟩ := C.short h hd (by decide)
  have hl : lengths x p = {3} := card_eq_one.mp hc |>.elim (fun l hl => by
    rw [hl,mem_singleton] at h
    rwa [h])
  obtain ⟨q,hq,he⟩ := mem_image.mp h
  obtain ⟨rfl,hj,h2⟩ := C.length_three_base hq he
  have hset : pureSet x p = {3} := by
    ext q
    rw [mem_singleton]
    constructor
    · intro hq'
      refine (C.length_three_base hq' ?_).1
      have hi : length x q ∈ lengths x p := mem_image_of_mem _ hq'
      rwa [hl,mem_singleton] at hi
    · rintro rfl;exact hq
  have h9 : 9 ∣ x := by
    have := Nat.ordProj_dvd x 3
    rw [h2] at this
    exact this
  have hmod : p^k ≡ 1 [MOD 3] := by
    rw [hp];simpa using (show 13 ≡ 1 [MOD 3] by decide).pow k
  have hx : x = 2*p^k+1 := by
    rcases C.side with hs|hs
    · unfold Nat.ModEq at hmod;omega
    · exact hs
  have hk : 3 ≤ k := by
    have hpos := C.pure_cost hq
    rw [hj,h2] at hpos
    by_contra! hh
    rw [hx,hp] at h9
    rw [show k = 2 by omega] at h9
    contradiction
  rw [hset,sum_singleton,hj]
  exact ⟨rfl,hk,hx⟩

end Context

end MO461219.OddPower

end

section
-- MO461219.Completion



/-!
# Exact completion at the three consecutive integers

We may remove one prime of multiplicity one on each side even when
the two remaining cofactors have arbitrarily many repeated factors.
There is a constant divisibility test and a separate totient test.
-/

namespace MO461219

/-- Both factorizations have a final prime to exponent one. -/
structure Ends (n A B s t : ℕ) : Prop where
  lower : A * s + 1 = 2 * n
  upper : B * t = 2 * n + 1
  sp : s.Prime
  tp : t.Prime
  sc : A.Coprime s
  tc : B.Coprime t

def coeff (A B : ℕ) := sigma A * sigma B
def constTerm (A B : ℕ) := coeff A B * (A - 1) * (B + 1)
def linear (A B n : ℕ) := 2 * coeff A B * (2 * n + A + B)

namespace Ends

variable {n A B s t : ℕ} (h : Ends n A B s t)
include h

theorem pos : 0 < n ∧ 0 < A ∧ 0 < B := by
  have h₁ := h.lower
  have h₂ := h.upper
  have ha : A ≠ 0 := by rintro rfl; simp at h₁; omega
  have hb : B ≠ 0 := by rintro rfl; simp at h₂
  omega

theorem lower_scaled :
    A * sigma (2 * n - 1) = sigma A * (2 * n + (A - 1)) := by
  have hl : 2 * n - 1 = A * s := by have := h.lower; omega
  have he : 2 * n + (A - 1) = A * (s + 1) := by
    rw [mul_add, mul_one]
    have := h.lower
    have := h.pos.2.1
    omega
  rw [hl, sigma_mul h.sc, sigma_prime h.sp, he]
  ring

theorem upper_scaled :
    B * sigma (2 * n + 1) = sigma B * (2 * n + (B + 1)) := by
  rw [← h.upper, sigma_mul h.tc, sigma_prime h.tp,
    show 2 * n + (B + 1) = B * (t + 1) by rw [mul_add, mul_one, h.upper]; omega]
  ring

theorem polynomial :
    A * B * (sigma (2 * n - 1) * sigma (2 * n + 1)) =
      n * linear A B n + constTerm A B := by
  rw [mul_mul_mul_comm, h.lower_scaled, h.upper_scaled]
  have ha : A - 1 + 1 = A := Nat.sub_add_cancel h.pos.2.1
  unfold linear constTerm coeff
  nlinarith only [congrArg (fun z => 2 * n * sigma A * sigma B * z) ha]

/-- An exact criterion, without division until its remainder is known. -/
theorem quotient (J : ℕ) :
    sigma (2 * n - 1) * sigma (2 * n + 1) = J * n * (2 * n).totient ↔
      n * linear A B n + constTerm A B = A * B * (J * n * (2 * n).totient) := by
  rw [← h.polynomial]
  exact (mul_right_inj' (mul_pos h.pos.2.1 h.pos.2.2).ne').symm

theorem covered_iff :
    Covered n ↔ n ∣ constTerm A B ∧
      A * B * (2 * n).totient ∣ linear A B n + constTerm A B / n := by
  obtain ⟨hn, ha, hb⟩ := h.pos
  rw [Covered, ← Nat.mul_dvd_mul_iff_left (mul_pos ha hb), h.polynomial,
    show A * B * (n * (2 * n).totient) = n * (A * B * (2 * n).totient) by ring]
  have aux (hd : n ∣ constTerm A B) :
      n * linear A B n + constTerm A B = n * (linear A B n + constTerm A B / n) := by
    rw [mul_add, Nat.mul_div_cancel' hd]
  constructor
  · intro hc
    have hd := (Nat.dvd_add_right (dvd_mul_right n (linear A B n))).mp
      (dvd_trans (dvd_mul_right _ _) hc)
    rw [aux hd, Nat.mul_dvd_mul_iff_left hn] at hc
    exact ⟨hd, hc⟩
  · rintro ⟨hd, hc⟩
    rwa [aux hd, Nat.mul_dvd_mul_iff_left hn]

theorem finite (hA : 1 < A) (hc : Covered n) :
    n ∈ (constTerm A B).divisors := by
  rw [Nat.mem_divisors]
  refine ⟨(h.covered_iff.mp hc).1, ?_⟩
  have sa := sigma_pos h.pos.2.1
  have sb := sigma_pos h.pos.2.2
  exact (mul_pos (mul_pos (mul_pos sa sb) (Nat.sub_pos_of_lt hA)) (Nat.succ_pos B)).ne'

end Ends

/-- The scaled companion condition from a prime upper neighbor. -/
theorem prime_upper_iff {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime) :
    Covered n ↔ ∃ K : ℕ, 2 * sigma (2 * n - 1) = n * K ∧
      (2 * n).totient ∣ K * (n + 1) := by
  rw [Covered, sigma_prime hu,
    show sigma (2 * n - 1) * (2 * n + 1 + 1) =
      2 * sigma (2 * n - 1) * (n + 1) by ring]
  have hn' : 0 < n := by omega
  constructor
  · intro h
    have hc : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    obtain ⟨K, hK⟩ := hc.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) h)
    rw [hK, mul_assoc n K, Nat.mul_dvd_mul_iff_left hn'] at h
    exact ⟨K, hK, h⟩
  · rintro ⟨K, hK, h⟩
    rwa [hK, mul_assoc n K, Nat.mul_dvd_mul_iff_left hn']

/-- This accounts for both repeated factors and immediate predecessors. -/
theorem multiplier_gcd {n K : ℕ} (h : (2 * n).totient ∣ K * (n + 1)) :
    n.gcd (2 * n).totient ∣ K := by
  have hc : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact (hc.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right
    (dvd_trans (Nat.gcd_dvd_right _ _) h)

theorem totient_extend {a q : ℕ} (hp : q.Prime) (ho : Odd q) (ha : ¬ q ∣ a) :
    (2 * (a * q)).totient = (2 * a).totient * (q - 1) := by
  rw [← mul_assoc, Nat.totient_mul ((Nat.coprime_two_left.mpr ho).mul_left
    (hp.coprime_iff_not_dvd.mpr ha).symm), Nat.totient_prime hp]

private theorem positive_gap {b c t u : ℕ} (hu : 0 < u) (he : b * t = c * t + u) :
    c < b ∧ (b - c) * t = u := by
  have hlt : c < b := Nat.lt_of_mul_lt_mul_right (by rw [he]; omega : c * t < b * t)
  exact ⟨hlt, by rw [Nat.sub_mul, he]; omega⟩

/-- Exact scaled completion, including the divisibility of the numerator
by the positive denominator. A rounded value of q alone is insufficient. -/
theorem scaled_completion {a q K J : ℕ} (hp : q.Prime) (ho : Odd q)
    (ha : ¬ q ∣ a) (hk : 0 < K) :
    J * (2 * (a * q)).totient = K * (a * q + 1) ↔
      K * a < J * (2 * a).totient ∧
        (J * (2 * a).totient - K * a) * (q - 1) = K * (a + 1) := by
  rw [totient_extend hp ho ha, ← mul_assoc,
    show K * (a * q + 1) = K * a * (q - 1) + K * (a + 1) by
      nlinarith only [congrArg (K * a * ·) (Nat.sub_add_cancel hp.one_lt.le)]]
  constructor
  · exact positive_gap (mul_pos hk (Nat.succ_pos _))
  · rintro ⟨h, he⟩
    rw [← he, ← add_mul, Nat.add_sub_of_le h.le]

theorem scaled_last_prime {a q K J : ℕ} (hp : q.Prime) (ho : Odd q)
    (ha : ¬ q ∣ a) (hk : 0 < K) (he : J * (2 * (a * q)).totient = K * (a * q + 1)) :
    q = 1 + K * (a + 1) / (J * (2 * a).totient - K * a) := by
  obtain ⟨hlt, hmul⟩ := (scaled_completion hp ho ha hk).mp he
  rw [Nat.div_eq_of_eq_mul_right (Nat.sub_pos_of_lt hlt) hmul.symm,
    Nat.add_sub_of_le hp.one_lt.le]

/-- For a last power q^(e+1), q^e must divide the multiplier. -/
theorem repeated_completion {a q K J e : ℕ} (hp : q.Prime) (ho : Odd q)
    (ha : ¬ q ∣ a) (hk : 0 < K) :
    J * (2 * (a * q ^ (e + 1))).totient = K * (a * q ^ (e + 1) + 1) ↔
      q ^ e ∣ K ∧ K * a < J * (2 * a).totient ∧
        (J * (2 * a).totient - K * a) * (q - 1) = K * a + K / q ^ e := by
  have hc : (2 * a).Coprime q := (Nat.coprime_two_left.mpr ho).mul_left
    (hp.coprime_iff_not_dvd.mpr ha).symm
  rw [← mul_assoc 2 a, Nat.totient_mul (hc.pow_right _), Nat.totient_prime_pow hp
    (Nat.succ_pos e), Nat.succ_sub_one, pow_succ]
  have hqe := pow_pos hp.pos e
  have rearrange (hd : q ^ e ∣ K) :
      K * (a * (q ^ e * q) + 1) = q ^ e * (K * a * (q - 1) + (K * a + K / q ^ e)) := by
    nlinarith only [congrArg (fun z => K * a * q ^ e * z) (Nat.sub_add_cancel hp.one_lt.le),
      Nat.mul_div_cancel' hd]
  rw [show J * ((2 * a).totient * (q ^ e * (q - 1))) =
    q ^ e * (J * (2 * a).totient * (q - 1)) by ring]
  constructor
  · intro he
    have hd : q ^ e ∣ K := by
      have h₁ : q ^ e ∣ K * (a * (q ^ e * q) + 1) := he ▸ dvd_mul_right _ _
      rw [mul_add, mul_one] at h₁
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)).mp h₁
    rw [rearrange hd, mul_right_inj' hqe.ne'] at he
    have ht : 0 < K / q ^ e := Nat.div_pos (Nat.le_of_dvd hk hd) hqe
    exact ⟨hd, positive_gap (by omega : 0 < K * a + K / q ^ e) he⟩
  · rintro ⟨hd, h, he⟩
    rw [rearrange hd, ← he, ← add_mul, Nat.add_sub_of_le h.le]

/-- A final prime in n, and a final prime in each neighbor. -/
def mainTerm (a A B J : ℕ) := A * B * J * a * (2 * a).totient
def correction (a A B : ℕ) := 2 * coeff A B * a * (2 * a + A + B)

theorem Ends.central {a q A B s t : ℕ} (h : Ends (a * q) A B s t)
    (hp : q.Prime) (ho : Odd q) (ha : ¬ q ∣ a) (J : ℕ) :
    sigma (2 * (a * q) - 1) * sigma (2 * (a * q) + 1) =
      J * (a * q) * (2 * (a * q)).totient ↔
    4 * coeff A B * a ^ 2 < mainTerm a A B J ∧
      (mainTerm a A B J - 4 * coeff A B * a ^ 2) * (q * (q - 1)) =
        correction a A B * q + constTerm A B := by
  rw [h.quotient, totient_extend hp ho ha, eq_comm,
    show A * B * (J * (a * q) * ((2 * a).totient * (q - 1))) =
      mainTerm a A B J * (q * (q - 1)) by unfold mainTerm; ring,
    show a * q * linear A B (a * q) + constTerm A B =
      4 * coeff A B * a ^ 2 * (q * (q - 1)) + (correction a A B * q + constTerm A B) by
        unfold linear correction
        nlinarith only [congrArg (fun z => 4 * coeff A B * a ^ 2 * q * z)
          (Nat.sub_add_cancel hp.one_lt.le)]]
  have hap := Nat.pos_of_mul_pos_right h.pos.1
  have hqp := hp.pos
  have he : 0 < correction a A B * q + constTerm A B := by
    unfold correction coeff
    have := sigma_pos h.pos.2.1
    have := sigma_pos h.pos.2.2
    positivity
  constructor
  · exact positive_gap he
  · rintro ⟨h, he⟩
    rw [← he, ← add_mul, Nat.add_sub_of_le h.le]

/-- D(q-1) = E + C/q. Rearranging at two different primes would
make the left side strictly increase as the right side decreases. -/
theorem unique_central {q r D E C : ℕ} (hd : 0 < D) (hq : 0 < q) (hr : 0 < r)
    (h : D * (q * (q - 1)) = E * q + C)
    (h' : D * (r * (r - 1)) = E * r + C) : q = r := by
  have aux (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
      (fx : D * (x * (x - 1)) = E * x + C)
      (fy : D * (y * (y - 1)) = E * y + C) : x ≤ y := by
    by_contra! hgt
    have hs := Nat.mul_lt_mul_of_pos_left (by omega : y - 1 < x - 1)
      (mul_pos (mul_pos hd hx) hy)
    nlinarith only [hs, congrArg (· * y) fx, congrArg (· * x) fy, Nat.mul_le_mul_left C hgt.le]
  exact le_antisymm (aux q r hq hr h h') (aux r q hr hq h' h)

/-- Extra restriction on the predecessor of the last prime. -/
theorem Ends.predecessor {a q A B s t : ℕ} (h : Ends (a * q) A B s t)
    (hp : q.Prime) (ho : Odd q) (ha : ¬ q ∣ a) (hc : Covered (a * q)) :
    q - 1 ∣ correction a A B + constTerm A B := by
  obtain ⟨J, hJ⟩ := hc
  rw [mul_comm _ J, ← mul_assoc J] at hJ
  have he := ((h.central hp ho ha J).mp hJ).2
  have hd : q - 1 ∣ correction a A B * q + constTerm A B := by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [show correction a A B * q + constTerm A B =
    correction a A B * (q - 1) + (correction a A B + constTerm A B) by
      nlinarith only [congrArg (correction a A B * ·) (Nat.sub_add_cancel hp.one_lt.le)],
    Nat.dvd_add_right (dvd_mul_left _ _)] at hd
  exact hd

end MO461219

end

section
-- MO461219.Pair



/-!
# Completing a pair of primes above the center

For m+1 = cd put c+1 = hx and d+1 = hy with x,y coprime.
Then m = hH and H + x + y = hxy. Cancellation makes H coprime
to xy. A prime shared by H and h needs an extra valuation argument.
-/

namespace MO461219

structure UpperPair (n c d h x y H : ℕ) : Prop where
  eq : c * d = 2 * n + 1
  cp : c.Prime
  dp : d.Prime
  ne : c ≠ d
  cx : c + 1 = h * x
  dy : d + 1 = h * y
  xy : x.Coprime y
  center : 2 * n = h * H

theorem upper_pair {n c d : ℕ} (he : c * d = 2 * n + 1) (hc : c.Prime)
    (hd : d.Prime) (hne : c ≠ d) :
    ∃ h x y H, UpperPair n c d h x y H := by
  let h := (c + 1).gcd (d + 1)
  have h₁ : h ∣ c + 1 := Nat.gcd_dvd_left _ _
  have h₂ : h ∣ d + 1 := Nat.gcd_dvd_right _ _
  have h₃ : h ∣ 2 * n := by
    have ht := Nat.dvd_sub (dvd_mul_of_dvd_right h₂ c) h₁
    rw [mul_add, mul_one, he, show 2 * n + 1 + c - (c + 1) = 2 * n by omega] at ht
    exact ht
  exact ⟨h,(c+1)/h,(d+1)/h,(2*n)/h,he,hc,hd,hne,(Nat.mul_div_cancel' h₁).symm,
    (Nat.mul_div_cancel' h₂).symm,Nat.coprime_div_gcd_div_gcd
      (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)),(Nat.mul_div_cancel' h₃).symm⟩

theorem odd_center_factor {n : ℕ} (hn : 1 < n) (h : Covered n)
    (hc : ¬ (2 * n - 1).Prime) : ∃ q ∈ (2 * n).primeFactors, q ≠ 2 := by
  by_contra hno
  push Not at hno
  have hn2 : 2 ∣ 2 * n := dvd_mul_right _ _
  have he : (2 * n).primeFactors = {2} := by
    ext q
    rw [Finset.mem_singleton]
    exact ⟨hno q, fun hq => hq.symm ▸ Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,hn2,by omega⟩⟩
  have hx : (∏ q ∈ (2 * n).primeFactors, q ^ (2 * n).factorization q) = 2 * n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  rw [he,Finset.prod_singleton] at hx
  have hp := Nat.prime_two.factorization_pos_of_dvd (by omega : 2 * n ≠ 0) hn2
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [he,pow_succ'] at hx
  have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hx
  rw [← heq] at h hc hn
  have hepos : 1 ≤ e := by
    by_contra! hk
    have he0 : e = 0 := by omega
    simp [he0] at hn
  exact hc (power_two hepos h)

namespace UpperPair

variable {n c d h x y H : ℕ} (u : UpperPair n c d h x y H)
include u

theorem pos (hn : 1 < n) : 0 < h ∧ 0 < H ∧ 0 < x ∧ 0 < y := by
  have hm := u.center
  have hx := u.cx
  have hy := u.dy
  have hh : 0 < h * H := by omega
  have h₁ : 0 < h * x := by omega
  have h₂ : 0 < h * y := by omega
  exact ⟨Nat.pos_of_mul_pos_right hh,Nat.pos_of_mul_pos_left hh,Nat.pos_of_mul_pos_left h₁,
    Nat.pos_of_mul_pos_left h₂⟩

theorem expansion (hn : 1 < n) : H + x + y = h * (x * y) := by
  apply Nat.eq_of_mul_eq_mul_left (u.pos hn).1
  have he := u.eq
  rw [u.center] at he
  nlinarith only [he, u.cx, u.dy, congrArg₂ (· * ·) u.cx u.dy]

theorem coprime (hn : 1 < n) : H.Coprime (x * y) := by
  have he := u.expansion hn
  apply Nat.coprime_of_dvd
  intro p hp hH hxy
  have hboth : p ∣ H + x + y := he.symm ▸ dvd_mul_of_dvd_right hxy h
  rw [add_assoc, Nat.dvd_add_right hH] at hboth
  rcases hp.dvd_mul.mp hxy with hx | hy
  · exact hp.ne_one (Nat.eq_one_of_dvd_coprimes u.xy hx ((Nat.dvd_add_right hx).mp hboth))
  · exact hp.ne_one (Nat.eq_one_of_dvd_coprimes u.xy ((Nat.dvd_add_left hy).mp hboth) hy)

theorem sigma_eq : sigma (2 * n + 1) = h ^ 2 * (x * y) := by
  rw [← u.eq, sigma_mul ((Nat.coprime_primes u.cp u.dp).mpr u.ne), sigma_prime u.cp,
    sigma_prime u.dp, u.cx, u.dy]
  ring

theorem required (hn : 1 < n) (hc : ¬ (2 * n - 1).Prime) (hcov : Covered n) :
    ∀ p : ℕ, 2 * H.factorization p ≤ (sigma (2 * n - 1)).factorization p + 1 := by
  intro p
  by_cases hd : p ∣ H
  · by_cases hp : p.Prime
    · obtain ⟨hh,hH,hx,hy⟩ := u.pos hn
      have ht := center_double (by omega : 0 < 2 * n) (sigma_pos (by omega : 0 < 2 * n - 1))
        (sigma_pos (by omega : 0 < 2 * n + 1)) ((covered_scaled n).mp hcov) hp
        (.inr (odd_center_factor hn hcov hc))
      have hno := hp.coprime_iff_not_dvd.mp ((u.coprime hn).of_dvd_left hd)
      rw [u.sigma_eq, Nat.factorization_mul (pow_pos hh _).ne' (mul_pos hx hy).ne',
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hno, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul] at ht
      have hval : (2 * n).factorization p = h.factorization p + H.factorization p := by
        rw [u.center, Nat.factorization_mul hh.ne' hH.ne', Finsupp.add_apply]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime H hp]; omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega

theorem lower_dvd (hn : 1 < n) (hc : ¬ (2 * n - 1).Prime) (hcov : Covered n) :
    H ∣ sigma (2 * n - 1) := by
  rw [← Nat.factorization_le_iff_dvd (u.pos hn).2.1.ne' (sigma_pos (by omega : 0 < 2 * n - 1)).ne']
  intro p
  have := u.required hn hc hcov p
  omega

end UpperPair

end MO461219

end

section
-- MO461219.Surplus


/-!
# A center prime with a full second copy

An extra prime power in the product of the divisor sums can only go
into immediate predecessors or into the quotient. The latter is
bounded by the prime support of the three consecutive integers.
-/

namespace MO461219

open Finset

def AllPrimes (m : ℕ) := (m - 1).primeFactors ∪ m.primeFactors ∪ (m + 1).primeFactors

/-- J is the integer quotient after multiplying numerator and denominator by 2. -/
def QuotientAt (m J : ℕ) : Prop :=
  2 * (sigma (m - 1) * sigma (m + 1)) = m * m.totient * J

theorem has_quotient {n : ℕ} (h : Covered n) : ∃ J, QuotientAt (2 * n) J :=
  (covered_scaled n).mp h

theorem surplus {m J p : ℕ} (hm : 2 < m) (h : QuotientAt m J) (hp : p.Prime)
    (hd : p ∣ m) (hs : p ^ (2 * m.factorization p) ∣ sigma (m - 1) * sigma (m + 1)) :
    p ∣ J ∨ ∃ q ∈ m.primeFactors, p ∣ q - 1 := by
  have hm' : 0 < m := by omega
  have hL := sigma_pos (by omega : 0 < m - 1)
  have hU := sigma_pos (by omega : 0 < m + 1)
  unfold QuotientAt at h
  have hJ : 0 < J := Nat.pos_of_mul_pos_left
    (show 0 < m * m.totient * J by rw [← h]; positivity)
  have hval := (hp.pow_dvd_iff_le_factorization
    (show m * m.totient * J ≠ 0 from
      (mul_pos (mul_pos hm' (Nat.totient_pos.mpr hm')) hJ).ne')).mp
    (show p ^ (2 * m.factorization p) ∣ m * m.totient * J by
      rw [← h]; exact dvd_mul_of_dvd_right hs _)
  rw [Nat.factorization_mul (mul_pos hm' (Nat.totient_pos.mpr hm')).ne' hJ.ne',
    Nat.factorization_mul hm'.ne' (Nat.totient_pos.mpr hm').ne',
    Finsupp.add_apply,Finsupp.add_apply,predecessor_formula hm'] at hval
  by_contra hno
  push Not at hno
  have hz : (∑ q ∈ m.primeFactors, (q - 1).factorization p) = 0 :=
    sum_eq_zero (fun q hq => Nat.factorization_eq_zero_of_not_dvd (hno.2 q hq))
  rw [hz, Nat.factorization_eq_zero_of_not_dvd hno.1] at hval
  have := hp.factorization_pos_of_dvd hm'.ne' hd
  omega

theorem largest_surplus {m J p : ℕ} (hm : 2 < m) (h : QuotientAt m J)
    (hp : p.Prime) (hd : p ∣ m) (hmax : ∀ q ∈ m.primeFactors, q ≤ p)
    (hs : p ^ (2 * m.factorization p) ∣ sigma (m - 1) * sigma (m + 1)) : p ∣ J := by
  rcases surplus hm h hp hd hs with hj | ⟨q,hq,hpred⟩
  · exact hj
  have hb := hmax q hq
  have := (Nat.prime_of_mem_primeFactors hq).one_lt
  have := Nat.le_of_dvd (by omega : 0 < q - 1) hpred
  omega

theorem UpperPair.surplus {n c d h x y H J p : ℕ} (u : UpperPair n c d h x y H)
    (hn : 1 < n) (hj : QuotientAt (2 * n) J) (hp : p.Prime)
    (hd : p ∣ h) (hnH : ¬p ∣ H) :
    p ∣ J ∨ ∃ q ∈ (2 * n).primeFactors, p ∣ q - 1 := by
  have ht : p ∣ 2 * n := by rw [u.center]; exact dvd_mul_of_dvd_left hd _
  apply MO461219.surplus (by omega) hj hp ht
  obtain ⟨hh,hH,hx,hy⟩ := u.pos hn
  apply dvd_mul_of_dvd_right
  rw [u.sigma_eq]
  apply dvd_mul_of_dvd_left
  rw [u.center,Nat.factorization_mul hh.ne' hH.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnH, add_zero, mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd h p) _

theorem sigma_radical_bound {m : ℕ} (hm : 0 < m) :
    sigma m * predecessors m ≤ m * radical m := by
  have hprod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have he := prod_le_prod (s := m.primeFactors)
    (f := fun q => block q (m.factorization q) * (q - 1))
    (g := fun q => q ^ m.factorization q * q)
    (fun _ _ => Nat.zero_le _) (by
      intro q hq
      rw [mul_comm, mul_comm _ q]
      exact (block_bound (Nat.prime_of_mem_primeFactors hq).one_lt _).le)
  rwa [prod_mul_distrib,prod_mul_distrib,hprod,← sigma_blocks hm] at he

theorem quotient_bound {n J : ℕ} (hn : 1 < n) (h : QuotientAt (2 * n) J) :
    J * (∏ q ∈ AllPrimes (2 * n), (q - 1)) < 2 * ∏ q ∈ AllPrimes (2 * n), q := by
  let m := 2 * n
  have hm : 2 < m := by unfold m; omega
  have hlo : 0 < m - 1 := by omega
  have hhi : 0 < m + 1 := by omega
  have hpos : 0 < m := by omega
  have hc₁ : (m-1).Coprime m := by
    conv_rhs => rw [show m = m-1+1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)|>.symm
  have hc₂ : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hc₃ : (m-1).Coprime (m+1) := neighbors_coprime hn
  have hdis : Disjoint ((m-1).primeFactors ∪ m.primeFactors) (m+1).primeFactors :=
    disjoint_union_left.mpr ⟨hc₃.disjoint_primeFactors,hc₂.disjoint_primeFactors⟩
  change J * (∏ q ∈ AllPrimes m, (q-1)) < 2 * ∏ q ∈ AllPrimes m, q
  rw [AllPrimes, prod_union hdis, prod_union hc₁.disjoint_primeFactors,
      prod_union hdis, prod_union hc₁.disjoint_primeFactors]
  change J * (predecessors (m-1) * predecessors m * predecessors (m+1)) <
    2 * (radical (m-1) * radical m * radical (m+1))
  have ht : m.totient * radical m = m * predecessors m := Nat.totient_mul_prod_primeFactors _
  have hs := Nat.mul_le_mul (sigma_radical_bound hlo) (sigma_radical_bound hhi)
  change 2 * (sigma (m-1) * sigma (m+1)) = m * m.totient * J at h
  have H := congrArg (fun v => v * radical m) h
  have hi := congrArg (fun v => v * (m * J)) ht
  have he : 2 * (sigma (m-1) * sigma (m+1)) * radical m = m ^ 2 * predecessors m * J := by
    nlinarith only [H,hi]
  have hlt : (m - 1) * (m + 1) < m ^ 2 := by
    nlinarith only [congrArg (· * (m+1)) (Nat.sub_add_cancel hpos)]
  have hlt' := Nat.mul_lt_mul_of_pos_right hlt
    (mul_pos (mul_pos (radical_pos (m-1)) (radical_pos m)) (radical_pos (m+1)))
  apply Nat.lt_of_mul_lt_mul_left (a := m ^ 2)
  nlinarith only [congrArg (fun z => z * (predecessors (m-1) * predecessors (m+1))) he,
    Nat.mul_le_mul_right (radical m) hs,hlt']

end MO461219

end

section
-- MO461219.Near.Search


/-!
# A bounded computation over unbounded factorizations

L,M account for closed blocks. In the list xs each pair (q,w) stands
for an open block q^e with w = q^b and b ≤ e. The remaining k primes
are at least p. A true result certifies that the equation σ(x) = 2x+2
cannot hold in this family. The search order affects efficiency only.
-/


namespace MO461219.Near

abbrev Bag := List (ℕ × ℕ)

def addPair (q w : ℕ) : Bag → Bag
  | [] => [(q,w)]
  | ((r,z) :: xs) =>
    if q*w ≤ r*z then (q,w) :: (r,z) :: xs else (r,z) :: addPair q w xs

/-- Skip some composites. The bound on trials is only an optimization. -/
def step (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 =>
    if Nat.gcd x 2310 == 1 || x == 3 || x == 5 || x == 7 || x == 11 then x
    else step (x+1) t

/-- From a(q+1) ≤ 2bq+2 for the next prime q. -/
def bump (p a b : ℕ) := step (max p ((a-3)/(2*b-a)+1)) 12

def sig (q w : ℕ) := w+(w-1)/(q-1)

def slo : Bag → ℕ
 | [] => 1
 | (q,w)::xs => sig q w * slo xs

def mlo : Bag → ℕ
 | [] => 1
 | (_,w)::xs => w * mlo xs

def shi : Bag → ℕ
 | [] => 1
 | (q,_)::xs => q * shi xs

def mhi : Bag → ℕ
 | [] => 1
 | (q,_)::xs => (q-1) * mhi xs

def chooseP (p k : ℕ) : Bag → Bool
 | [] => true
 | (q,w)::_ => decide ((if k == 1 then p*p else p) ≤ q*w)

/-- Splitting a prime either opens its block or raises the lower bound.
Splitting a block either closes it or raises its exponent. Fuel running
out cannot certify any case. -/
def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bag → Bool
 | 0,_,_,_,_,_ => false
 | fuel+1,L,M,p,k,xs =>
   let a := L*slo xs
   let b := M*mlo xs
   if (decide (2*b+2 < a)) || (k != 0 && decide (2*b ≤ a) && decide (2 < a)) then true
   else
    let r := if k == 0 then p else bump p a b
    if L*shi xs*r^k ≤ 2*M*mhi xs*(r-1)^k then true
    else if k != 0 && chooseP r k xs then
      check fuel L M (r+1) k xs && check fuel L M (r+1) (k-1) (addPair r r xs)
    else
      match xs with
      | [] => false
      | (q,w)::ys =>
        check fuel (L*sig q w) (M*w) r k ys && check fuel L M r k (addPair q (w*q) ys)

end MO461219.Near

end

section
-- MO461219.Near.Bounds


/-!
# Cross-multiplied bounds used for exhaustive completion

A lower bound a/b also records that the input is at least b. This
keeps the additive 2 in the equation exact as the input changes.
-/

namespace MO461219.Near

structure Lower (a b S M : ℕ) : Prop where
  pos : 0 < b
  size : b ≤ M
  ratio : a * M ≤ b * S

structure Upper (a b S M : ℕ) : Prop where
  pos : 0 < b
  ratio : b * S ≤ a * M

variable {a b c d S M T N : ℕ}

theorem Lower.exact (S : ℕ) (h : 0 < M) : Lower S M S M :=
  ⟨h, le_rfl, by rw [mul_comm]⟩

theorem Upper.exact (S : ℕ) (h : 0 < M) : Upper S M S M :=
  ⟨h, by rw [mul_comm]⟩

theorem Lower.mul (h : Lower a b S M) (g : Lower c d T N) :
    Lower (a * c) (b * d) (S * T) (M * N) := by
  refine ⟨mul_pos h.pos g.pos, Nat.mul_le_mul h.size g.size, ?_⟩
  rw [mul_mul_mul_comm a, mul_mul_mul_comm b]
  exact Nat.mul_le_mul h.ratio g.ratio

theorem Upper.mul (h : Upper a b S M) (g : Upper c d T N) :
    Upper (a * c) (b * d) (S * T) (M * N) := by
  refine ⟨mul_pos h.pos g.pos, ?_⟩
  rw [mul_mul_mul_comm a, mul_mul_mul_comm b]
  exact Nat.mul_le_mul h.ratio g.ratio

theorem Lower.bound (h : Lower a b S M) (he : S = 2 * M + 2) : a ≤ 2 * b + 2 := by
  apply Nat.le_of_mul_le_mul_right _ (h.pos.trans_le h.size)
  nlinarith only [h.ratio, h.size, congrArg (b * ·) he]

theorem Upper.bound (h : Upper a b S M) (he : S = 2 * M + 2) : 2 * b < a := by
  apply Nat.lt_of_mul_lt_mul_right (a := M)
  nlinarith only [h.ratio, h.pos, congrArg (b * ·) he]

theorem block_succ (q e : ℕ) : block q (e + 1) = q * block q e + 1 := by
  rw [block, Finset.sum_range_succ', block, Finset.mul_sum]
  simp only [pow_succ', pow_zero]

theorem block_formula {q : ℕ} (hq : 1 < q) (e : ℕ) :
    sig q (q ^ e) = block q e := by
  cases e with
  | zero => simp [sig, block]
  | succ e =>
    have h₁ := block_identity hq.le e
    have h₂ : q ^ (e + 1) - 1 = (q - 1) * block q e := by omega
    rw [sig, Nat.div_eq_of_eq_mul_right (Nat.sub_pos_of_lt hq) h₂,
      show block q (e + 1) = block q e + q ^ (e + 1) from Finset.sum_range_succ _ _, add_comm]

theorem lower_block {q i e : ℕ} (hq : 1 < q) (hle : i ≤ e) :
    Lower (block q i) (q ^ i) (block q e) (q ^ e) := by
  refine ⟨pow_pos (by omega) _, Nat.pow_le_pow_right (by omega) hle, ?_⟩
  induction e, hle using Nat.le_induction with
  | base => rw [mul_comm]
  | succ e _ ih =>
    rw [block_succ, pow_succ]
    nlinarith only [Nat.mul_le_mul_right q ih, Nat.zero_le (q ^ i)]

theorem upper_block {q x : ℕ} (hx : 1 < x) (hq : x ≤ q) (e : ℕ) :
    Upper x (x - 1) (block q e) (q ^ e) :=
  ⟨Nat.sub_pos_of_lt hx, (block_geometric_bound hx hq e).le⟩

/-- h holds however many other blocks the factorization contains. -/
theorem next_bound {q : ℕ} (h : a * (q + 1) ≤ 2 * (b * q) + 2)
    (ha : 2 < a) : a < 2 * b ∧ (a - 3) / (2 * b - a) + 1 ≤ q := by
  have hlt : a < 2 * b := by
    by_contra! hge
    nlinarith only [h, ha, Nat.mul_le_mul_right q hge]
  refine ⟨hlt, Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hlt)).mpr ?_)⟩
  nlinarith only [h, congrArg (q * ·) (Nat.sub_add_cancel hlt.le),
    Nat.sub_add_cancel (show 3 ≤ a by omega)]

theorem step_le {q x : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hx : x ≤ q) (fuel : ℕ) :
    step x fuel ≤ q := by
  induction fuel generalizing x with
  | zero => exact hx
  | succ f ih =>
    rw [step]
    split
    · exact hx
    next h =>
      apply ih
      by_contra! hgt
      have he : x = q := by omega
      subst x
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      have hd : ¬ q ∣ 2310 := by
        rw [show 2310 = 2 * 3 * 5 * 7 * 11 by decide]
        simp only [hq.dvd_mul, Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three,
          Nat.dvd_prime Nat.prime_five, Nat.dvd_prime (by decide : Nat.Prime 7),
          Nat.dvd_prime (by decide : Nat.Prime 11)]
        omega
      exact h (.inl (.inl (.inl (.inl (hq.coprime_iff_not_dvd.mpr hd)))))

end MO461219.Near

end

section
-- MO461219.Near.Families


/-!
# Meaning of the two variable parts of the search state

Both relations carry the pair consisting of the divisor sum and
the number. The open blocks do not need to be sorted for soundness.
The unchosen primes are strictly increasing.
-/

namespace MO461219.Near

inductive Active : Bag → ℕ → ℕ → Prop
  | nil : Active [] 1 1
  | cons {q b e S M : ℕ} {xs : Bag} (hq : 1 < q) (hbe : b ≤ e)
      (h : Active xs S M) :
      Active ((q, q ^ b) :: xs) (block q e * S) (q ^ e * M)

inductive Tail : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (p : ℕ) : Tail p 0 1 1
  | cons {p q e k S M : ℕ} (hp : p ≤ q) (hq : q.Prime) (he : 0 < e)
      (h : Tail (q + 1) k S M) :
      Tail p (k + 1) (block q e * S) (q ^ e * M)

variable {xs : Bag} {p q e k S M T N : ℕ}

theorem Active.add {b : ℕ} (hq : 1 < q) (hbe : b ≤ e) (h : Active xs S M) :
    Active (addPair q (q ^ b) xs) (block q e * S) (q ^ e * M) := by
  induction h with
  | nil => exact .cons hq hbe .nil
  | @cons r i j S M ys hr hij h ih =>
    rw [addPair]
    split
    · exact .cons hq hbe (.cons hr hij h)
    · rw [mul_left_comm (block q e), mul_left_comm (q ^ e)]
      exact .cons hr hij ih

theorem Active.lower (h : Active xs S M) : Lower (slo xs) (mlo xs) S M := by
  induction h with
  | nil => exact Lower.exact _ (by decide : 0 < 1)
  | cons hq hbe _ ih =>
    rw [slo, mlo, block_formula hq]
    exact (lower_block hq hbe).mul ih

theorem Active.upper (h : Active xs S M) : Upper (shi xs) (mhi xs) S M := by
  induction h with
  | nil => exact Upper.exact _ (by decide : 0 < 1)
  | cons hq hbe _ ih => exact (upper_block hq le_rfl _).mul ih

theorem Tail.weaken {r : ℕ} (h : Tail p k S M) (hr : r ≤ p) : Tail r k S M := by
  cases h with
  | nil => exact .nil _
  | cons hp hq he h => exact .cons (hr.trans hp) hq he h

theorem Tail.lower (h : Tail p k S M) : Lower 1 1 S M := by
  induction h with
  | nil => exact Lower.exact _ (by decide : 0 < 1)
  | cons _ hq _ _ ih =>
    simpa [block] using (lower_block hq.one_lt (Nat.zero_le _)).mul ih

theorem Tail.upper (hp : 1 < p) (h : Tail p k S M) :
    Upper (p ^ k) ((p - 1) ^ k) S M := by
  induction k generalizing S M with
  | zero =>
    cases h with
    | nil => simp only [pow_zero]; exact Upper.exact _ (by decide : 0 < 1)
  | succ k ih =>
    cases h with
    | cons hle hq he h =>
      rw [pow_succ', pow_succ']
      exact (upper_block hp hle _).mul (ih (h.weaken (by omega)))

theorem Tail.first (hq : q.Prime) (he : 0 < e) (h : Tail p k S M) :
    Lower (q + 1) q (block q e * S) (q ^ e * M) := by
  have hl := (lower_block hq.one_lt (show 1 ≤ e from he)).mul h.lower
  simpa only [mul_one, pow_one, show block q 1 = q + 1 by
    simp [block, Finset.sum_range_succ, add_comm]] using hl

theorem Tail.raise {a b L Y : ℕ} (hp : 3 ≤ p) (h : Tail p k S M)
    (hl : Lower a b L Y) (he : L * S = 2 * (Y * M) + 2) :
    (k ≠ 0 → 2 < a → a < 2 * b) ∧
    Tail (if k == 0 then p else bump p a b) k S M := by
  cases h with
  | nil => exact ⟨by simp, .nil _⟩
  | @cons p q e k S M hle hq hx h =>
    have hbound := (hl.mul (h.first hq hx)).bound he
    have hs : (2 < a → a < 2 * b) ∧ (a - 3) / (2 * b - a) + 1 ≤ q := by
      by_cases hbig : 2 < a
      · have hn := next_bound hbound hbig
        exact ⟨fun _ => hn.1, hn.2⟩
      · exact ⟨by omega, by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div]; exact hq.pos⟩
    refine ⟨fun _ => hs.1, .cons ?_ hq hx h⟩
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    exact step_le hq (hp.trans hle) (max_le hle hs.2) 12

theorem step_ge (x fuel : ℕ) : x ≤ step x fuel := by
  induction fuel generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [step]
    split
    · exact le_rfl
    · exact (Nat.le_succ _).trans (ih _)

theorem bump_ge (p a b : ℕ) : p ≤ bump p a b := (le_max_left _ _).trans (step_ge _ _)

/-- Ledger entries come from exact prime powers of an arbitrary odd
input. Selecting the least prime ensures the next lower bound is strict. -/
theorem tail_of_finset {s : Finset ℕ} {v : ℕ → ℕ}
    (h : ∀ q ∈ s, p ≤ q ∧ q.Prime ∧ 0 < v q) :
    Tail p s.card (∏ q ∈ s, block q (v q)) (∏ q ∈ s, q ^ v q) := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hem | hne
    · subst s; simp only [Finset.card_empty, Finset.prod_empty]; exact .nil _
    let q := s.min' hne
    have hq : q ∈ s := s.min'_mem hne
    obtain ⟨hp,hq',he⟩ := h q hq
    have ht : ∀ r ∈ s.erase q, q + 1 ≤ r ∧ r.Prime ∧ 0 < v r := by
      intro r hr
      obtain ⟨hneq, hin⟩ := Finset.mem_erase.mp hr
      exact ⟨Nat.lt_of_le_of_ne (s.min'_le r hin) (Ne.symm hneq), (h r hin).2⟩
    have hh := ih _ (Finset.erase_ssubset hq) ht
    have hcard : s.card = (s.erase q).card + 1 := (Finset.card_erase_add_one hq).symm
    rw [hcard, ← Finset.mul_prod_erase _ (fun r => block r (v r)) hq,
      ← Finset.mul_prod_erase _ (fun r => r ^ v r) hq]
    exact .cons hp hq' he hh

theorem tail_of_odd {x : ℕ} (hx : Odd x) :
    Tail 3 x.primeFactors.card (sigma x) x := by
  have h : ∀ q ∈ x.primeFactors, 3 ≤ q ∧ q.Prime ∧ 0 < x.factorization q := by
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have h2 : q ≠ 2 := by rintro rfl; exact hx.not_two_dvd_nat hd
    have := hprime.two_le
    exact ⟨by omega, hprime, hprime.factorization_pos_of_dvd hx.pos.ne' hd⟩
  have ht := tail_of_finset (v := x.factorization) h
  have hprod : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx.pos.ne'
  rwa [← sigma_blocks hx.pos, hprod] at ht

end MO461219.Near

end

section
-- MO461219.Near.Sound


/-!
# Soundness of the finite check

The proof only uses completeness of the two case splits and the bounds.
The search may return false for a family it is unable to resolve.
-/

namespace MO461219.Near

def Safe (L M p k : ℕ) (xs : Bag) : Prop :=
  ∀ ⦃S Y T N : ℕ⦄, 0 < M → 3 ≤ p → Active xs S Y → Tail p k T N →
    L * S * T = 2 * (M * Y * N) + 2 → False

variable {L M p k q w : ℕ} {xs : Bag}

theorem prime_split (h₀ : Safe L M (p+1) k xs)
    (h₁ : Safe L M (p+1) (k-1) (addPair p p xs)) (hk : k ≠ 0) :
    Safe L M p k xs := by
  intro S Y T N hm hp ha ht he
  cases ht with
  | nil => contradiction
  | @cons _ q e j T N hle hq hx ht =>
    rcases hle.eq_or_lt with rfl | hlt
    · have hb := ha.add hq.one_lt (show 1 ≤ e from hx)
      rw [pow_one] at hb
      refine h₁ hm (by omega) hb ht ?_
      simpa only [mul_comm, mul_left_comm, mul_assoc] using he
    · exact h₀ hm (by omega) ha (.cons hlt hq hx ht) he

theorem exponent_split (h₀ : Safe (L * sig q w) (M * w) p k xs)
    (h₁ : Safe L M p k (addPair q (w*q) xs)) :
    Safe L M p k ((q,w)::xs) := by
  intro S Y T N hm hp ha ht he
  cases ha with
  | @cons _ b e S Y _ hq hbe ha =>
    rcases hbe.eq_or_lt with rfl | hlt
    · refine h₀ (mul_pos hm (pow_pos (by omega) _)) hp ha ht ?_
      rw [block_formula hq]
      simpa only [mul_assoc] using he
    · rw [← pow_succ] at h₁
      exact h₁ hm hp (ha.add hq hlt) ht he

theorem check_sound {fuel : ℕ} (h : check fuel L M p k xs = true) : Safe L M p k xs := by
  induction fuel generalizing L M p k xs with
  | zero => simp [check] at h
  | succ fuel ih =>
    intro S Y T N hm hp ha ht he
    let a := L * slo xs
    let b := M * mlo xs
    let r := if k == 0 then p else bump p a b
    have hr : 3 ≤ r := by
      unfold r
      split
      · exact hp
      · exact hp.trans (bump_ge ..)
    have hlo : Lower a b (L * S) (M * Y) := (Lower.exact _ hm).mul ha.lower
    obtain ⟨hb,ht'⟩ := ht.raise hp hlo he
    have hc : Tail r k T N := ht'
    have hlow : a ≤ 2 * b + 2 := by
      have := (hlo.mul ht.lower).bound he
      simpa only [mul_one] using this
    have hhigh := (((Upper.exact L hm).mul ha.upper).mul
      (hc.upper (by omega : 1 < r))).bound he
    rw [check] at h
    dsimp only at h
    rw [show (if k == 0 then p else bump p (L * slo xs) (M * mlo xs)) = r from rfl] at h
    split at h
    next hbad =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hbad
      rcases hbad with hbad | ⟨⟨hk,hge⟩,hgt⟩
      · exact (not_lt_of_ge hlow) hbad
      · exact (not_le_of_gt (hb hk hgt)) hge
    next =>
      split at h
      next hbad =>
        apply (not_le_of_gt hhigh)
        simpa only [mul_assoc] using hbad
      next =>
        split at h
        next hbranch =>
          obtain ⟨h₀,h₁⟩ := Bool.and_eq_true _ _ |>.mp h
          have hk := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hbranch).1
          exact prime_split (ih h₀) (ih h₁) hk hm hr ha hc he
        next =>
          cases xs with
          | nil => simp at h
          | cons x xs =>
            rcases x with ⟨q,w⟩
            obtain ⟨h₀,h₁⟩ := Bool.and_eq_true _ _ |>.mp h
            exact exponent_split (ih h₀) (ih h₁) hm hr ha hc he

theorem certified {x fuel : ℕ} (hx : Odd x)
    (h : check fuel 1 1 3 x.primeFactors.card [] = true) : sigma x ≠ 2 * x + 2 := by
  intro he
  exact check_sound h (by decide) (by decide) .nil (tail_of_odd hx) (by simpa)

end MO461219.Near

end

section
-- MO461219.Near.Six


/-!
# No odd solution of σ(x) = 2x+2 with at most five distinct primes

The kernel evaluates every finite check. The certificates are divided
according to the exponent of 3 to keep individual evaluations small.
The final branch includes all exponents of 3 at least 15. No other
exponent and no input value has a preset cutoff.
-/

namespace MO461219.Near


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_0 : Safe 1 1 4 5 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_1 : Safe 4 3 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_2 : Safe 13 9 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_3 : Safe 40 27 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_4 : Safe 121 81 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_5 : Safe 364 243 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_6 : Safe 1093 729 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_7 : Safe 3280 2187 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_8 : Safe 9841 6561 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_9 : Safe 29524 19683 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_10 : Safe 88573 59049 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_11 : Safe 265720 177147 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_12 : Safe 797161 531441 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_13 : Safe 2391484 1594323 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_14 : Safe 7174453 4782969 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_large : Safe 1 1 4 4 [(3, 14348907)] :=
  check_sound (fuel := 160) (by decide +kernel)

theorem five : Safe 1 1 3 5 [] := by
  apply prime_split at3_0 _ (by decide)
  apply exponent_split at3_1
  apply exponent_split at3_2
  apply exponent_split at3_3
  apply exponent_split at3_4
  apply exponent_split at3_5
  apply exponent_split at3_6
  apply exponent_split at3_7
  apply exponent_split at3_8
  apply exponent_split at3_9
  apply exponent_split at3_10
  apply exponent_split at3_11
  apply exponent_split at3_12
  apply exponent_split at3_13
  apply exponent_split at3_14
  exact at3_large

/-- The cardinality counts distinct prime divisors. -/
theorem six_factors {x : ℕ} (hx : Odd x) (he : sigma x = 2 * x + 2) :
    6 ≤ x.primeFactors.card := by
  by_contra! hlt
  have hs : Safe 1 1 3 x.primeFactors.card [] := by
    have : x.primeFactors.card = 0 ∨ x.primeFactors.card = 1 ∨
        x.primeFactors.card = 2 ∨ x.primeFactors.card = 3 ∨
        x.primeFactors.card = 4 ∨ x.primeFactors.card = 5 := by omega
    rcases this with h|h|h|h|h|h <;> rw [h]
    · exact check_sound (fuel := 1) (by decide +kernel)
    · exact check_sound (fuel := 5) (by decide +kernel)
    · exact check_sound (fuel := 5) (by decide +kernel)
    · exact check_sound (fuel := 40) (by decide +kernel)
    · exact check_sound (fuel := 80) (by decide +kernel)
    · exact five
  exact hs (by decide) (by decide) .nil (tail_of_odd hx) (by simpa)

end MO461219.Near

end

section
-- MO461219.Parity



/-!
# The odd part of the scaled multiplier

If K ≡ 2 mod 4 and the upper neighbor is prime, the two-adic
requirement confines the center to a single odd prime power.
-/

namespace MO461219

open Finset

theorem odd_sigma_square {x : ℕ} (hx : Odd x) (hs : Odd (sigma x)) :
    ∃ y : ℕ, x = y ^ 2 := by
  have hev (q : ℕ) (hq : q ∈ x.primeFactors) : Even (x.factorization q) := by
    obtain ⟨hp,h3,_⟩ := odd_block_facts hx hq
    have hd : block q (x.factorization q) ∣ sigma x := by
      rw [sigma_blocks hx.pos]
      exact dvd_prod_of_mem _ hq
    have hbo := Nat.odd_iff.mp (hs.of_dvd_nat hd)
    have ho : q ≡ 1 [MOD 2] := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hb := block_at_one ho (x.factorization q)
    unfold Nat.ModEq at hb
    rw [Nat.even_iff]
    omega
  refine ⟨∏ q ∈ x.primeFactors, q ^ (x.factorization q / 2), ?_⟩
  have hprod : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx.pos.ne'
  rw [← prod_pow]
  apply hprod.symm.trans
  refine prod_congr rfl fun q hq => ?_
  rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (hev q hq))]

theorem four_dvd_of_square {p y : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hd : p ∣ y ^ 2 + 1) :
    4 ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (2 < p) := ⟨h3⟩
  let z : ZMod p := y
  have h2 : z ^ 2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [z] using (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hne : z ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have h4 : z ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, h2]; simp
  have hno : ¬ orderOf z ∣ 2 := fun h =>
    ZMod.neg_one_ne_one (h2.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hh : orderOf z = 4 := by
    obtain ⟨a,ha,h⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp
      (orderOf_dvd_of_pow_eq_one h4)
    rw [h] at hno ⊢
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> first | rfl | contradiction
  exact hh ▸ ZMod.orderOf_dvd_card_sub_one hne

theorem odd_square_mod_eight {y : ℕ} (hy : Odd y) : y ^ 2 ≡ 1 [MOD 8] := by
  have ho := Nat.odd_iff.mp hy
  have h : y ≡ y % 8 [MOD 8] := by simp [Nat.ModEq]
  apply (h.pow 2).trans
  rcases (by omega : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7) with h | h | h | h <;>
    rw [h] <;> decide

theorem multiplier_even {n K : ℕ} (hn : 1 < n)
    (hs : 2 * sigma (2 * n - 1) = n * K) (hd : (2 * n).totient ∣ K * (n + 1)) :
    2 ∣ K := by
  rcases Nat.even_or_odd n with he | ho
  · have h₂ := (even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < 2 * n))).trans hd
    exact (Nat.prime_two.dvd_mul.mp h₂).resolve_right (by
      have h := even_iff_two_dvd.mp he
      omega)
  · exact (Nat.prime_two.dvd_mul.mp (show 2 ∣ n * K by rw [← hs]; exact dvd_mul_right _ _)
      ).resolve_left ho.not_two_dvd_nat

theorem odd_multiplier_power {n K : ℕ} (hn : 2 < n) (hk : K % 4 = 2)
    (hs : 2 * sigma (2 * n - 1) = n * K) (hd : (2 * n).totient ∣ K * (n + 1)) :
    ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 4 ∣ p - 1 ∧ n = p ^ (e + 1) ∧
      p ^ e ∣ K ∧ p - 1 ∣ 2 * K := by
  have ho : Odd n := by
    rw [Nat.odd_iff]
    by_contra h
    have he : 2 ∣ n := by omega
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two he] at hd
    have h4 : 4 ∣ K * (n + 1) :=
      (Nat.mul_dvd_mul_left 2 (even_iff_two_dvd.mp (Nat.totient_even hn))).trans hd
    rw [mul_add, mul_one] at h4
    have : 4 ∣ K * n := Nat.mul_dvd_mul (by omega : 2 ∣ K) he
    omega
  have hsodd : Odd (sigma (2 * n - 1)) := by
    obtain ⟨a,ha⟩ : ∃ a, K = 4 * a + 2 := ⟨K / 4, by omega⟩
    have ht := Nat.odd_iff.mp ho
    rw [ha, mul_add, ← mul_assoc, mul_comm n 4, mul_assoc 4 n a] at hs
    rw [Nat.odd_iff]; omega
  obtain ⟨y,hy⟩ := odd_sigma_square (Nat.odd_iff.mpr (by omega)) hsodd
  have hy' : y ^ 2 + 1 = 2 * n := by omega
  have hye : Odd (y ^ 2) := Nat.odd_iff.mpr (by omega)
  have hym := odd_square_mod_eight (hye.of_dvd_nat (dvd_pow_self y (by decide : 2 ≠ 0)))
  unfold Nat.ModEq at hym
  have h8 : ¬8 ∣ K * (n + 1) := by
    obtain ⟨a,ha⟩ : ∃ a, K = 4*a + 2 := ⟨K / 4, by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, n = 4*b + 1 := ⟨n / 4, by omega⟩
    rw [ha, hb, show (4*a+2)*(4*b+1+1) = 8 * (2*a*b+a+b) + 4 by ring]
    omega
  have hp4 (p : ℕ) (hp : p ∈ n.primeFactors) : 4 ∣ p - 1 := by
    obtain ⟨hprime,h3,_⟩ := odd_block_facts ho hp
    exact four_dvd_of_square hprime h3 (hy' ▸ dvd_mul_of_dvd_right
      (Nat.dvd_of_mem_primeFactors hp) 2)
  have hcard : n.primeFactors.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hne
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hcop := (Nat.coprime_primes hp' hq').mpr hne
    have hdiv := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hq)
    have hφ := (Nat.totient_dvd_of_dvd (hdiv.trans (dvd_mul_left n 2))).trans hd
    rw [Nat.totient_mul hcop, Nat.totient_prime hp', Nat.totient_prime hq'] at hφ
    exact h8 ((show 8 ∣ 4 * 4 by decide).trans
      ((Nat.mul_dvd_mul (hp4 p hp) (hp4 q hq)).trans hφ))
  have hn' := (Nat.nonempty_primeFactors.mpr (by omega : 1 < n)).card_pos
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
  have hmem : p ∈ n.primeFactors := hp.symm ▸ mem_singleton_self _
  obtain ⟨hprime,h3,he⟩ := odd_block_facts ho hmem
  obtain ⟨e,he'⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hnp : n = p ^ (e + 1) := by
    have hprod : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n :=
      Nat.prod_factorization_pow_eq_self (by omega)
    rw [hp,prod_singleton,he'] at hprod
    exact hprod.symm
  refine ⟨p,e,hprime,hprime.odd_of_ne_two (by omega),hp4 p hmem,hnp,?_⟩
  have hφ := hd
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul, hnp,
    Nat.totient_prime_pow_succ hprime] at hφ
  have hpe : p ^ e ∣ n := hnp ▸ Nat.pow_dvd_pow p (Nat.le_succ e)
  have hrel := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_left hpe)
  have hdiv : p ^ e ∣ K * (n + 1) := by
    rw [hnp]
    exact (dvd_mul_right _ _).trans hφ
  refine ⟨hrel.dvd_of_dvd_mul_right hdiv, ?_⟩
  have h₀ : p ≡ 1 [MOD p - 1] := ((Nat.modEq_iff_dvd' hprime.one_lt.le).mpr dvd_rfl).symm
  have h₁ : K * (p ^ (e + 1) + 1) ≡ 0 [MOD p - 1] :=
    Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left _ _).trans hφ)
  rw [mul_comm]
  have h₂ := (((h₀.pow (e + 1)).add_right 1).mul_left K).symm.trans h₁
  rw [one_pow] at h₂
  exact Nat.modEq_zero_iff_dvd.mp h₂

end MO461219

end

section
-- MO461219.OddMultiplier


/-!
# Excluding K congruent to 2 modulo 4 without a factor-count bound

For odd x one has σ(x)^3 ≤ x^4. In the prime-power case forced by
parity, the scaled totient condition also gives 2n ≤ 5K. Together
they leave just four possible odd squares.
-/

namespace MO461219

open Finset

theorem block_cube {q e : ℕ} (hq : 3 ≤ q) (he : 0 < e) :
    block q e ^ 3 ≤ (q ^ e) ^ 4 := by
  by_cases ht : q ^ e = 3
  · have hq' := Nat.le_pow (a := q) he
    have : q = 3 := by omega
    subst q
    have : e = 1 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ e)
      omega
    subst e; decide +kernel
  have hb := block_geometric_bound (by decide : 2 ≤ 3) hq e
  have h4 : 4 ≤ q ^ e := by have := Nat.le_pow (a := q) he; omega
  have hi := Nat.pow_le_pow_left hb.le 3
  rw [mul_pow, mul_pow] at hi
  rw [pow_succ (q ^ e) 3]
  have := Nat.mul_le_mul_left ((q ^ e) ^ 3) h4
  omega

theorem sigma_cube {x : ℕ} (hx : Odd x) : sigma x ^ 3 ≤ x ^ 4 := by
  have hprod : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx.pos.ne'
  have hi : (∏ q ∈ x.primeFactors, block q (x.factorization q) ^ 3) ≤
      ∏ q ∈ x.primeFactors, (q ^ x.factorization q) ^ 4 := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    obtain ⟨_,h3,he⟩ := odd_block_facts hx hq
    exact block_cube h3 he
  rwa [prod_pow, prod_pow, ← sigma_blocks hx.pos, hprod] at hi

theorem multiplier_size {n K : ℕ} (hn : 1 < n) (hs : 2 * sigma (2 * n - 1) = n * K) :
    K ^ 3 < 128 * n := by
  have hlo : Odd (2 * n - 1) := Nat.odd_iff.mpr (by omega)
  have hi := Nat.mul_le_mul_left 8 (sigma_cube hlo)
  have hlt := Nat.pow_lt_pow_left (by omega : 2 * n - 1 < 2 * n) (by decide : 4 ≠ 0)
  have hu := congrArg (· ^ 3) hs
  rw [mul_pow, mul_pow] at hu
  apply Nat.lt_of_mul_lt_mul_left (a := n ^ 3)
  nlinarith only [hi, hlt, hu]

theorem odd_multiplier_small {n K : ℕ} (hn : 2 < n) (hk : K % 4 = 2)
    (hs : 2 * sigma (2 * n - 1) = n * K) (hd : (2 * n).totient ∣ K * (n + 1)) :
    n ≤ 44 := by
  obtain ⟨p,e,hp,_,h4,he,hdp,hdm⟩ := odd_multiplier_power hn hk hs hd
  have h5 : 5 ≤ p := by have := hp.one_lt; omega
  have hc : (p ^ e).Coprime (p - 1) := by
    apply Nat.Coprime.pow_left
    exact hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have h₁ := Nat.le_of_dvd (by omega : 0 < 2 * K)
    (hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hdp _) hdm)
  have h₂ : 2 * n ≤ 5 * K := by
    rw [he, pow_succ]
    nlinarith only [h₁, Nat.mul_le_mul_left (p ^ e) h5,
      congrArg (p ^ e * ·) (Nat.sub_add_cancel hp.one_lt.le)]
  have h₃ := multiplier_size (by omega : 1 < n) hs
  have h₄ := Nat.pow_le_pow_left h₂ 3
  rw [mul_pow, mul_pow] at h₄
  have h₅ : n ^ 2 < 2000 := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    nlinarith only [h₃,h₄]
  by_contra! h
  have := Nat.pow_le_pow_left (by omega : 45 ≤ n) 2
  omega

theorem four_dvd_multiplier {n K : ℕ} (hn : 2 < n)
    (hs : 2 * sigma (2 * n - 1) = n * K) (hd : (2 * n).totient ∣ K * (n + 1)) :
    4 ∣ K := by
  have h2 := multiplier_even (by omega) hs hd
  by_contra h
  have hk : K % 4 = 2 := by omega
  have hsmall := odd_multiplier_small hn hk hs hd
  have ho : Odd n := by
    obtain ⟨p,e,_,hp,_,he,_⟩ := odd_multiplier_power hn hk hs hd
    rw [he]; exact hp.pow
  have hsodd : Odd (sigma (2 * n - 1)) := by
    obtain ⟨a,ha⟩ : ∃ a, K = 4 * a + 2 := ⟨K / 4, by omega⟩
    have ht := Nat.odd_iff.mp ho
    rw [ha, mul_add, ← mul_assoc, mul_comm n 4, mul_assoc 4 n a] at hs
    rw [Nat.odd_iff]; omega
  obtain ⟨y,hy⟩ := odd_sigma_square (Nat.odd_iff.mpr (by omega)) hsodd
  have hy' : Odd (y ^ 2) := Nat.odd_iff.mpr (by omega)
  have hyodd := Nat.odd_iff.mp (hy'.of_dvd_nat (dvd_pow_self y (by decide : 2 ≠ 0)))
  have hypos : 2 ≤ y := by
    by_contra! hbad
    have := Nat.pow_le_pow_left (by omega : y ≤ 1) 2
    omega
  have hyle : y < 10 := by
    by_contra! hbad
    have := Nat.pow_le_pow_left hbad 2
    omega
  have hn' : n = 5 ∨ n = 13 ∨ n = 25 ∨ n = 41 := by
    rcases (by omega : y = 3 ∨ y = 5 ∨ y = 7 ∨ y = 9) with rfl|rfl|rfl|rfl <;> omega
  rcases hn' with rfl|rfl|rfl|rfl
  · rw [show 2 * 5 - 1 = 3 ^ 2 by decide, sigma_prime_pow Nat.prime_three,
      show block 3 2 = 13 by decide] at hs
    omega
  · rw [show 2 * 13 - 1 = 5 ^ 2 by decide, sigma_prime_pow Nat.prime_five,
      show block 5 2 = 31 by decide] at hs
    omega
  · rw [show 2 * 25 - 1 = 7 ^ 2 by decide, sigma_prime_pow (by decide : Nat.Prime 7),
      show block 7 2 = 57 by decide] at hs
    omega
  · rw [show 2 * 41 - 1 = 3 ^ 4 by decide, sigma_prime_pow Nat.prime_three,
      show block 3 4 = 121 by decide] at hs
    omega

end MO461219

end

section
-- MO461219.PrimeUpper



/-!
# The five-prime-factor lemma

This proof of the prime upper case uses the size of the support of
the lower neighbor, allowing arbitrary exponents. All parity and
near-perfect inputs are proved inside this library.
-/

namespace MO461219

namespace Near

def capN (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => step p 12 * capN (step p 12 + 1) k

def capD (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (step p 12 - 1) * capD (step p 12 + 1) k

theorem Tail.cap {p k S M : ℕ} (hp : 3 ≤ p) (h : Tail p k S M) :
    Upper (capN p k) (capD p k) S M := by
  induction k generalizing S M p with
  | zero =>
    cases h with
    | nil => exact Upper.exact _ (by decide : 0 < 1)
  | succ k ih =>
    cases h with
    | @cons p q e _ _ _ hle hq he h =>
      have h₁ := step_le hq (hp.trans hle) hle 12
      have h₂ := hp.trans (step_ge p 12)
      rw [capN, capD]
      exact (upper_block (by omega) h₁ e).mul (ih (by omega) (h.weaken (by omega)))

theorem upper_seven {x : ℕ} (hx : Odd x) (hk : x.primeFactors.card ≤ 7) :
    sigma x < 3 * x := by
  have h := (tail_of_odd hx).cap le_rfl
  have h₁ : ∀ i : Fin 8, capN 3 i.val < 3 * capD 3 i.val := by decide +kernel
  have h₂ := h₁ ⟨x.primeFactors.card,by omega⟩
  apply Nat.lt_of_mul_lt_mul_left (a := capD 3 x.primeFactors.card)
  apply h.ratio.trans_lt
  rw [← mul_assoc, mul_comm _ 3]
  exact Nat.mul_lt_mul_of_pos_right h₂ hx.pos

end Near

/-- No restriction on the factor count is used to force K to be a
multiple of four. In the composite-lower case it must be at least 8. -/
theorem prime_upper_obstruction {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime)
    (h : Covered n) (hc : ¬ (2 * n - 1).Prime) :
    ∃ j : ℕ, 2 ≤ j ∧ sigma (2 * n - 1) = 2 * n * j ∧
      (2 * n).totient ∣ 4 * j * (n + 1) := by
  have hn' : 2 < n := by
    by_contra! hh
    have : n = 2 := by omega
    subst n; exact hc Nat.prime_three
  obtain ⟨K,hK,hd⟩ := (prime_upper_iff hn hu).mp h
  obtain ⟨j,rfl⟩ := four_dvd_multiplier hn' hK hd
  have hs : sigma (2 * n - 1) = 2 * n * j := by nlinarith only [hK]
  refine ⟨j,?_,hs,hd⟩
  have hl := sigma_strict (by omega : 1 < 2 * n - 1) hc
  by_contra! hsmall
  have := Nat.mul_le_mul_left (2 * n) (by omega : j ≤ 1)
  omega

theorem prime_upper_seven {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime)
    (h : Covered n) (hc : ¬ (2 * n - 1).Prime)
    (hk : (2 * n - 1).primeFactors.card ≤ 7) :
    sigma (2 * n - 1) = 2 * (2 * n - 1) + 2 ∧
    (2 * n).totient ∣ 8 * (n + 1) ∧ 6 ≤ (2 * n - 1).primeFactors.card := by
  obtain ⟨j,hj,hs,hd⟩ := prime_upper_obstruction hn hu h hc
  have hx : Odd (2 * n - 1) := Nat.odd_iff.mpr (by omega)
  have hb := Near.upper_seven hx hk
  have hj' : j = 2 := by
    by_contra hne
    have := Nat.mul_le_mul_left (2 * n) (by omega : 3 ≤ j)
    omega
  subst j
  have he : sigma (2 * n - 1) = 2 * (2 * n - 1) + 2 := by omega
  exact ⟨he, hd, Near.six_factors hx he⟩

theorem prime_upper_five {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime)
    (hk : (2 * n - 1).primeFactors.card ≤ 5) (h : Covered n) : (2 * n - 1).Prime := by
  by_contra hc
  have := (prime_upper_seven hn hu h hc (by omega)).2.2
  omega

theorem prime_upper_five_original {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime)
    (hk : (2 * n - 1).primeFactors.card ≤ 5)
    (h : (2 * n ^ 2).totient ∣ ∑ d ∈ (4 * n ^ 2 - 1).divisors, d) :
    (2 * n - 1).Prime := by
  change (2 * n ^ 2).totient ∣ sigma (4 * n ^ 2 - 1) at h
  rw [totient_identity hn, sigma_identity hn] at h
  exact prime_upper_five hn hu hk h

end MO461219

end

section
-- MO461219.Quotient



/-!
# The quotient and the total number of distinct primes

With r distinct primes among m-1, m and m+1, the exact quotient J
satisfies J² < 16(r+1). For primes at least 17 a telescoping estimate
suffices. The small supports have a sharper finite bound.
-/

namespace MO461219

open Finset

/-- Each odd prime takes a different slot in 3,5,...,P, but the slots
for 9 and 15 are unavailable. -/
theorem odd_prime_count {s : Finset ℕ} {P : ℕ} (h : ∀ q ∈ s, q.Prime ∧ 3 ≤ q)
    (hmax : ∀ q ∈ s, q ≤ P) (hk : 6 ≤ s.card) : 2 * s.card + 5 ≤ P := by
  have h17 : 17 ≤ P := by
    by_contra! hsmall
    have hsub : s ⊆ {3,5,7,11,13} := by
      intro q hq
      have ht : ∀ x : Fin 17, x.val.Prime → 3 ≤ x.val →
          x.val ∈ ({3,5,7,11,13} : Finset ℕ) := by decide +kernel
      exact ht ⟨q,by have := hmax q hq; omega⟩ (h q hq).1 (h q hq).2
    have hsz := card_le_card hsub
    rw [show ({3,5,7,11,13} : Finset ℕ).card = 5 by decide] at hsz
    omega
  have h₉ : 9 ∉ s := fun hh => (by decide : ¬Nat.Prime 9) (h _ hh).1
  have h₁₅ : 15 ∉ insert 9 s := by
    simp only [mem_insert]
    rintro (hf|hh)
    · omega
    · exact (by decide : ¬ Nat.Prime 15) (h _ hh).1
  have hodd (q : ℕ) (hq : q ∈ insert 15 (insert 9 s)) :
      q % 2 = 1 ∧ 3 ≤ q ∧ q ≤ P := by
    simp only [mem_insert] at hq
    rcases hq with rfl|rfl|hq
    · omega
    · omega
    obtain ⟨hp,h3⟩ := h q hq
    exact ⟨Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)),h3,hmax _ hq⟩
  have hb : (insert 15 (insert 9 s)).card ≤ (range ((P - 1) / 2)).card := by
    refine card_le_card_of_injOn (fun q => (q-3)/2) ?_ ?_
    · intro q hq
      have := hodd q hq
      rw [mem_coe, mem_range]
      dsimp
      omega
    · intro q hq t ht he
      have := hodd q hq
      have := hodd t ht
      dsimp at he
      omega
  rw [card_range,card_insert_of_notMem h₁₅,card_insert_of_notMem h₉] at hb
  omega

namespace Near

theorem cap_finset {s : Finset ℕ} {p : ℕ} (hp : 3 ≤ p)
    (h : ∀ q ∈ s, p ≤ q ∧ q.Prime) :
    Upper (capN p s.card) (capD p s.card) (∏ q ∈ s, q) (∏ q ∈ s, (q - 1)) := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hem | hne
    · subst s; simp only [card_empty, prod_empty]; exact Upper.exact _ (by decide : 0 < 1)
    let q := s.min' hne
    have hq : q ∈ s := s.min'_mem hne
    obtain ⟨h₁,h₂⟩ := h q hq
    let r := step p 12
    have hr : 3 ≤ r := hp.trans (step_ge _ _)
    have hle : r ≤ q := step_le h₂ (hp.trans h₁) h₁ 12
    have ht : ∀ t ∈ s.erase q, r + 1 ≤ t ∧ t.Prime := by
      intro t ht
      obtain ⟨hneq, hin⟩ := mem_erase.mp ht
      have hh : q < t := Nat.lt_of_le_of_ne (s.min'_le t hin) (Ne.symm hneq)
      exact ⟨by omega, (h t hin).2⟩
    have hh := ih _ (erase_ssubset hq) (by omega : 3 ≤ r+1) ht
    have hfrac : Upper r (r-1) q (q-1) := by
      refine ⟨by omega,?_⟩
      nlinarith only [hle,congrArg (q * ·) (Nat.sub_add_cancel (by omega : 1 ≤ r)),
        congrArg (r * ·) (Nat.sub_add_cancel (by omega : 1 ≤ q))]
    rw [← card_erase_add_one hq, capN,capD,← mul_prod_erase _ (fun i => i) hq,
      ← mul_prod_erase _ (fun i => i - 1) hq]
    exact hfrac.mul hh

end Near

theorem odd_product_sq {s : Finset ℕ} (h : ∀ q ∈ s, q.Prime ∧ 3 ≤ q) :
    (∏ q ∈ s, q) ^ 2 ≤ (s.card + 2) * (∏ q ∈ s, (q - 1)) ^ 2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hk : s.card < 6
    · have hc := Near.cap_finset (s := s) (p := 3) le_rfl (fun q hq => (h q hq).symm)
      have hb : ∀ k : Fin 6, Near.capN 3 k.val ^ 2 ≤
          (k.val + 2) * Near.capD 3 k.val ^ 2 := by decide +kernel
      have hi := Nat.pow_le_pow_left hc.ratio 2
      rw [mul_pow,mul_pow] at hi
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hc.pos 2)
      exact hi.trans (by
        have hh := Nat.mul_le_mul_right ((∏ q ∈ s, (q - 1)) ^ 2) (hb ⟨s.card,hk⟩)
        simpa only [mul_assoc,mul_left_comm,mul_comm] using hh)
    have hne : s.Nonempty := card_pos.mp (by omega)
    let p := s.max' hne
    have hp : p ∈ s := s.max'_mem hne
    have hbig : 2 * s.card + 5 ≤ p := odd_prime_count h (fun q hq => s.le_max' q hq) (by omega)
    have ht := ih _ (erase_ssubset hp) (fun q hq => h q (mem_of_mem_erase hq))
    have hstep : ((s.erase p).card + 2) * p ^ 2 ≤ (s.card + 2) * (p - 1) ^ 2 := by
      have hk' : (s.erase p).card + 2 = s.card + 1 := by have := card_erase_add_one hp; omega
      have h₀ : p - 1 + 1 = p := by omega
      have hsq : (p - 1) ^ 2 + 2 * p = p ^ 2 + 1 := by
        nlinarith only [h₀,congrArg (· ^ 2) h₀]
      rw [hk']
      nlinarith only [congrArg (fun z => (s.card+2) * z) hsq,
        Nat.mul_le_mul_left p hbig, Nat.zero_le s.card]
    rw [← prod_erase_mul _ (fun i => i) hp,← prod_erase_mul _ (fun i => i - 1) hp,
      mul_pow, mul_pow]
    apply (Nat.mul_le_mul_right _ ht).trans
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      Nat.mul_le_mul_left ((∏ q ∈ s.erase p, (q - 1)) ^ 2) hstep

theorem odd_support {n : ℕ} (hn : 1 < n) :
    2 ∈ AllPrimes (2 * n) ∧
    ∀ p ∈ (AllPrimes (2 * n)).erase 2, p.Prime ∧ 3 ≤ p := by
  constructor
  · exact mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,dvd_mul_right _ _,by omega⟩))
  intro p hp
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  have hh : p.Prime := by
    simp only [AllPrimes, mem_union] at hm
    rcases hm with (h|h)|h <;> exact Nat.prime_of_mem_primeFactors h
  exact ⟨hh,by have := hh.two_le; omega⟩

theorem odd_quotient_bound {n J : ℕ} (hn : 1 < n) (hj : QuotientAt (2*n) J) :
    J * (∏ p ∈ (AllPrimes (2 * n)).erase 2, (p - 1)) <
    4 * ∏ p ∈ (AllPrimes (2 * n)).erase 2, p := by
  have h := quotient_bound hn hj
  have h2 := (odd_support hn).1
  rw [← mul_prod_erase _ (fun i => i - 1) h2, ← mul_prod_erase _ (fun i => i) h2,
    show 2 - 1 = 1 by decide, one_mul, ← mul_assoc 2 2] at h
  exact h

theorem quotient_sq {n J : ℕ} (hn : 1 < n) (hj : QuotientAt (2 * n) J) :
    J ^ 2 < 16 * ((AllPrimes (2 * n)).card + 1) := by
  obtain ⟨h2,ho⟩ := odd_support hn
  have ht := Nat.pow_lt_pow_left (odd_quotient_bound hn hj) (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow] at ht
  have he := card_erase_add_one h2
  have hb := Nat.mul_le_mul_left (4 ^ 2) (odd_product_sq ho)
  have h := ht.trans_le hb
  rw [← mul_assoc, show 4 ^ 2 = 16 by decide,
    show ((AllPrimes (2 * n)).erase 2).card + 2 =
      (AllPrimes (2 * n)).card + 1 by omega] at h
  exact Nat.lt_of_mul_lt_mul_right h

/-- Every prime at least as large as the size threshold must put
a spare copy into a prime predecessor. -/
theorem forced_predecessor {n p : ℕ} (hn : 1 < n) (h : Covered n) (hp : p.Prime)
    (hd : p ∣ 2 * n) (hsize : 16 * ((AllPrimes (2 * n)).card + 1) ≤ p ^ 2)
    (hs : p ^ (2 * (2 * n).factorization p) ∣ sigma (2*n-1) * sigma (2*n+1)) :
    ∃ q ∈ (2 * n).primeFactors, p ∣ q - 1 := by
  obtain ⟨J,hj⟩ := has_quotient h
  refine (surplus (by omega) hj hp hd hs).resolve_left ?_
  intro hdJ
  have hJ : 0 < J := by
    have := sigma_pos (by omega : 0 < 2*n-1)
    have := sigma_pos (by omega : 0 < 2*n+1)
    exact Nat.pos_of_mul_pos_left (show 0 < 2 * n * (2 * n).totient * J by
      rw [← show _ = _ from hj]; positivity)
  have := Nat.pow_le_pow_left (Nat.le_of_dvd hJ hdJ) 2
  have := quotient_sq hn hj
  omega

end MO461219

end

section
-- MO461219.Odd.Tail



/-!
# Large bases in the pure groups

Below p there is at most one pure base per length. At or above p, bases
of the same length grow at least by squaring, so a finite telescoping
bound controls their product, independent of the number of blocks.
-/

namespace MO461219.OddPower

open Finset Near

variable {x p k a b c d N M : ℕ}

theorem upper_trans (h : Upper a b c d) (g : Upper c d N M) :
    Upper a b N M := by
  refine ⟨h.pos, Nat.le_of_mul_le_mul_left ?_ g.pos⟩
  nlinarith only [Nat.mul_le_mul_left b g.ratio,Nat.mul_le_mul_right M h.ratio]

def ratio (a b : ℕ) (s : Finset ℕ) :=
  Upper a b (∏ q ∈ s, q) (∏ q ∈ s, (q-1))

theorem telescope (hb : 3 ≤ b) : Upper (b-1) (b-2) (b*(b^2-1)) ((b-1)*(b^2-2)) := by
  refine ⟨by omega,?_⟩
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hb
  rw [ht,show (3+t)^2-1 = 8+6*t+t^2 by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring,
    show (3+t)^2-2 = 7+6*t+t^2 by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring,
    show 3+t-1 = 2+t by omega,show 3+t-2 = 1+t by omega]
  nlinarith only [Nat.zero_le t]

theorem squared (s : Finset ℕ) (hb : 3 ≤ b)
    (hl : ∀ q ∈ s, b ≤ q) (hs : ∀ q ∈ s, ∀ r ∈ s, q < r → q^2 ≤ r) :
    ratio (b-1) (b-2) s := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hz|hne
    · subst s
      simp only [ratio,prod_empty]
      exact ⟨by omega,by omega⟩
    let q := s.min' hne
    have hq : q ∈ s := s.min'_mem hne
    have hqb := hl q hq
    have htail : ∀ r ∈ s.erase q, b^2 ≤ r := by
      intro r hr
      obtain ⟨hne',hr'⟩ := mem_erase.mp hr
      exact (Nat.pow_le_pow_left hqb 2).trans (hs _ hq _ hr'
        (lt_of_le_of_ne (s.min'_le r hr') (Ne.symm hne')))
    have h₁ := ih _ (erase_ssubset hq) (by nlinarith : 3 ≤ b^2) htail
      (fun i hi j hj => hs _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj))
    have h₂ : Upper b (b-1) q (q-1) := by
      refine ⟨by omega, ?_⟩
      nlinarith only [hqb,congrArg (q * ·) (Nat.sub_add_cancel (by omega : 1 ≤ b)),
        congrArg (b * ·) (Nat.sub_add_cancel (by omega : 1 ≤ q))]
    unfold ratio
    rw [← mul_prod_erase _ (fun r => r) hq, ← mul_prod_erase _ (fun r => r-1) hq]
    exact upper_trans (telescope hb) (h₂.mul h₁)

theorem linear_bound {r : ℕ} (hr : r < b) :
    Upper b (b-r) (b^r) ((b-1)^r) := by
  induction r with
  | zero => exact ⟨by omega,by simp⟩
  | succ r ih =>
    have hh := ih (by omega)
    have ht : Upper b (b-(r+1)) (b*b) ((b-r)*(b-1)) := by
      refine ⟨by omega,?_⟩
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
      rw [show b-(r+1) = 1+t by omega, show b-r = 2+t by omega,
        show b-1 = r+1+t by omega,ht]
      nlinarith only [Nat.zero_le (r*t), Nat.zero_le r, Nat.zero_le (r^2)]
    rw [pow_succ,pow_succ]
    exact upper_trans ht (hh.mul (Upper.exact b (by omega : 0 < b-1)))

def tail (x p : ℕ) := (pureSet x p).filter (fun q => p ≤ q)
def mainSet (x p : ℕ) := x.primeFactors \ tail x p

namespace Basic

variable (C : Basic x p)
include C

theorem tail_ratio (hr : (lengths x p).card < p-1) :
    ratio (p-1) (p-1-(lengths x p).card) (tail x p) := by
  let f (l : ℕ) := (tail x p).filter (fun q => length x q = l)
  have hd (l : ℕ) : ratio (p-1) (p-2) (f l) := by
    have h7 := C.three
    apply squared _ (by omega)
    · exact fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2
    intro q hq r hr hqr
    have hm (y : ℕ) (hy : y ∈ f l) : y ∈ group x p l :=
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    obtain ⟨hqp,_,_,hb,_,hl,_⟩ := C.pure_info (mem_filter.mp (hm q hq)).1
    have ht := (C.separate (hm q hq) (hm r hr) hqr).1
    unfold length at hl
    exact (Nat.pow_le_pow_right hqp.pos (show 2 ≤ x.factorization q by omega)).trans
      ((block_strict (show 0 < x.factorization q by omega)).le.trans (hb.le.trans ht))
  have hmap : ∀ q ∈ tail x p, length x q ∈ lengths x p :=
    fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1
  have hprod := prod_le_prod (s := lengths x p)
    (f := fun l => (p-2) * ∏ q ∈ f l, q)
    (g := fun l => (p-1) * ∏ q ∈ f l, (q-1))
    (fun _ _ => Nat.zero_le _) (fun l _ => (hd l).ratio)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at hprod
  unfold f at hprod
  rw [prod_fiberwise_of_maps_to hmap,prod_fiberwise_of_maps_to hmap] at hprod
  have h7 := C.three
  apply upper_trans (linear_bound hr)
  rw [show p-1-1 = p-2 by omega]
  exact ⟨pow_pos (by omega) _,hprod⟩

theorem main_card :
    (mainSet x p).card ≤ (lengths x p).card + (otherSet x p).card := by
  let s := (pureSet x p).filter (fun q => q < p)
  have hsub : mainSet x p ⊆ s ∪ otherSet x p := by
    intro q hq
    simp only [mainSet,mem_sdiff,tail,mem_filter,pureSet] at hq
    simp only [s,otherSet,mem_union,mem_filter,pureSet]
    by_cases ht : extra x p q = 1
    · exact .inl ⟨⟨hq.1,ht⟩,lt_of_not_ge (fun h => hq.2 ⟨⟨hq.1,ht⟩,h⟩)⟩
    · exact .inr ⟨hq.1,ht⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  have hlt (q : ℕ) (hq : q ∈ s) (r : ℕ) (hr : r ∈ s)
      (he : length x q = length x r) (hqr : q < r) : False := by
    obtain ⟨hm,_⟩ := mem_filter.mp hq
    have hsep := (C.separate (mem_filter.mpr ⟨hm,he⟩)
      (mem_filter.mpr ⟨(mem_filter.mp hr).1,rfl⟩) hqr).1
    have hj := (C.pure_info hm).2.2.1
    have := le_self_pow₀ C.prime.one_lt.le hj.ne'
    have := (mem_filter.mp hr).2
    omega
  apply card_le_card_of_injOn (length x)
  · exact fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1
  · intro q hq r hr he
    exact le_antisymm (le_of_not_gt (hlt r hr q hq he.symm)) (le_of_not_gt (hlt q hq r hr he))

end Basic

namespace Context

variable (C : Context x p k)
include C

theorem tail_ratio (hr : (lengths x p).card < p-1) :
    ratio (p-1) (p-1-(lengths x p).card) (tail x p) :=
  C.basic.tail_ratio hr

theorem main_card :
    (mainSet x p).card ≤ (lengths x p).card + (otherSet x p).card :=
  C.basic.main_card

end Context

end MO461219.OddPower

end

section
-- MO461219.Odd.Balance



/-!
# Multiplying the separate bounds

Let T denote the product of all prime-to-p parts in the neighbor.
If p^k divides its divisor sum, then T p^k is at most that sum.
-/

namespace MO461219.OddPower

open Finset Near

variable {x p k q r d t : ℕ}

def extras (x p : ℕ) := ∏ q ∈ otherSet x p, extra x p q

def pureSum (x p : ℕ) := ∑ q ∈ pureSet x p, val x p q
def otherSum (x p : ℕ) := ∑ q ∈ otherSet x p, val x p q

theorem extras_pos (x p : ℕ) : 0 < extras x p :=
  prod_pos (fun _ _ => extra_pos _ _ _)

theorem extra_ge (h : q ∈ otherSet x p) : 2 ≤ extra x p q := by
  have := (mem_filter.mp h).2
  have := extra_pos x p q
  omega

theorem extra_dvd (h : q ∈ otherSet x p) : extra x p q ∣ extras x p :=
  dvd_prod_of_mem _ h

theorem extra_count (x p : ℕ) : 2^(otherSet x p).card ≤ extras x p := by
  have h := prod_le_prod (s := otherSet x p) (f := fun _ => 2) (g := extra x p)
    (fun _ _ => Nat.zero_le _) (fun _ hq => extra_ge hq)
  rwa [prod_const] at h

theorem extras_five (ht : extras x p = 5) : (otherSet x p).card ≤ 1 := by
  have hall (q : ℕ) (hq : q ∈ otherSet x p) : extra x p q = 5 := by
    have := extra_ge hq
    exact (Nat.dvd_prime Nat.prime_five).mp ((extra_dvd hq).trans (dvd_of_eq ht))
      |>.resolve_left (by omega)
  have he := prod_congr (s₁ := otherSet x p) (s₂ := otherSet x p)
    (f := extra x p) (g := fun _ => 5) rfl hall
  rw [prod_const] at he
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp
  rw [← he,pow_one]; exact ht.le

theorem split_sum (x p : ℕ) : pureSum x p + otherSum x p =
    ∑ q ∈ x.primeFactors, val x p q :=
  sum_filter_add_sum_filter_not x.primeFactors (fun q => extra x p q = 1) (val x p)

theorem split_prod (x p : ℕ) : extras x p = ∏ q ∈ x.primeFactors, extra x p q := by
  rw [← prod_filter_mul_prod_filter_not _ (fun q => extra x p q = 1),
    prod_eq_one (fun i hi => (mem_filter.mp hi).2),one_mul]
  rfl

theorem sigma_eq {x : ℕ} (hx : 0 < x) (p : ℕ) :
    sigma x = extras x p * p^(pureSum x p + otherSum x p) := by
  rw [split_sum, split_prod, sigma_blocks hx, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl (fun q _ => block_eq _ _ _)

/-- A putative supplying neighbor of 2p^k. -/
structure Source (x p k : ℕ) : Prop extends Context x p k where
  divides : p^k ∣ sigma x
  nonempty : (pureSet x p).Nonempty

namespace Source

variable (S : Source x p k)
include S

theorem lengths_ne : (lengths x p).Nonempty := S.nonempty.image _

theorem exponent : k ≤ pureSum x p + otherSum x p := by
  rw [split_sum]
  have h := (S.prime.pow_dvd_iff_le_factorization (sigma_pos S.odd_x.pos).ne').mp S.divides
  rw [supply_eq S.odd_x.pos] at h
  exact h

theorem lower : extras x p * p^k ≤ sigma x := by
  rw [sigma_eq S.odd_x.pos p]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.prime.pos S.exponent)

theorem k_two : 2 ≤ k := by
  obtain ⟨q,hq⟩ := S.nonempty
  obtain ⟨_,_,hj,_,_,he,_⟩ := S.pure_info hq
  unfold length at he
  exact (Nat.mul_le_mul hj (by omega : 2 ≤ x.factorization q)).trans (S.pure_cost hq)

theorem pure_pos : 0 < pureSum x p :=
  sum_pos (fun _ hq => (S.pure_info hq).2.2.1) S.nonempty

theorem p_lower : 11 ≤ p := S.eleven S.lengths_ne

theorem scale {A B : ℕ} (hB : 0 < B) (hr : (lengths x p).card < p-1)
    (hc : B * (2*p^2+1) * (p-1) ≤ A * p^2 * (p-1-(lengths x p).card)) :
    Upper A B (extras x p * ∏ q ∈ mainSet x p, (q-1)) (∏ q ∈ mainSet x p, q) := by
  let r := (lengths x p).card
  have hpow : p^2 ≤ p^k := Nat.pow_le_pow_right S.prime.pos S.k_two
  have hxp : x ≤ 2*p^k+1 := by have := S.side;unfold Neighbor at this;omega
  have hx : Upper (2*p^2+1) (p^2) x (p^k) := by
    refine ⟨pow_pos S.prime.pos _,?_⟩
    nlinarith only [hpow,Nat.mul_le_mul_left (p^2) hxp]
  have hb : Upper A B ((2*p^2+1)*(p-1)) (p^2*(p-1-r)) :=
    ⟨hB,by simpa only [mul_assoc,r] using hc⟩
  have hu := upper_trans hb (hx.mul (S.tail_ratio hr))
  have hsub : tail x p ⊆ x.primeFactors :=
    fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have hprod := sigma_radical_bound S.odd_x.pos
  unfold radical predecessors at hprod
  rw [← prod_sdiff hsub, ← prod_sdiff hsub (f := fun a => a)] at hprod
  have hle := (Nat.mul_le_mul_right _ S.lower).trans hprod
  have hpos : 0 < ∏ q ∈ tail x p, (q-1) := prod_pos (fun q hq =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (hsub hq)).one_lt)
  refine ⟨hB, Nat.le_of_mul_le_mul_left ?_ (mul_pos (pow_pos S.prime.pos k) hpos)⟩
  unfold mainSet
  nlinarith only [Nat.mul_le_mul_left B hle,
    Nat.mul_le_mul_right (∏ q ∈ x.primeFactors \ tail x p, q) hu.ratio]

end Source

end MO461219.OddPower

end

section
-- MO461219.Odd.Bounds


/-!
# Bounding the total extra factor

Only the pure lengths and the number of impure blocks enter these
bounds. The latter number i contributes at least 2^i to the product T.
-/

namespace MO461219.OddPower

open Finset Near

variable {x p k r i T A B u v : ℕ}

theorem coefficient (h : A*r + 1 ≤ (A-2*B)*(p-1)) (ha : 2*B ≤ A) (hbp : B ≤ p) :
    B*(2*p^2+1)*(p-1) ≤ A*p^2*(p-1-r) := by
  have ht : A*r+1 + 2*B*(p-1) ≤ A*(p-1) := by
    have hi := congrArg (· * (p-1)) (Nat.sub_add_cancel ha)
    rw [add_mul] at hi
    omega
  have hsub : A*(p-1) ≤ A*(p-1-r)+A*r := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left A (by omega)
  have hB : B * (p-1) ≤ p^2 := (Nat.mul_le_mul (show B ≤ p by exact hbp) (Nat.sub_le p 1)).trans (by rw [sq])
  nlinarith only [hB,Nat.mul_le_mul_right (p^2) (ht.trans hsub)]

theorem count_linear (hr : 3 ≤ r) : 201*r + 100 ≤ 2*9^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    rw [pow_succ]
    omega

theorem extract_sq {s : Finset ℕ} (hb : Upper A B (T*∏ q ∈ s, (q-1)) (∏ q ∈ s, q))
    (hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q) (hc : s.card ≤ r+i) :
    (B*T)^2 ≤ A^2*(r+i+2) := by
  have hpos : 0 < ∏ q ∈ s, (q-1) := prod_pos (fun q hq => by have := (hs _ hq).2;omega)
  have h1 := hb.ratio
  rw [← mul_assoc] at h1
  have hi := Nat.pow_le_pow_left h1 2
  rw [mul_pow (B*T),mul_pow A] at hi
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 2)
  rw [mul_assoc (A^2)]
  exact hi.trans (Nat.mul_le_mul_left _ ((odd_product_sq hs).trans
    (Nat.mul_le_mul_right _ (show s.card+2 ≤ r+i+2 by omega))))

theorem extract_cap {s : Finset ℕ} (hb : Upper A B (T*∏ q ∈ s, (q-1)) (∏ q ∈ s, q))
    (hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q) :
    B*T*capD 3 s.card ≤ A*capN 3 s.card := by
  have hpos : 0 < ∏ q ∈ s, (q-1) := prod_pos (fun q hq => by have := (hs _ hq).2;omega)
  have hi := cap_finset (p := 3) (s := s) le_rfl (fun q hq => (hs _ hq).symm)
  apply Nat.le_of_mul_le_mul_right _ hpos
  nlinarith only [Nat.mul_le_mul_right (capD 3 s.card) hb.ratio,Nat.mul_le_mul_left A hi.ratio]

theorem small_product (hi : 2^i ≤ T)
    (hs : (4*T)^2 ≤ 9^2 * (1+i+2))
    (hc : ∃ m ≤ 1+i, 4*T*capD 3 m ≤ 9*capN 3 m) : T ≤ 4 := by
  have h1 : i ≤ T := (Nat.lt_two_pow_self (n := i)).le.trans hi
  have h2 : T ≤ 7 := by nlinarith
  have h3 : i ≤ 2 := by
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hi
    omega
  obtain ⟨m,hm,h⟩ := hc
  by_contra! h5
  have hn : ∀ l : Fin 4, 9*capN 3 l.val < 4*5*capD 3 l.val := by decide +kernel
  exact ((hn ⟨m,by omega⟩).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h5))).not_ge h

theorem double_product (hi : 2^i ≤ T) (hf : T=5 → i≤1)
    (hs : (10*T)^2 ≤ 21^2 * (2+i+2))
    (hc : ∃ m ≤ 2+i, 10*T*capD 3 m ≤ 21*capN 3 m) : T ≤ 4 := by
  have h1 : i ≤ T := (Nat.lt_two_pow_self (n := i)).le.trans hi
  have h2 : T ≤ 7 := by nlinarith
  have h3 : i ≤ 2 := by
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hi
    omega
  have h4 : T ≤ 5 := by nlinarith
  obtain ⟨m,hm,h⟩ := hc
  by_contra! h5
  have := hf (by omega)
  have hn : ∀ l : Fin 4, 21*capN 3 l.val < 10*5*capD 3 l.val := by decide +kernel
  exact ((hn ⟨m,by omega⟩).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h5))).not_ge h

theorem many_product (hi : 2^i ≤ T) (hf : T=5 → i≤1)
    (hs : (100*T)^2 ≤ 201^2 * (r+i+2))
    (hc : ∃ m ≤ r+i, 100*T*capD 3 m ≤ 201*capN 3 m) :
    (r ≤ 3 → T ≤ 4) ∧ (r ≤ 5 → T ≤ 5) ∧
    (T = 7 → 9 ≤ r) ∧ (T = 8 → 10 ≤ r) ∧ (9 ≤ T → 2*T-2 ≤ r ∨ T=9 ∧ 14 ≤ r) := by
  have h1 : i ≤ T := (Nat.lt_two_pow_self (n := i)).le.trans hi
  have h2 : 2*i ≤ T := by
    suffices h : 2*i ≤ 2^i from h.trans hi
    clear * -
    induction i with
    | zero => decide
    | succ i ih =>
      by_cases hi : i = 0
      · subst i;decide
      rw [pow_succ];omega
  have h₈ : T < 8 → i ≤ 2 := by
    intro h
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hi
    omega
  have h₁₆ : T < 16 → i ≤ 3 := by
    intro h
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hi
    omega
  obtain ⟨m,hm,h⟩ := hc
  have h5 : r ≤ 5 → T ≤ 5 := by
    intro hr
    have h₇ : T < 8 := by nlinarith
    have := h₈ h₇
    by_contra! h6
    have hn : ∀ l : Fin 8, 201*capN 3 l.val < 100*6*capD 3 l.val := by decide +kernel
    exact ((hn ⟨m,by omega⟩).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 h6))).not_ge h
  refine ⟨?_,h5,?_,?_,?_⟩
  · intro hr
    have := h5 (by omega)
    by_contra! ht
    have := hf (by omega)
    have hn : ∀ l : Fin 5, 201*capN 3 l.val < 100*5*capD 3 l.val := by decide +kernel
    exact ((hn ⟨m,by omega⟩).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 ht))).not_ge h
  · intro ht
    subst T
    have := h₈ (by decide)
    omega
  · intro ht
    subst T
    have := h₁₆ (by decide)
    omega
  · intro ht
    by_cases h₉ : T=9
    · subst T
      have := h₁₆ (by decide)
      right;omega
    left
    by_cases h₁₀ : T = 10
    · subst T
      have := h₁₆ (by decide)
      omega
    have : 11 ≤ T := by omega
    by_contra! hh
    have hrr : r+3 ≤ 2*T := by omega
    nlinarith

structure Limits (r T : ℕ) : Prop where
  three : r ≤ 3 → T ≤ 4
  five : r ≤ 5 → T ≤ 5
  seven : T = 7 → 9 ≤ r
  eight : T = 8 → 10 ≤ r
  nine : 9 ≤ T → 2*T-2 ≤ r ∨ T=9 ∧ 14 ≤ r

theorem small_limit (r : ℕ) (h : T ≤ 4) : Limits r T :=
  ⟨fun _ => h,by omega,by omega,by omega,by omega⟩

namespace Source
variable (S : Source x p k)
include S

theorem limits : Limits (lengths x p).card (extras x p) := by
  let r := (lengths x p).card
  let i := (otherSet x p).card
  let T := extras x p
  let m := (mainSet x p).card
  have hs (q : ℕ) (hq : q ∈ mainSet x p) : q.Prime ∧ 3 ≤ q := by
    obtain ⟨ha,hb,_⟩ := odd_block_facts S.odd_x (mem_sdiff.mp hq).1
    exact ⟨ha,hb⟩
  have hmain : m ≤ r+i := S.main_card
  have hp := S.p_lower
  have hscl (A B : ℕ) (hB : 0 < B) (hab : 2*B ≤ A) (hc : A*r+1 ≤ (A-2*B)*(p-1))
      (hbp : B ≤ p) (hr : r < p-1) :
      (B*T)^2 ≤ A^2*(r+i+2) ∧ ∃ z ≤ r+i, B*T*capD 3 z ≤ A*capN 3 z := by
    have hu := S.scale hB hr (coefficient hc hab hbp)
    exact ⟨extract_sq hu hs hmain, m,hmain,extract_cap hu hs⟩
  have hi : 2^i ≤ T := extra_count _ _
  have hf : T=5 → i≤1 := extras_five
  have hrpos : 0 < r := card_pos.mpr S.lengths_ne
  by_cases h1 : r=1
  · have hu := hscl 9 4 (by decide) (by decide) (by omega) (by omega) (by omega)
    rw [h1] at hu
    exact small_limit _ (small_product hi hu.1 hu.2)
  let d := (lengths x p).min' S.lengths_ne
  have hd : d ∈ lengths x p := min'_mem _ _
  have hmin : ∀ l ∈ lengths x p, d ≤ l := fun l hl => min'_le _ _ hl
  have h7 : 7 ≤ d := by
    by_contra! h
    exact h1 (S.short hd hmin h).1
  have hl : 2*r+3 ≤ d := S.least_ge hd hmin h7
  have hpl : 2*d^r < p := S.count_lower hmin
  by_cases h2 : r=2
  · have hge : 2*7^2 < p := by
      rw [h2] at hpl
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h7 2)).trans_lt hpl
    have hu := hscl 21 10 (by decide) (by decide) (by omega) (by omega) (by omega)
    rw [h2] at hu
    exact small_limit _ (double_product hi hf hu.1 hu.2)
  have hr3 : 3 ≤ r := by omega
  have h9 : 9 ≤ d := by omega
  have ht := ((count_linear hr3).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 r))).trans_lt hpl
  have hu := hscl 201 100 (by decide) (by decide) (by omega) (by omega) (by omega)
  obtain ⟨ha,hb,hc,hd,he⟩ := many_product hi hf hu.1 hu.2
  exact ⟨ha,hb,hc,hd,he⟩

end Source

end MO461219.OddPower

end

section
-- MO461219.Odd.Impure


/-!
# Bounding the valuations from impure blocks

For an impure block of sum t p^j, j < k. The base is at most
t^k + 2^j by the two signed congruences. Since e ≤ t-1,
raising this estimate to the e-th power costs a factor of at most 2.
-/

namespace MO461219.OddPower

open Finset

variable {a b c q k e t x j p : ℕ}

theorem power_diff (ha : a ≤ q) (hb : q ≤ a+b) (e : ℕ) :
    q^e * q ≤ a^e * q + e*b*q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hlo := Nat.pow_le_pow_left ha e
    rw [pow_succ q, pow_succ a]
    nlinarith only [Nat.mul_le_mul_right q ih, Nat.mul_le_mul_right (a^e*q) hb,
      Nat.mul_le_mul_right (b*q) hlo]

theorem double_power (hq : 0 < q) (hb : q ≤ a+b) (he : 2*e*b ≤ a) :
    q^e ≤ 2*a^e := by
  rcases le_total q a with ha|ha
  · exact (Nat.pow_le_pow_left ha e).trans (by omega)
  apply Nat.le_of_mul_le_mul_right _ hq
  nlinarith only [power_diff ha hb e,Nat.mul_le_mul_right (q^e) (he.trans ha)]

theorem little_term (ht : 2 ≤ t) (hk : 2 ≤ k) (hj : j < k) (he : e+1 ≤ t) :
    2*e*2^j ≤ t^k := by
  have hl : e*2^k ≤ t^k := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hk
    rw [hu,pow_add,pow_add,← mul_assoc]
    exact Nat.mul_le_mul (by nlinarith [sq_nonneg (t-2 : ℤ)]) (Nat.pow_le_pow_left ht u)
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [pow_succ'] at hi
  nlinarith only [Nat.mul_le_mul_left e hi,hl]

theorem impure_power (ht : 2 ≤ t) (hk : 2 ≤ k) (hj : j < k) (he : e+1 ≤ t)
    (hq : 3 ≤ q) (hbase : q ≤ 2^j + t^k) (hb : block q e = t*p^j) :
    p^j ≤ (t^k)^(t-1) := by
  by_cases h2 : t = 2
  · subst t
    have he' : e ≠ 0 := by
      intro hz
      rw [hz,show block q 0 = 1 by simp [block]] at hb
      omega
    rw [show e=1 by omega,show block q 1 = q+1 by simp [block,sum_range_succ,add_comm]] at hb
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
    rw [show 2-1=1 by decide,pow_one]
    omega
  have hpow := double_power (by omega : 0 < q) (hbase.trans_eq (Nat.add_comm _ _))
    (little_term ht hk hj he)
  have hsum := block_geometric_bound (by decide : 2 ≤ 3) hq e
  rw [hb] at hsum
  have ht3 := Nat.mul_le_mul_right (p^j) (show 3 ≤ t by omega)
  have h₁ : p^j ≤ (t^k)^e := by omega
  exact h₁.trans (Nat.pow_le_pow_right (pow_pos (by omega) _) (by omega))

theorem four_length (hp : p.Prime) (ho : Odd p) (hqo : Odd q) (hq : 3 ≤ q)
    (he : 0 < e) (ht : rest p (block q e) = 4) : e = 1 := by
  have hi := length_le_rest hp ho hq he (by omega : rest p (block q e) ≠ 1)
  have hv := part_rest p (block q e)
  rw [ht] at hv
  have h2 : 2 ∣ block q e := by omega
  have hmod := block_at_one (show q ≡ 1 [MOD 2] from Nat.odd_iff.mp hqo) e
  have hlen := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans h2.modEq_zero_nat)
  by_contra hno
  have he3 : e = 3 := by omega
  subst e
  have hf : block q 3 = (q+1)*(q^2+1) := by
    rw [block_odd_index q 1,show block (q^2) 1 = q^2+1 by simp [block,sum_range_succ,add_comm]]
  rw [hf,rest_mul] at ht
  have heven (y : ℕ) (hy : Odd y) : 2 ≤ rest p (y+1) := by
    have hd : 2 ∣ y+1 := by have := Nat.odd_iff.mp hy;omega
    rw [← part_rest p (y+1)] at hd
    have hr := (Nat.prime_two.dvd_mul.mp hd).resolve_left
      (show ¬ 2 ∣ part p (y+1) from (ho.pow).not_two_dvd_nat)
    exact Nat.le_of_dvd (rest_pos _ (by omega)) hr
  have hL := heven q hqo
  have hR := heven (q^2) hqo.pow
  by_cases hpq : p ∣ q+1
  · have hn : ¬p ∣ q^2+1 := by
      intro hd
      have h₂ : p ∣ q^2-1 := by
        rw [show q^2-1 = (q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1]
        exact dvd_mul_of_dvd_left hpq _
      have h := Nat.dvd_sub hd h₂
      rw [show q^2+1-(q^2-1)=2 by have := Nat.one_le_pow 2 q (by omega);omega] at h
      exact ho.not_two_dvd_nat (by
        rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h])
    have hr : rest p (q^2+1) = q^2+1 := by simp [rest,part,Nat.factorization_eq_zero_of_not_dvd hn]
    rw [hr] at ht
    nlinarith only [ht,Nat.mul_le_mul hL (show 10 ≤ q^2+1 by nlinarith)]
  · have hl : rest p (q+1) = q+1 := by simp [rest,part,Nat.factorization_eq_zero_of_not_dvd hpq]
    rw [hl] at ht
    nlinarith only [ht,Nat.mul_le_mul (show 4 ≤ q+1 by omega) hR]

namespace Source

variable (S : Source x p k)
include S

theorem impure_info (h : q ∈ otherSet x p) :
    3 ≤ q ∧ val x p q < k ∧ q ≤ 2^(val x p q)+(extra x p q)^k ∧
      x.factorization q + 1 ≤ extra x p q := by
  obtain ⟨r,hr⟩ := S.nonempty
  obtain ⟨hrp,h3,_⟩ := S.pure_info hr
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  obtain ⟨hqp,hq,he⟩ := odd_block_facts S.odd_x hm
  have hne : r ≠ q := by
    rintro rfl
    exact ht (mem_filter.mp hr).2
  have hd := (((Nat.coprime_primes hrp hqp).mpr hne).pow_right (x.factorization q)
    ).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1)
      (Nat.ordProj_dvd _ _)
  have hx : x ≤ 2*p^k+1 := by have := S.side;unfold Neighbor at this;omega
  have hL := (Nat.mul_le_mul_right _ h3).trans (Nat.le_of_dvd S.odd_x.pos hd)
  have hsum := block_geometric_bound (by decide : 2 ≤ 3) hq (x.factorization q)
  rw [block_eq x p q] at hsum
  have hcost := Nat.mul_le_mul_right (p^(val x p q)) (extra_ge h)
  have hj : val x p q < k := by
    apply (Nat.pow_lt_pow_iff_right S.prime.one_lt).mp
    have := one_lt_pow₀ S.prime.one_lt S.pos.ne'
    omega
  have hneq := (Nat.pow_lt_pow_right (by decide : 1 < 2) hj).trans_le
    (Nat.pow_le_pow_left (extra_ge h) k)
  exact ⟨hq,hj,(base_mod S.side (Nat.dvd_of_mem_primeFactors hm) (block_eq x p q)).size hneq.ne,
    length_le_rest S.prime S.odd hq he ht⟩

theorem impure_all : p^(otherSum x p) ≤ ((extras x p)^(extras x p-1))^k := by
  rw [otherSum, ← prod_pow_eq_pow_sum,extras,← prod_pow,← prod_pow]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro q hq
  obtain ⟨h3,hj,hbase,he⟩ := S.impure_info hq
  have hi := impure_power (extra_ge hq) S.k_two hj he h3 hbase (block_eq x p q)
  rw [← pow_mul, mul_comm k, pow_mul] at hi
  exact hi.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (extra_pos _ _ _)
    (Nat.sub_le_sub_right (Nat.le_of_dvd (extras_pos _ _) (extra_dvd hq)) 1)) k)

theorem impure_four (ht : extras x p = 4) : p^(otherSum x p) ≤ 4^k := by
  rw [otherSum, ← prod_pow_eq_pow_sum, ← ht,extras, ← prod_pow]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro q hq
  obtain ⟨h3,hj,hbase,hlen⟩ := S.impure_info hq
  obtain ⟨hm,hn⟩ := mem_filter.mp hq
  have ht2 := extra_ge hq
  have hd : extra x p q ∣ 4 := ht ▸ extra_dvd hq
  have he : x.factorization q = 1 := by
    obtain ⟨hqp,_,he⟩ := odd_block_facts S.odd_x hm
    have h2 : extra x p q = 2 ∨ extra x p q = 4 := by
      have := Nat.le_of_dvd (by decide : 0 < 4) hd
      rcases (by omega : extra x p q = 2 ∨ extra x p q = 3 ∨ extra x p q = 4)
        with ha|ha|ha
      · exact .inl ha
      · rw [ha] at hd;contradiction
      · exact .inr ha
    rcases h2 with h|h
    · omega
    exact four_length S.prime S.odd (hqp.odd_of_ne_two (by omega)) h3 he h
  have hb := block_eq x p q
  rw [he,show block q 1 = q+1 by simp [block,sum_range_succ,add_comm]] at hb
  have hi := (Nat.pow_lt_pow_right (by decide : 1 < 2) hj).trans_le (Nat.pow_le_pow_left ht2 k)
  have := Nat.mul_le_mul_right (p^(val x p q)) ht2
  omega

end Source

end MO461219.OddPower

end

section
-- MO461219.Odd.Final



/-!
# Simultaneous valuation contradiction

The bound T^(T-1) for the impure contribution competes with the
product of all the distinct pure lengths in p-1. Small T, especially
4, uses the sharper block estimates.
-/

namespace MO461219.OddPower

open Finset

variable {x p k d r T B : ℕ}

theorem large_base (hlim : Limits r T) (hd : 2*r+3 ≤ d) (ht : 7 ≤ T) :
    (T^(T-1))^2 ≤ 2*d^r := by
  by_cases h7 : T=7
  · subst T
    have hr := hlim.seven rfl
    exact le_trans (by decide : (7^(7-1))^2 ≤ 2*21^9) (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega : 21 ≤ d) _).trans (Nat.pow_le_pow_right (by omega) hr)))
  by_cases h8 : T=8
  · subst T
    have hr := hlim.eight rfl
    exact le_trans (by decide : (8^(8-1))^2 ≤ 2*23^10) (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega : 23 ≤ d) _).trans (Nat.pow_le_pow_right (by omega) hr)))
  rcases hlim.nine (by omega) with hr | ⟨rfl,hr⟩
  · rw [← pow_mul]
    exact ((Nat.pow_le_pow_left (show T ≤ d by omega) _).trans (Nat.pow_le_pow_right
      (by omega : 0 < d) (by omega : (T-1)*2 ≤ r))).trans (by omega)
  · exact le_trans (by decide : (9^(9-1))^2 ≤ 2*31^14) (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega : 31 ≤ d) _).trans (Nat.pow_le_pow_right (by omega) hr)))

namespace Source
variable (S : Source x p k)
include S

theorem conflict {a b : ℕ} (hB : p^(otherSum x p) ≤ B^k)
    (hP : a*pureSum x p + b*k ≤ a*k) (hbig : B^a < p^b) : False := by
  have hi := Nat.mul_le_mul_left a S.exponent
  have hl : b*k ≤ otherSum x p*a := by
    rw [mul_add] at hi
    rw [mul_comm (otherSum x p)]
    omega
  have h₁ := Nat.pow_le_pow_right S.prime.pos hl
  rw [pow_mul,pow_mul] at h₁
  have h₂ := Nat.pow_le_pow_left hB a
  rw [← pow_mul B,mul_comm k a,pow_mul] at h₂
  exact (h₁.trans h₂).not_gt (Nat.pow_lt_pow_left hbig S.pos.ne')

theorem three_parity (ht : extras x p = 3) : x+1 = 2*p^k ∧ 4 ∣ p-1 := by
  have hodd : Odd (sigma x) := by
    rw [sigma_eq S.odd_x.pos p,ht]
    exact (by decide : Odd 3).mul S.odd.pow
  obtain ⟨y,hy⟩ := odd_sigma_square S.odd_x hodd
  have hs : x+1 = 2*p^k := by
    rcases S.side with hs|hs
    · exact hs
    have ho : Odd y := by
      apply Nat.odd_iff.mpr
      have := Nat.odd_iff.mp S.odd_x
      by_contra hno
      have hd : 2 ∣ y := by omega
      have : 2 ∣ y^2 := hd.trans (dvd_pow_self _ (by decide))
      omega
    have := odd_square_mod_eight ho
    have := Nat.odd_iff.mp (S.odd.pow (n := k))
    unfold Nat.ModEq at *
    omega
  have hd : p ∣ y^2+1 := by
    rw [← hy,hs];exact dvd_mul_of_dvd_right (dvd_pow_self _ S.pos.ne') _
  exact ⟨hs,four_dvd_of_square S.prime (by have := S.seven;omega) hd⟩

theorem short_impossible (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l)
    (hs : d < 7) : False := by
  obtain ⟨hc,hpair⟩ := S.short h hd hs
  have ht := S.limits.three (by omega)
  have hP : 3*pureSum x p ≤ k := by
    rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩
    · obtain ⟨he,hk,_⟩ := S.three_sum h
      unfold pureSum; omega
    · have := S.pure_sum S.lengths_ne hd
      rw [hc,one_mul] at this
      exact this.le
  have hB : p^(otherSum x p) ≤ 4^k := by
    rcases (by omega : extras x p ≤ 2 ∨ extras x p = 3 ∨ extras x p = 4) with h₂|h₃|h₄
    · refine S.impure_all.trans (Nat.pow_le_pow_left ?_ _)
      have hn := extras_pos x p
      rcases (by omega : extras x p = 1 ∨ extras x p = 2) with hv|hv <;> rw [hv] <;> decide
    · obtain ⟨hx,h4⟩ := S.three_parity h₃
      rcases hpair with ⟨rfl,hp⟩|⟨_,hp⟩
      · have := (S.three_sum h).2.2
        omega
      · omega
    · exact S.impure_four h₄
  exact S.conflict (a := 3) (b := 2) hB (by omega)
    (lt_of_lt_of_le (by decide : 4^3 < 11^2) (Nat.pow_le_pow_left S.p_lower _))

theorem one_impossible (hd : ∀ l ∈ lengths x p, d ≤ l) (h7 : 7 ≤ d)
    (hr : (lengths x p).card = 1) : False := by
  have hi := S.pure_sum S.lengths_ne (d := 7) (fun l hl => h7.trans (hd l hl))
  rw [hr, one_mul] at hi
  have hP : 5*pureSum x p < k := hi
  have hp := S.count_lower (d := 7) (fun l hl => h7.trans (hd l hl))
  rw [hr,pow_one] at hp
  have h17 : 17 ≤ p := by
    have hl := S.prime
    by_contra! hn
    rcases (by omega : p=15 ∨ p=16) with rfl|rfl <;> contradiction
  have ht := S.limits.three (by omega)
  have hB : p^(otherSum x p) ≤ 9^k := by
    by_cases h4 : extras x p = 4
    · exact (S.impure_four h4).trans (Nat.pow_le_pow_left (by decide) _)
    refine S.impure_all.trans (Nat.pow_le_pow_left ?_ _)
    exact (Nat.pow_le_pow_left (show extras x p ≤ 3 by omega) _).trans
      (Nat.pow_le_pow_right (by decide) (show extras x p - 1 ≤ 2 by omega))
  exact S.conflict (a := 5) (b := 4) hB (by omega)
    (lt_of_lt_of_le (by decide : 9^5 < 17^4) (Nat.pow_le_pow_left h17 _))

theorem many_impossible (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l)
    (h7 : 7 ≤ d) (hr : 2 ≤ (lengths x p).card) : False := by
  let r := (lengths x p).card
  let T := extras x p
  have hl : Limits r T := S.limits
  have hr2 : 2 ≤ r := hr
  have hge : 2*r+3 ≤ d := S.least_ge h hd h7
  have hp : 2*d^r < p := S.count_lower hd
  have hP : 2*pureSum x p < k := by
    have hi := S.pure_sum S.lengths_ne (d := 2*r+2) (fun l hh => by have := hd l hh;omega)
    rw [Nat.add_sub_cancel] at hi
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    unfold pureSum
    rw [← mul_assoc, mul_comm r 2]
    exact hi
  have aux (B : ℕ) (hB : p^(otherSum x p) ≤ B^k) (hb : B^2 ≤ 2*d^r) : False :=
    S.conflict (a := 2) (b := 1) hB (by omega) (by rw [pow_one];exact hb.trans_lt hp)
  by_cases hs : T ≤ 4
  · have hB : p^(otherSum x p) ≤ 9^k := by
      by_cases h4 : T = 4
      · exact (S.impure_four h4).trans (Nat.pow_le_pow_left (by decide) _)
      refine S.impure_all.trans (Nat.pow_le_pow_left ?_ _)
      exact (Nat.pow_le_pow_left (show T ≤ 3 by omega) _).trans
        (Nat.pow_le_pow_right (by decide) (show T - 1 ≤ 2 by omega))
    exact aux 9 hB (le_trans (by decide : 9^2 ≤ 2*7^2) (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left h7 _).trans (Nat.pow_le_pow_right (by omega) hr2))))
  have hB : p^(otherSum x p) ≤ (T^(T-1))^k := S.impure_all
  by_cases ht : 7 ≤ T
  · exact aux _ hB (large_base hl hge ht)
  have hr4 : 4 ≤ r := by
    by_contra! hn
    exact hs (hl.three (by omega))
  have h13 : 13 ≤ d := S.count_four h hd hr4
  rcases (by omega : T = 5 ∨ T = 6) with h5|h6
  · rw [h5] at hB
    by_cases hh : r=4
    · have hi : (13-2)*pureSum x p < r*k :=
        S.pure_sum S.lengths_ne (fun l hh => h13.trans (hd l hh))
      rw [hh] at hi hp
      have hb := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h13 4)).trans_lt hp
      exact S.conflict (a := 11) (b := 7) hB (by omega) (lt_of_lt_of_le
        (by decide +kernel : (5^(5-1))^11 < (2*13^4)^7) (Nat.pow_le_pow_left hb.le _))
    exact aux _ hB (le_trans (by decide +kernel : (5^(5-1))^2 ≤ 2*13^5)
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h13 _).trans (Nat.pow_le_pow_right
        (by omega) (by omega : 5 ≤ r)))))
  · rw [h6] at hB
    have hr6 : 6 ≤ r := by
      by_contra! hn
      have := hl.five (by omega)
      omega
    have h15 : 15 ≤ d := by omega
    by_cases hh : r=6
    · have hi : (15-2)*pureSum x p < r*k :=
        S.pure_sum S.lengths_ne (fun l hh => h15.trans (hd l hh))
      rw [hh] at hi hp
      have hb := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h15 6)).trans_lt hp
      exact S.conflict (a := 13) (b := 7) hB (by omega) (lt_of_lt_of_le
        (by decide +kernel : (6^(6-1))^13 < (2*15^6)^7) (Nat.pow_le_pow_left hb.le _))
    exact aux _ hB (le_trans (by decide +kernel : (6^(6-1))^2 ≤ 2*15^7)
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h15 _).trans (Nat.pow_le_pow_right
        (by omega) (by omega : 7 ≤ r)))))

theorem impossible : False := by
  let d := (lengths x p).min' S.lengths_ne
  have h : d ∈ lengths x p := min'_mem _ _
  have hd : ∀ l ∈ lengths x p, d ≤ l := fun l hl => min'_le _ _ hl
  by_cases h7 : 7 ≤ d
  · have hr := card_pos.mpr S.lengths_ne
    by_cases hr1 : (lengths x p).card = 1
    · exact S.one_impossible hd h7 hr1
    · exact S.many_impossible h hd h7 (by omega)
  · exact S.short_impossible h hd (by omega)

end Source

end MO461219.OddPower

end

section
-- MO461219.AllPrimePowers


/-!
# All prime-power inputs

An odd prime power dividing the divisor sum of either neighbor of
twice itself forces a prime lower neighbor. For the original problem
we also have the separate two-adic proof.
-/

namespace MO461219

open Finset OddPower

theorem odd_neighbor {x p k : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (hs : x + 1 = 2*p^k ∨ x = 2*p^k + 1) (hd : p^k ∣ sigma x) :
    (2*p^k-1).Prime := by
  by_contra hc
  have hne := one_lt_pow₀ hp.one_lt hk.ne'
  have hx : Odd x := Nat.odd_iff.mpr (by omega)
  have h5 : 5 ≤ p^k := by
    have := Nat.odd_iff.mp (ho.pow (n := k))
    by_contra! hn
    rw [show p^k = 3 by omega] at hc
    exact hc Nat.prime_five
  obtain ⟨q,hq,hb⟩ := needs_pure hp ho h5 hs hc hd
  obtain ⟨hqp,h3,he⟩ := odd_block_facts hx hq
  have ht : extra x p q = 1 := by
    unfold extra rest
    rw [hb]
    exact Nat.div_self (block_pos q _)
  obtain ⟨hl,hl3,hpred⟩ := prime_length hp ho h3 (hqp.odd_of_ne_two (by omega)) he ht
  have h7 : 7 ≤ p := by
    have := Nat.odd_iff.mp ho
    have := hp.two_le
    have hh := Nat.le_of_dvd (by omega : 0 < p-1) hpred
    have := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
    by_contra! hn
    rw [show x.factorization q+1 = 3 by omega] at hpred
    omega
  exact (show Source x p k from ⟨⟨hp,ho,h7,hk,hs⟩,hd,⟨q,mem_filter.mpr ⟨hq,ht⟩⟩⟩).impossible

theorem odd_prime_power {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (h : Covered (p^k)) : (2*p^k-1).Prime := by
  by_contra hc
  obtain ⟨x,hx,hd,_⟩ := prime_power_obstruction hp ho hk h hc
  simp only [mem_insert, mem_singleton] at hx
  have := one_lt_pow₀ hp.one_lt hk.ne'
  exact hc (odd_neighbor hp ho hk (by omega) hd)

theorem all_prime_powers {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : Covered (p^k)) : (2*p^k-1).Prime := by
  by_cases h2 : p = 2
  · subst p;exact power_two hk h
  · exact odd_prime_power hp (hp.odd_of_ne_two h2) hk h

theorem prime_power_original {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : Nat.totient (2 * (p^k)^2) ∣ ∑ d ∈ (4 * (p^k)^2 - 1).divisors, d) :
    (2*p^k-1).Prime := by
  have hn := one_lt_pow₀ hp.one_lt hk.ne'
  change Nat.totient (2 * (p^k)^2) ∣ sigma (4 * (p^k)^2 - 1) at h
  rw [totient_identity hn,sigma_identity hn] at h
  exact all_prime_powers hp hk h

theorem conjecture_iff_multiple :
    Conjecture ↔ ∀ n : ℕ, 1 < n → 2 ≤ n.primeFactors.card → Covered n → (2*n-1).Prime := by
  rw [conjecture_iff_neighbors]
  constructor
  · exact fun h n hn _ => h n hn
  intro h n hn hcov
  by_cases h2 : 2 ≤ n.primeFactors.card
  · exact h n hn h2 hcov
  have hpos := card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  obtain ⟨p,hp⟩ := card_eq_one.mp (show n.primeFactors.card = 1 by omega)
  have hm : p ∈ n.primeFactors := by rw [hp];exact mem_singleton_self _
  have hpr := Nat.prime_of_mem_primeFactors hm
  have hpow : (∏ q ∈ n.primeFactors, q^n.factorization q) = n :=
    Nat.prod_factorization_pow_eq_self (show n ≠ 0 by omega)
  rw [hp,prod_singleton] at hpow
  have he := hpr.factorization_pos_of_dvd (by omega : n ≠ 0) (Nat.dvd_of_mem_primeFactors hm)
  exact hpow ▸ all_prime_powers hpr he (by rw [hpow];exact hcov)

end MO461219

end

theorem OMA.solution : OMA.R_mo_461219_R2.H1 := by
  intro q k hq hk
  exact MO461219.prime_power_original hq (by omega : 0 < k)
