import FormalConjectures.Wikipedia.PrimesAndPerfectSquares
import Mathlib

/-!
# Detecting primes one more than a square by two divisor sums

On intervals (X, 2X] with X = 2^(3k), split the logarithmic divisor identity
at X^(1/3). The short part counts roots of a quadratic congruence. The long
part asks for a one-sided cancellation bound. Both estimates remain open.

The combined weight also sees proper prime powers. Consecutive squares
exclude exponent two, so their bases are below 2^(2k+1). Counting possible
base-exponent pairs bounds their total weight by X/4 for k at least 32.
-/

namespace OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2

open Finset ArithmeticFunction Filter

private lemma split_sum (X D : ℕ) :
    (∑ d ∈ Icc 1 D, (moebius d : ℝ) * Real.log d *
      (((Ioc X (2 * X)).filter fun n => d ∣ n ^ 2 + 1).card : ℝ)) +
    (∑ n ∈ Ioc X (2 * X), ∑ d ∈ (n ^ 2 + 1).divisors with D < d,
      (moebius d : ℝ) * Real.log d) =
    -(∑ n ∈ Ioc X (2 * X), vonMangoldt (n ^ 2 + 1)) := by
  let w := fun d : ℕ => (moebius d : ℝ) * Real.log d
  have short (d : ℕ) :
      w d * (((Ioc X (2 * X)).filter fun n => d ∣ n ^ 2 + 1).card : ℝ) =
      ∑ n ∈ Ioc X (2 * X), if d ∣ n ^ 2 + 1 then w d else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  change (∑ d ∈ Icc 1 D, w d * _) + _ = _
  simp_rw [short]
  rw [sum_comm, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  have hs : (Icc 1 D).filter (fun d => d ∣ n ^ 2 + 1) =
      (n ^ 2 + 1).divisors.filter (fun d => d ≤ D) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, by omega⟩, h.1.2⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (by omega), h.2⟩, h.1.1⟩⟩
  rw [← sum_filter, hs]
  have h := sum_filter_add_sum_filter_not (n ^ 2 + 1).divisors (fun d => d ≤ D) w
  simp only [not_le] at h
  exact h.trans sum_moebius_mul_log_eq

private lemma size_bound (k n : ℕ) (hn : n ≤ 2 * 2 ^ (3 * k)) :
    n ^ 2 + 1 < 2 ^ (6 * k + 3) := by
  have h : (2 * 2 ^ (3 * k)) ^ 2 * 2 = (2 : ℕ) ^ (6 * k + 3) := by
    rw [mul_pow, ← pow_mul, show 6 * k + 3 = 3 * k * 2 + 3 by omega, pow_add]
    ring
  rw [← h]
  have hx : 0 < (2 : ℕ) ^ (3 * k) := by positivity
  nlinarith [Nat.pow_le_pow_left hn 2]

private lemma support_bound (k : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ n ≤ 2 * 2 ^ (3 * k) ∧
      ¬ (n ^ 2 + 1).Prime ∧ vonMangoldt (n ^ 2 + 1) ≠ 0) :
    s.card ≤ 2 ^ (2 * k + 1) * (6 * k + 3) := by
  let box := range (2 ^ (2 * k + 1)) ×ˢ range (6 * k + 3)
  have sub : s.image (fun n => n ^ 2 + 1) ⊆ box.image (fun a => a.1 ^ a.2) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hn0, hnX, hnp, hv⟩ := hs n hn
    obtain ⟨p, e, hp, he, hpow⟩ :=
      (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hv)
    have he3 : 3 ≤ e := by
      by_contra! h
      interval_cases e
      · rw [pow_one] at hpow
        exact hnp (hpow ▸ hp)
      · by_cases hpn : p ≤ n
        · nlinarith
        · nlinarith [show n + 1 ≤ p by omega]
    have hb : p ^ e < 2 ^ (6 * k + 3) := hpow ▸ size_bound k n hnX
    have hp' : p < 2 ^ (2 * k + 1) := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
      rw [← pow_mul, show (2 * k + 1) * 3 = 6 * k + 3 by omega]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos he3) hb
    have he' : e < 6 * k + 3 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt (Nat.pow_le_pow_left hp.two_le e) hb)
    exact mem_image.mpr ⟨(p, e), mem_product.mpr ⟨mem_range.mpr hp', mem_range.mpr he'⟩, hpow⟩
  have hinj : Function.Injective (fun n : ℕ => n ^ 2 + 1) :=
    fun _ _ he => Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_right_cancel he)
  have h := (card_le_card sub).trans card_image_le
  simpa only [card_image_of_injective _ hinj, box, card_product, card_range] using h

private lemma scale_bound (k : ℕ) (hk : 32 ≤ k) :
    4 * (2 ^ (2 * k + 1) * (6 * k + 3) * (6 * k + 3)) ≤ 2 ^ (3 * k) := by
  have aux : 8 * (6 * k + 3) ^ 2 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ 2 j]
      nlinarith [Nat.mul_le_mul_left j hj]
  calc
    _ = 2 ^ (2 * k) * (8 * (6 * k + 3) ^ 2) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (2 * k) * 2 ^ k := Nat.mul_le_mul_left _ aux
    _ = _ := by rw [← pow_add, show 2 * k + k = 3 * k by omega]

/-- If no prime occurs, the entire weight is bounded by counting higher powers. -/
private lemma no_prime_bound (k : ℕ) (hk : 32 ≤ k)
    (hnp : ∀ n ∈ Ioc (2 ^ (3 * k)) (2 * 2 ^ (3 * k)), ¬ (n ^ 2 + 1).Prime) :
    (∑ n ∈ Ioc (2 ^ (3 * k)) (2 * 2 ^ (3 * k)), vonMangoldt (n ^ 2 + 1)) ≤
      ((2 ^ (3 * k) : ℕ) : ℝ) / 4 := by
  classical
  let I : Finset ℕ := Ioc (2 ^ (3 * k)) (2 * 2 ^ (3 * k))
  let S := I.filter fun n => vonMangoldt (n ^ 2 + 1) ≠ 0
  have hc : S.card ≤ 2 ^ (2 * k + 1) * (6 * k + 3) := by
    apply support_bound
    intro n hn
    obtain ⟨hi, hv⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    exact ⟨by omega, hu, hnp n hi, hv⟩
  have hlog (n : ℕ) (hn : n ∈ S) :
      vonMangoldt (n ^ 2 + 1) ≤ ((6 * k + 3 : ℕ) : ℝ) := by
    have hu := (mem_Ioc.mp (mem_filter.mp hn).1).2
    calc
      _ ≤ Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := vonMangoldt_le_log
      _ ≤ Real.log ((2 : ℝ) ^ (6 * k + 3)) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast (size_bound k n hu).le
      _ ≤ _ := by
        rw [Real.log_pow]
        exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hmass : 4 * (S.card * (6 * k + 3)) ≤ 2 ^ (3 * k) :=
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hc)).trans (scale_bound k hk)
  calc
    _ = ∑ n ∈ S, vonMangoldt (n ^ 2 + 1) :=
      (sum_filter_of_ne (s := I) (fun _ _ h => h)).symm
    _ ≤ ∑ _n ∈ S, ((6 * k + 3 : ℕ) : ℝ) := sum_le_sum hlog
    _ = (S.card : ℝ) * ((6 * k + 3 : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm _ (4 : ℝ)]
      exact_mod_cast hmass

/-- The short divisors give a negative main term along unbounded scales. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
    let X : ℕ := 2 ^ (3 * k)
    (∑ d ∈ Icc 1 (2 ^ k : ℕ), (moebius d : ℝ) * Real.log d *
      (((Ioc X (2 * X)).filter fun n : ℕ => d ∣ n ^ 2 + 1).card : ℝ)) < -(X : ℝ) / 2

/-- The complementary divisors cannot cancel more than a quarter of the interval length. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let X : ℕ := 2 ^ (3 * k)
    (∑ n ∈ Ioc X (2 * X), ∑ d ∈ (n ^ 2 + 1).divisors with 2 ^ k < d,
      (moebius d : ℝ) * Real.log d) ≤ (X : ℝ) / 4

theorem main : H1 → H2 → type_of% @PrimesAndPerfectSquares.infinite_prime_sq_add_one := by
  intro hshort hlong
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlong
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, hs⟩ := hshort (max 32 (max K B))
  have hl := hK k (by omega)
  let X : ℕ := 2 ^ (3 * k)
  have hX : B < X := lt_of_le_of_lt (by omega : B ≤ 3 * k) Nat.lt_two_pow_self
  by_contra! h
  have hnp : ∀ n ∈ Ioc X (2 * X), ¬ (n ^ 2 + 1).Prime := by
    intro n hn hp
    exact (not_le_of_gt (hX.trans (mem_Ioc.mp hn).1)) (h n (Nat.prime_iff.mp hp))
  have hb := no_prime_bound k (by omega) hnp
  have he := split_sum X (2 ^ k)
  dsimp only [X] at he hs hl
  linarith

end OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2

