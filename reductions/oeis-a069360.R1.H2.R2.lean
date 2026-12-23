import OMAReductions.R_oeis_a069360_R1
import Mathlib

-- Credit: @William7743
/-
For the odd tail in @hafidh561's reduction of A069360, put X = 4n.
Restrict each summand to 5 or 7 mod 8 and to 2, 4, 5 or 7 mod 9.
This rules out squares and cubes. The surviving proper prime powers
in (X/6, 5X/6] have exponents at least five and distinct prime bases.
Their total von Mangoldt mass is at most the sum of log b for primes
5 ≤ b with b^5 ≤ X. This proves H1 without any analytic hypothesis.

Count unordered pairs only. In the absence of a prime pair, choosing
one nonprime per pair gives an injection. Bound its partner by log X.
H2 asks for a correlation exceeding this error. It is a sufficient
condition with extra restrictions, and remains open.
-/

namespace OMA.R_oeis_a069360_R1_H2_R2
open Finset ArithmeticFunction
open scoped Classical

/-- Uniform bound for the mass on nonprimes. The interval has multiplicative
width strictly below five, so each surviving base can contribute at most once. -/
def H1 : Prop :=
  ∀ X : ℕ, ∀ T : Finset ℕ,
    (∀ t ∈ T, X < 6 * t ∧ 6 * t ≤ 5 * X ∧ ¬ t.Prime ∧
      (t % 8 = 5 ∨ t % 8 = 7) ∧ (t % 9 = 2 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 7)) →
    (∑ t ∈ T, Λ t) ≤
      ∑ b ∈ Icc 5 X with b.Prime ∧ b ^ 5 ≤ X, Real.log (b : ℝ)

/-- A lower bound for a restricted, unordered von Mangoldt convolution.
Both entries may be powers. This is the outstanding analytic input. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → n % 2 = 1 →
    let X := 4 * n
    Real.log (X : ℝ) * (∑ b ∈ Icc 5 X with b.Prime ∧ b ^ 5 ≤ X, Real.log (b : ℝ)) <
      ∑ i ∈ Ioc (X / 6) (X / 2) with
        ((i % 8 = 5 ∨ i % 8 = 7) ∧ (i % 9 = 2 ∨ i % 9 = 4 ∨ i % 9 = 5 ∨ i % 9 = 7)) ∧
        (((X-i) % 8 = 5 ∨ (X-i) % 8 = 7) ∧
          ((X-i) % 9 = 2 ∨ (X-i) % 9 = 4 ∨ (X-i) % 9 = 5 ∨ (X-i) % 9 = 7)),
        Λ i * Λ (X-i)

theorem power_shape {t : ℕ} (h : IsPrimePow t) (hn : ¬t.Prime)
    (h8 : t % 8 = 5 ∨ t % 8 = 7)
    (h9 : t % 9 = 2 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 7) :
    t.minFac.Prime ∧ 5 ≤ t.minFac ∧ ∃ k : ℕ, 5 ≤ k ∧ t.minFac ^ k = t := by
  obtain ⟨b, k, hb, hk, rfl⟩ := (isPrimePow_nat_iff t).mp h
  rw [hb.pow_minFac hk.ne']
  have bd : b ∣ b ^ k := dvd_pow_self b hk.ne'
  have h5 : 5 ≤ b := by
    have h2 := hb.two_le
    by_contra! hlt
    interval_cases b
    · rw [Nat.dvd_iff_mod_eq_zero] at bd
      omega
    · rw [Nat.dvd_iff_mod_eq_zero] at bd
      omega
    · norm_num at hb
  refine ⟨hb, h5, k, ?_, rfl⟩
  by_contra! hlt
  interval_cases k
  · exact hn (by simpa using hb)
  · rw [Nat.pow_mod] at h8
    have hle := Nat.mod_lt b (by decide : 0 < 8)
    generalize b % 8 = r at h8 hle
    interval_cases r <;> norm_num at h8
  · rw [Nat.pow_mod] at h9
    have hle := Nat.mod_lt b (by decide : 0 < 9)
    generalize b % 9 = r at h9 hle
    interval_cases r <;> norm_num at h9
  · rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, Nat.pow_mod] at h8
    have hle := Nat.mod_lt (b^2) (by decide : 0 < 8)
    generalize (b^2) % 8 = r at h8 hle
    interval_cases r <;> norm_num at h8

theorem gap {X b j k : ℕ} (hb : 5 ≤ b) (hlo : X < 6 * b ^ j)
    (hhi : 6 * b ^ k ≤ 5 * X) : k ≤ j := by
  by_contra! h
  have g : b ^ j * 5 ≤ b ^ k := calc
    _ ≤ b ^ j * b := Nat.mul_le_mul_left _ hb
    _ = b ^ (j + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h
  omega

theorem fifth_root_bound : H1 := by
  intro X T hT
  let U := T.filter fun t => IsPrimePow t
  have prop (t : ℕ) (ht : t ∈ U) :
      X < 6 * t ∧ 6 * t ≤ 5 * X ∧ t.minFac.Prime ∧ 5 ≤ t.minFac ∧
        ∃ k : ℕ, 5 ≤ k ∧ t.minFac ^ k = t := by
    obtain ⟨ht', hp⟩ := mem_filter.mp ht
    obtain ⟨hl, hu, hn, h8, h9⟩ := hT t ht'
    exact ⟨hl, hu, power_shape hp hn h8 h9⟩
  have inj : Set.InjOn Nat.minFac ↑U := by
    intro t ht u hu eq
    obtain ⟨lt, ut, _, h5, j, _, hj⟩ := prop t ht
    obtain ⟨lu, uu, _, _, k, _, hk⟩ := prop u hu
    rw [← eq] at hk
    have e : j = k := le_antisymm
      (gap h5 (by rwa [hk]) (by rwa [hj]))
      (gap h5 (by rwa [hj]) (by rwa [hk]))
    exact hj.symm.trans (e ▸ hk : t.minFac ^ j = u)
  have sub : U.image Nat.minFac ⊆ (Icc 5 X).filter (fun b => b.Prime ∧ b ^ 5 ≤ X) := by
    intro b h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    obtain ⟨_, up, hp, h5, k, hk, he⟩ := prop t ht
    have hpow : t.minFac ^ 5 ≤ X :=
      (Nat.pow_le_pow_right hp.pos hk).trans (by rw [he]; omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h5, (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hpow⟩,
      hp, hpow⟩
  calc
    (∑ t ∈ T, Λ t) = ∑ t ∈ U, Λ t := by
      symm
      apply sum_subset (filter_subset _ _)
      intro t ht hn
      by_contra h
      exact hn (mem_filter.mpr ⟨ht, vonMangoldt_ne_zero_iff.mp h⟩)
    _ = ∑ b ∈ U.image Nat.minFac, Real.log (b : ℝ) := by
      rw [sum_image inj]
      exact sum_congr rfl fun t ht => by rw [vonMangoldt_apply, if_pos (mem_filter.mp ht).2]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg sub fun b hb _ => Real.log_nonneg ?_
      have h5 := (mem_Icc.mp (mem_filter.mp hb).1).1
      exact_mod_cast (show 1 ≤ b by omega)

/-- All nine target classes have an allowed pair, already in the
summation interval. This is a consistency check, not a prime-count estimate. -/
theorem interval_residues (X : ℕ) (hx : 8000 < X) (hr : X % 8 = 4) :
    ∃ i ∈ Ioc (X / 6) (X / 2),
      ((i % 8 = 5 ∨ i % 8 = 7) ∧ (i % 9 = 2 ∨ i % 9 = 4 ∨ i % 9 = 5 ∨ i % 9 = 7)) ∧
      (((X-i) % 8 = 5 ∨ (X-i) % 8 = 7) ∧
        ((X-i) % 9 = 2 ∨ (X-i) % 9 = 4 ∨ (X-i) % 9 = 5 ∨ (X-i) % 9 = 7)) := by
  have cases9 : X % 72 = 4 ∨ X % 72 = 12 ∨ X % 72 = 20 ∨ X % 72 = 28 ∨
      X % 72 = 36 ∨ X % 72 = 44 ∨ X % 72 = 52 ∨ X % 72 = 60 ∨ X % 72 = 68 := by omega
  let a := 72 * (X / 432 + 1)
  have ha : X / 6 < a ∧ a + 71 ≤ X / 2 := by unfold a; omega
  have ham : a % 72 = 0 := by unfold a; omega
  rcases cases9 with h|h|h|h|h|h|h|h|h
  · exact ⟨a + 29, mem_Ioc.mpr (by omega), by omega⟩
  · exact ⟨a + 5, mem_Ioc.mpr (by omega), by omega⟩
  · exact ⟨a + 7, mem_Ioc.mpr (by omega), by omega⟩
  · exact ⟨a + 5, mem_Ioc.mpr (by omega), by omega⟩
  · exact ⟨a + 5, mem_Ioc.mpr (by omega), by omega⟩
  · exact ⟨a + 13, mem_Ioc.mpr (by omega), by omega⟩
  · exact ⟨a + 5, mem_Ioc.mpr (by omega), by omega⟩
  · exact ⟨a + 13, mem_Ioc.mpr (by omega), by omega⟩
  · exact ⟨a + 7, mem_Ioc.mpr (by omega), by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a069360_R1.H2 := by
  intro mass corr n hn odd
  let X := 4 * n
  have low := corr n hn odd
  let good : ℕ → Prop := fun t =>
    (t % 8 = 5 ∨ t % 8 = 7) ∧ (t % 9 = 2 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 7)
  let S := (Ioc (X / 6) (X / 2)).filter fun i => good i ∧ good (X-i)
  let f : ℕ → ℕ := fun i => if i.Prime then X-i else i
  have bounds (i : ℕ) (hi : i ∈ S) : X / 6 < i ∧ i ≤ X / 2 :=
    mem_Ioc.mp (mem_filter.mp hi).1
  by_contra no
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj he
    have := bounds i hi
    have := bounds j hj
    unfold f at he
    split_ifs at he <;> omega
  have upper := mass X (S.image f) (by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    have hb := bounds i hi
    obtain ⟨hl, hr⟩ := (mem_filter.mp hi).2
    unfold f
    split
    next hp =>
      refine ⟨by omega, by omega, ?_, hr⟩
      intro hq
      exact no (OMA.R_oeis_a069360_R1.a_pos_of hp hq (by omega) (by change i + (X-i) = X; omega))
    next hp => exact ⟨by omega, by omega, hp, hl⟩)
  have log_bound (j : ℕ) (hj : 0 < j) (hj' : j ≤ X) : Λ j ≤ Real.log (X : ℝ) :=
    vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hj'))
  apply (not_lt_of_ge _ low)
  change (∑ i ∈ S, Λ i * Λ (X-i)) ≤ Real.log (X : ℝ) * _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left upper
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by unfold X; omega))))
  rw [sum_image inj, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hb := bounds i hi
  unfold f
  split
  · exact mul_le_mul_of_nonneg_right (log_bound i (by omega) (by omega)) vonMangoldt_nonneg
  · rw [mul_comm (Λ i)]
    exact mul_le_mul_of_nonneg_right (log_bound (X-i) (by omega) (by omega)) vonMangoldt_nonneg

end OMA.R_oeis_a069360_R1_H2_R2

