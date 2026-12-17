import OMAReductions.R_Dickson_infinite_sexy_primes_R1
import Mathlib

/-!
Drop primality of the unshifted integer and majorize its indicator by
the prime-power weight divided by log X. In the resulting divisor sum,
keep d ≤ n/d on the progression side and switch to m = n/d on the
other side. Both outer variables are then at most √(2X). The strict
inequality on the switched side counts the square boundary only once.
-/

namespace OMA.R_Dickson_infinite_sexy_primes_R1_H3_R1

open Finset ArithmeticFunction Filter

/-- Short moduli acting on the shifted triple products. -/
def H1 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let A := (Ioc X (2*X)).filter fun n =>
      (2*X+6)^2 < (n+6).minFac^9 ∧ (n+6).primeFactorsList.length = 3
    let w := fun d : ℕ => -((moebius d : ℤ) : ℝ) * Real.log d
    5 * (∑ d ∈ Icc 1 (2*X).sqrt, w d *
      ((A.filter fun n => d ∣ n ∧ d*d ≤ n).card : ℝ)) ≤ 4 * ((X : ℝ) / Real.log X)

/-- Signed correlations with the long factor, averaged over short cofactors. -/
def H2 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let A := (Ioc X (2*X)).filter fun n =>
      (2*X+6)^2 < (n+6).minFac^9 ∧ (n+6).primeFactorsList.length = 3
    let w := fun d : ℕ => -((moebius d : ℤ) : ℝ) * Real.log d
    5 * (∑ m ∈ Icc 1 (2*X).sqrt,
      ∑ d ∈ (Ioc m (2*X / m)).filter (fun d => d*m ∈ A), w d) ≤ (X : ℝ) / Real.log X

lemma switch_card {Y d : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 Y) (hd : 0 < d) :
    ((Icc 1 Y.sqrt).filter (fun m => m < d ∧ d*m ∈ A)).card =
    (A.filter (fun n => d ∣ n ∧ ¬ d*d ≤ n)).card := by
  apply card_bij (fun m _ => d*m)
  · intro m hm
    obtain ⟨_, hmd, h⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨h, dvd_mul_right _ _, not_le.mpr (Nat.mul_lt_mul_of_pos_left hmd hd)⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro n hn
    obtain ⟨ha, ⟨m, rfl⟩, hlt⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hA ha)
    have hmd : m < d := by
      by_contra! h
      exact hlt (Nat.mul_le_mul_left d h)
    have hp : 1 ≤ m := Nat.pos_of_dvd_of_pos (dvd_mul_left m d) hl
    have hm : m ≤ Y.sqrt :=
      Nat.le_sqrt.mpr ((Nat.mul_le_mul_right m hmd.le).trans hu)
    exact ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hm⟩, hmd, ha⟩, rfl⟩

lemma hyperbola {Y : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 Y) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 Y, w d * ((A.filter fun n => d ∣ n).card : ℝ)) =
    (∑ d ∈ Icc 1 Y.sqrt, w d * ((A.filter fun n => d ∣ n ∧ d*d ≤ n).card : ℝ)) +
    ∑ m ∈ Icc 1 Y.sqrt, ∑ d ∈ (Ioc m (Y / m)).filter (fun d => d*m ∈ A), w d := by
  have short :
      (∑ d ∈ Icc 1 Y.sqrt, w d * ((A.filter fun n => d ∣ n ∧ d*d ≤ n).card : ℝ)) =
      ∑ d ∈ Icc 1 Y, w d * ((A.filter fun n => d ∣ n ∧ d*d ≤ n).card : ℝ) := by
    refine sum_subset (Icc_subset_Icc_right (Nat.sqrt_le_self _)) ?_
    intro d hd hd'
    have h : ¬ d*d ≤ Y := fun hle =>
      hd' (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, Nat.le_sqrt.mpr hle⟩)
    have he : (A.filter fun n => d ∣ n ∧ d*d ≤ n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨ha, _, hb⟩ := mem_filter.mp hn
      exact h (hb.trans (mem_Icc.mp (hA ha)).2)
    simp [he]
  have long (m : ℕ) (hm : m ∈ Icc 1 Y.sqrt) :
      (Ioc m (Y / m)).filter (fun d => d*m ∈ A) =
      (Icc 1 Y).filter (fun d => m < d ∧ d*m ∈ A) := by
    have hp : 0 < m := (mem_Icc.mp hm).1
    ext d
    simp only [mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨hl, hu⟩, ha⟩
      exact ⟨⟨by omega, hu.trans (Nat.div_le_self _ _)⟩, hl, ha⟩
    · rintro ⟨_, hl, ha⟩
      exact ⟨⟨hl, (Nat.le_div_iff_mul_le hp).mpr (mem_Icc.mp (hA ha)).2⟩, ha⟩
  rw [short, sum_congr (s₁ := Icc 1 Y.sqrt) (s₂ := Icc 1 Y.sqrt) rfl
    (fun m hm => show (∑ d ∈ (Ioc m (Y / m)).filter (fun d => d*m ∈ A), w d) =
      ∑ d ∈ Icc 1 Y, if m < d ∧ d*m ∈ A then w d else 0 by rw [long m hm, sum_filter])]
  rw [sum_comm (s := Icc 1 Y.sqrt), ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, switch_card hA (mem_Icc.mp hd).1,
    mul_comm _ (w d), ← mul_add, ← Nat.cast_add]
  congr 2
  simpa only [filter_filter] using
    (card_filter_add_card_filter_not (s := A.filter (fun n => d ∣ n)) (fun n => d*d ≤ n)).symm

lemma weighted {Y : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 Y) :
    (∑ n ∈ A, vonMangoldt n) =
    ∑ d ∈ Icc 1 Y, (-((moebius d : ℤ) : ℝ) * Real.log d) *
      ((A.filter fun n => d ∣ n).card : ℝ) := by
  let w := fun d : ℕ => -((moebius d : ℤ) : ℝ) * Real.log d
  have row (n : ℕ) (hn : n ∈ A) :
      vonMangoldt n = ∑ d ∈ Icc 1 Y, if d ∣ n then w d else 0 := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hA hn)
    have he : (Icc 1 Y).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      rw [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, by omega⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl, (Nat.le_of_dvd hl h.1).trans hu⟩, h.1⟩⟩
    rw [← sum_filter, he]
    have h : (∑ d ∈ n.divisors, ((moebius d : ℤ) : ℝ) * Real.log d) = -vonMangoldt n :=
      sum_moebius_mul_log_eq (n := n)
    simp only [w, neg_mul, sum_neg_distrib, h, neg_neg]
  rw [sum_congr rfl row, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem main : H1 → H2 → OMA.R_Dickson_infinite_sexy_primes_R1.H3 := by
  intro hs hl
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((hs.and hl).and (eventually_ge_atTop 2))
  refine ⟨B, fun X hX => ?_⟩
  obtain ⟨⟨ha, hb⟩, hx⟩ := hB X hX
  let A := (Ioc X (2*X)).filter fun n =>
    (2*X+6)^2 < (n+6).minFac^9 ∧ (n+6).primeFactorsList.length = 3
  let w := fun d : ℕ => -((moebius d : ℤ) : ℝ) * Real.log d
  have hA : A ⊆ Icc 1 (2*X) := by
    intro n hn
    obtain ⟨lo, hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨by omega, hi⟩
  have hsum : (∑ n ∈ A, vonMangoldt n) ≤ (X : ℝ) / Real.log X := by
    rw [weighted hA, hyperbola hA w]
    dsimp only at ha hb
    unfold A w
    linarith only [ha, hb]
  let pool := (Ioc X (2*X)).filter fun p =>
    p.Prime ∧ (2*X+6)^2 < (p+6).minFac^9 ∧ (p+6).primeFactorsList.length ≤ 4
  let T := pool.filter fun p => (p+6).primeFactorsList.length = 3
  have hsub : T ⊆ A := by
    intro n hn
    obtain ⟨ht, he⟩ := mem_filter.mp hn
    obtain ⟨hi, _, hr, _⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hi, hr, he⟩
  have hx' : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hp := Real.log_pos hx'
  change (T.card : ℝ) ≤ (X : ℝ) / (Real.log X)^2
  rw [show (X : ℝ) / (Real.log X)^2 = (X : ℝ) / Real.log X / Real.log X by field_simp, le_div_iff₀ hp]
  calc
    _ = ∑ _n ∈ T, Real.log X := by simp
    _ ≤ ∑ n ∈ T, vonMangoldt n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hi, hpr, _⟩ := mem_filter.mp (mem_filter.mp hn).1
      rw [vonMangoldt_apply_prime hpr]
      exact Real.log_le_log (by linarith) (by exact_mod_cast (mem_Ioc.mp hi).1.le)
    _ ≤ ∑ n ∈ A, vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := hsum

end OMA.R_Dickson_infinite_sexy_primes_R1_H3_R1
