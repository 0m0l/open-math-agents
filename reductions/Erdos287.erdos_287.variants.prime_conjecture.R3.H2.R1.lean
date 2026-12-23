import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R3
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# A divisor switch for fifth-root rough triples in Erdős 287
Credit: @joewandy

Sift the companion first, leaving the shifted number n unrestricted apart from
oddness. The four inputs concern the mass of this set, a scalar divisor sum,
its distribution in small moduli, and a signed correlation over cofactors.
None asks for a prime value of n. The last sum gets zero from every prime n.
-/

open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H2_R1

/-- Count the unshifted triples with multiplicity allowed. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let T := (Icc N (2*N)).filter fun n =>
      Odd n ∧ N < ((n+1)/2).minFac ^ 5 ∧ cardFactors ((n+1)/2) = 3
    (T.card : ℝ) ≤ 51/250 * ((N : ℝ) / Real.log N)

/-- Scalar density sum, with the argument of the logarithm a real quotient. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let D := ⌊(N : ℝ)^(49/100 : ℝ)⌋₊
    ∀ n ∈ Icc N (2*N),
      (∑ d ∈ (Icc 1 D).filter Odd,
        (moebius d : ℝ) * (Real.log ((n : ℝ) / d) / d.totient)) ≤ 133/100

/-- Mean absolute error for the log-weighted triple products in one reduced
class per odd modulus. The class of the companion is the inverse of two. -/
def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let T := (Icc N (2*N)).filter fun n =>
      Odd n ∧ N < ((n+1)/2).minFac ^ 5 ∧ cardFactors ((n+1)/2) = 3
    let D := ⌊(N : ℝ)^(49/100 : ℝ)⌋₊
    (∑ d ∈ (Icc 1 D).filter Odd,
      |(∑ n ∈ T, if d ∣ n then Real.log ((n : ℝ) / d) else 0) -
        ∑ n ∈ T, Real.log ((n : ℝ) / d) / d.totient|) ≤
      3/1000 * ((N : ℝ) / Real.log N)

/-- One-sided correlation on complementary cofactors. Only composite n
can contribute as soon as D is positive. -/
def H4 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let T := (Icc N (2*N)).filter fun n =>
      Odd n ∧ N < ((n+1)/2).minFac ^ 5 ∧ cardFactors ((n+1)/2) = 3
    let D := ⌊(N : ℝ)^(49/100 : ℝ)⌋₊
    (∑ k ∈ Icc 2 (2*N/(D+1)), Real.log k *
      ∑ n ∈ T, if k ∣ n ∧ D < n/k then (moebius (n/k) : ℝ) else 0) ≤
      1/8 * ((N : ℝ) / Real.log N)

/-- Split the convolution on factor pairs, then use the opposite projection
on the large-divisor part. The missing cofactor one has log weight zero. -/
lemma switch {n N : ℕ} (D : ℕ) (hn : 0 < n) (ht : n ≤ 2*N) (ho : Odd n) :
    vonMangoldt n =
      (∑ d ∈ (Icc 1 D).filter Odd,
        (moebius d : ℝ) * (if d ∣ n then Real.log ((n : ℝ) / d) else 0)) +
      ∑ k ∈ Icc 2 (2*N/(D+1)),
        Real.log k * (if k ∣ n ∧ D < n/k then (moebius (n/k) : ℝ) else 0) := by
  have short :
      (∑ d ∈ n.divisors, if d ≤ D then
        (moebius d : ℝ) * Real.log (n / d : ℕ) else 0) =
      ∑ d ∈ (Icc 1 D).filter Odd,
        (moebius d : ℝ) * (if d ∣ n then Real.log ((n : ℝ) / d) else 0) := by
    rw [← sum_filter]
    apply sum_subset_zero_on_sdiff
    · intro d hd
      obtain ⟨hd, hD⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hD⟩,
        ho.of_dvd_nat (Nat.mem_divisors.mp hd).1⟩
    · intro d hd
      obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hd
      have hnd : ¬ d ∣ n := fun h => hnot (mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨h, hn.ne'⟩, (mem_Icc.mp (mem_filter.mp hmem).1).2⟩)
      rw [if_neg hnd, mul_zero]
    · intro d hd
      have hd' := (mem_filter.mp hd).1
      have hdv := (Nat.mem_divisors.mp hd').1
      have hp := Nat.pos_of_mem_divisors hd'
      rw [if_pos hdv, Nat.cast_div hdv (by positivity : (d : ℝ) ≠ 0)]
  have long :
      (∑ k ∈ n.divisors, if ¬ n/k ≤ D then
        (moebius (n/k) : ℝ) * Real.log k else 0) =
      ∑ k ∈ Icc 2 (2*N/(D+1)),
        Real.log k * (if k ∣ n ∧ D < n/k then (moebius (n/k) : ℝ) else 0) := by
    rw [← sum_filter]
    let S := n.divisors.filter fun k => ¬ n/k ≤ D
    have cut : (∑ k ∈ S, (moebius (n/k) : ℝ) * Real.log k) =
        ∑ k ∈ S.filter (2 ≤ ·), (moebius (n/k) : ℝ) * Real.log k := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k hk hnot
      have hpos := Nat.pos_of_mem_divisors (mem_filter.mp hk).1
      have hlt : ¬ 2 ≤ k := fun h => hnot (mem_filter.mpr ⟨hk, h⟩)
      have : k = 1 := by omega
      simp [this]
    rw [cut]
    apply sum_subset_zero_on_sdiff
    · intro k hk
      obtain ⟨hk, hk2⟩ := mem_filter.mp hk
      obtain ⟨hdiv, hgt⟩ := mem_filter.mp hk
      refine mem_Icc.mpr ⟨hk2, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      calc
        k * (D+1) ≤ k * (n/k) := Nat.mul_le_mul_left k (by omega)
        _ = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hdiv).1
        _ ≤ 2*N := ht
    · intro k hk
      obtain ⟨hmem,hnot⟩ := mem_sdiff.mp hk
      have hk2 := (mem_Icc.mp hmem).1
      have hf : ¬ (k ∣ n ∧ D < n/k) := by
        rintro ⟨hdiv,hgt⟩
        exact hnot (mem_filter.mpr ⟨mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdiv,hn.ne'⟩, not_le.mpr hgt⟩, hk2⟩)
      rw [if_neg hf, mul_zero]
    · intro k hk
      obtain ⟨hd,hgt⟩ := mem_filter.mp (mem_filter.mp hk).1
      rw [if_pos (And.intro (Nat.mem_divisors.mp hd).1 (lt_of_not_ge hgt)), mul_comm]
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simp only [intCoe_apply, log_apply]
  rw [← sum_filter_add_sum_filter_not _ (fun a : ℕ × ℕ => a.1 ≤ D),
    sum_filter, sum_filter,
    Nat.sum_divisorsAntidiagonal (fun i j => if i ≤ D then
      (moebius i : ℝ) * Real.log j else 0),
    Nat.sum_divisorsAntidiagonal' (fun i j => if ¬ i ≤ D then
      (moebius i : ℝ) * Real.log j else 0), short, long]

/-- Pay once for the total absolute error. -/
lemma short_bound (T B : Finset ℕ) (c e : ℝ)
    (hmodel : ∀ n ∈ T, (∑ d ∈ B,
      (moebius d : ℝ) * (Real.log ((n : ℝ)/d) / d.totient)) ≤ c)
    (herr : (∑ d ∈ B, |(∑ n ∈ T, if d ∣ n then Real.log ((n : ℝ)/d) else 0) -
      ∑ n ∈ T, Real.log ((n : ℝ)/d) / d.totient|) ≤ e) :
    (∑ n ∈ T, ∑ d ∈ B, (moebius d : ℝ) *
      (if d ∣ n then Real.log ((n : ℝ)/d) else 0)) ≤ T.card * c + e := by
  let f := fun (d n : ℕ) => if d ∣ n then Real.log ((n : ℝ)/d) else 0
  let g := fun (d n : ℕ) => Real.log ((n : ℝ)/d) / d.totient
  have mass : (∑ n ∈ T, ∑ d ∈ B, (moebius d : ℝ) * g d n) ≤ T.card * c := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hmodel
  calc
    _ = ∑ d ∈ B, (moebius d : ℝ) * ∑ n ∈ T, f d n := by
      rw [sum_comm]
      simp only [mul_sum, f]
    _ ≤ ∑ d ∈ B, ((moebius d : ℝ) * (∑ n ∈ T, g d n) +
        |(∑ n ∈ T, f d n) - ∑ n ∈ T, g d n|) := by
      apply sum_le_sum
      intro d _
      have hμ : |(moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (abs_moebius_le_one (n := d))
      rw [add_comm, ← sub_le_iff_le_add, ← mul_sub]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hμ)
    _ ≤ T.card * c + e := by
      rw [sum_add_distrib]
      simp only [mul_sum] at mass ⊢
      rw [sum_comm] at mass
      exact add_le_add mass herr

/-- Positivity of prime powers handles powers of exponent at least two for free. -/
lemma count_bound (N : ℕ) (T : Finset ℕ) (hN : 3 ≤ N)
    (ht : ∀ n ∈ T, N ≤ n) :
    ((T.filter Nat.Prime).card : ℝ) * Real.log N ≤ ∑ n ∈ T, vonMangoldt n := by
  calc
    _ = ∑ _n ∈ T.filter Nat.Prime, Real.log N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ T.filter Nat.Prime, vonMangoldt n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      rw [vonMangoldt_apply_prime hp]
      exact Real.log_le_log (by positivity) (by exact_mod_cast ht n hn)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => vonMangoldt_nonneg)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H2 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H2
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (3 : ℕ)] with N hT hM hE hR hN
  let T := (Icc N (2*N)).filter fun n =>
    Odd n ∧ N < ((n+1)/2).minFac ^ 5 ∧ cardFactors ((n+1)/2) = 3
  let D := ⌊(N : ℝ)^(49/100 : ℝ)⌋₊
  let B := (Icc 1 D).filter Odd
  let K := Icc 2 (2*N/(D+1))
  let X := (N : ℝ) / Real.log N
  let G := (((Icc N (2*N)).filter Nat.Prime).filter
    fun n => N < ((n+1)/2).minFac ^ 5).filter fun n => cardFactors ((n+1)/2) = 3
  change (G.card : ℝ) ≤ 2/5 * ((N : ℝ) / Real.log N ^ 2)
  have eq : G = T.filter Nat.Prime := by
    ext n
    simp only [G, T, mem_filter]
    constructor
    · rintro ⟨⟨⟨hi, hp⟩, hr⟩, ht⟩
      have h := (mem_Icc.mp hi).1
      exact ⟨⟨hi, hp.odd_of_ne_two (by omega), hr, ht⟩, hp⟩
    · rintro ⟨⟨hi, _, hr, ht⟩, hp⟩
      exact ⟨⟨⟨hi, hp⟩, hr⟩, ht⟩
  have loc : ∀ n ∈ T, n ∈ Icc N (2*N) := fun n hn => (mem_filter.mp hn).1
  have short := short_bound T B (133/100) (3/1000 * X)
    (fun n hn => hM n (loc n hn)) hE
  change (T.card : ℝ) ≤ 51/250 * X at hT
  change (∑ k ∈ K, Real.log k *
      ∑ n ∈ T, if k ∣ n ∧ D < n/k then (moebius (n/k) : ℝ) else 0) ≤ 1/8 * X at hR
  have hp : 0 < Real.log N :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hx : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) hp.le
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ ∑ n ∈ T, vonMangoldt n := by
      rw [eq]
      exact count_bound N T hN fun n hn => (mem_Icc.mp (loc n hn)).1
    _ = (∑ n ∈ T, ∑ d ∈ B, (moebius d : ℝ) *
        (if d ∣ n then Real.log ((n : ℝ)/d) else 0)) +
        ∑ k ∈ K, Real.log k *
          ∑ n ∈ T, if k ∣ n ∧ D < n/k then (moebius (n/k) : ℝ) else 0 := by
      simp only [mul_sum]
      rw [sum_comm (s := K), ← sum_add_distrib]
      apply sum_congr rfl
      intro n hn
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp (loc n hn)
      exact switch D (by omega) hhi (mem_filter.mp hn).2.1
    _ ≤ (T.card : ℝ) * (133/100) + 3/1000 * X + 1/8 * X := add_le_add short hR
    _ ≤ 2/5 * X := by linarith only [hT, hx]
    _ = 2/5 * ((N : ℝ) / Real.log N ^ 2) * Real.log N := by
      unfold X
      field_simp

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H2_R1
