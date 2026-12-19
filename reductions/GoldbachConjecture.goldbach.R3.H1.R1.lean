import OMAReductions.R_GoldbachConjecture_goldbach_R3
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Reduction GoldbachConjecture.goldbach.R3.H1.R1 of step GoldbachConjecture.goldbach.R3.H1
-- Credit: @AB6162

/-!
# `R3.H1` from the two short/long divisor bounds of R2

This proves that the quantitative Goldbach bound `R3.H1`
(`T(n) > 3n/10` for every even `n > 50000`) follows from the two open
R2 bounds `R2.H2` and `R2.H3`:

* `H1`: `S_D(n) > 4n/5` (`R2.H2`);
* `H2`: `T_D(n) <= n/2` (`R2.H3`).

The proof copies the exact divisor-cutoff identity of R2,
`R(n) = S_D(n) - T_D(n)`, where `R(n)` is the weighted prime count.
Then `R(n) > 3n/10`, and every term of `R(n)` is a term of the R3 sum
`T(n) = sum_{x<n} Lambda(x) Lambda(n-x)`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3_H1_R1

open Finset ArithmeticFunction

/-- Weighted prime count used by the R2 divisor-cutoff identity. -/
private noncomputable def R (n : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
    Real.log (x : ℝ) * ArithmeticFunction.vonMangoldt (n - x)

/-- Short-divisor sum `S_D(n)`. -/
private noncomputable def S (n D : ℕ) : ℝ :=
  -(∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
    (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
        Real.log (x : ℝ))

private lemma coprime_sub_of_coprime {x n : ℕ} (hx : x ≤ n) (hcop : Nat.Coprime x n) :
    Nat.Coprime (n - x) n := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have h1 : Nat.gcd (n - x) n ∣ x := by
    have hd1 : Nat.gcd (n - x) n ∣ n - x := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (n - x) n ∣ n := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (n - x) n ∣ n - (n - x) := Nat.dvd_sub hd2 hd1
    rwa [Nat.sub_sub_self hx] at hd3
  have h2 : Nat.gcd (n - x) n ∣ Nat.gcd x n := Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
  rw [hcop] at h2
  exact Nat.dvd_one.mp h2

private lemma vonMangoldt_divisor_split {m D : ℕ} :
    ArithmeticFunction.vonMangoldt m =
      -(∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) -
      (∑ d ∈ m.divisors.filter (fun d => D < d), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) := by
  have h := @ArithmeticFunction.sum_moebius_mul_log_eq m
  have hsplit : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) =
      (∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) +
      (∑ d ∈ m.divisors.filter (fun d => D < d), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) := by
    have hs := Finset.sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ D)
      (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ))
    have hnot : m.divisors.filter (fun d => ¬d ≤ D) = m.divisors.filter (fun d => D < d) := by
      ext d; simp [not_le]
    rw [hnot] at hs
    exact hs.symm
  have h' : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) =
      -ArithmeticFunction.vonMangoldt m := by
    simpa [ArithmeticFunction.log_apply] using h
  linarith

private lemma divisor_cutoff_identity (n D : ℕ) (hn : 4 ≤ n) :
    ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
        Real.log (x : ℝ) * ArithmeticFunction.vonMangoldt (n - x) =
      -(∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ)) -
      ∑ k ∈ (Finset.Icc 1 ((n - 1) / (D + 1))).filter (fun k => Nat.Coprime k n),
        ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
            (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧ x + k * D < n),
          Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
            Real.log (((n - x) / k : ℕ) : ℝ) := by
  have hpt :
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
        Real.log (x : ℝ) * ArithmeticFunction.vonMangoldt (n - x) =
      -(∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
        ∑ d ∈ (n - x).divisors.filter (fun d => d ≤ D),
          Real.log (x : ℝ) * ((ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ))) -
      (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
        ∑ d ∈ (n - x).divisors.filter (fun d => D < d),
          Real.log (x : ℝ) * ((ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    rw [vonMangoldt_divisor_split (D := D), mul_sub, mul_neg, Finset.mul_sum, Finset.mul_sum]
  rw [hpt]
  congr 1
  · congr 1
    have hshort :
        ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
          ∑ d ∈ (n - x).divisors.filter (fun d => d ≤ D),
            Real.log (x : ℝ) * ((ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) =
        ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
            if d ∣ (n - x) then
              (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) * Real.log (x : ℝ)
            else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      have hpos : 0 < n - x := by omega
      have hcop : Nat.Coprime (n - x) n := coprime_sub_of_coprime (by omega) hx.2.2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun d _ => by ring
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hdle⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
        exact ⟨⟨⟨hdpos, hdle⟩, hcop.coprime_dvd_left hdvd⟩, hdvd⟩
      · rintro ⟨⟨⟨_, hdle⟩, _⟩, hdvd⟩
        exact ⟨⟨hdvd, Nat.ne_of_gt hpos⟩, hdle⟩
    rw [hshort, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun x _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    tauto
  · have hlong :
        ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
          ∑ d ∈ (n - x).divisors.filter (fun d => D < d),
            Real.log (x : ℝ) * ((ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) =
        ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
          ∑ k ∈ (Finset.Icc 1 ((n - 1) / (D + 1))).filter (fun k => Nat.Coprime k n),
            if k ∣ (n - x) ∧ x + k * D < n then
              Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
                Real.log (((n - x) / k : ℕ) : ℝ)
            else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      have hpos : 0 < n - x := by omega
      have hcop : Nat.Coprime (n - x) n := coprime_sub_of_coprime (by omega) hx.2.2
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => (n - x) / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
        obtain ⟨⟨hdvd, _⟩, hdgt⟩ := hd
        have hdpos : 0 < d := by omega
        have hk_mul : (n - x) / d * d = n - x := Nat.div_mul_cancel hdvd
        have hk_dvd : (n - x) / d ∣ n - x := ⟨d, hk_mul.symm⟩
        have hk_pos : 1 ≤ (n - x) / d := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hdpos
        have hk_le : (n - x) / d ≤ (n - 1) / (D + 1) := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 1)]
          have h1 : (n - x) / d * (D + 1) ≤ (n - x) / d * d :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hdgt)
          omega
        have hk_lt : x + (n - x) / d * D < n := by
          have h1 : (n - x) / d * D < (n - x) / d * d :=
            Nat.mul_lt_mul_of_pos_left hdgt (by omega)
          omega
        exact ⟨⟨⟨hk_pos, hk_le⟩, hcop.coprime_dvd_left hk_dvd⟩, hk_dvd, hk_lt⟩
      · intro d1 hd1 d2 hd2 heq
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
        have h1 : (n - x) / d1 * d1 = n - x := Nat.div_mul_cancel hd1.1.1
        have h2 : (n - x) / d2 * d2 = n - x := Nat.div_mul_cancel hd2.1.1
        rw [heq] at h1
        have hkpos : 0 < (n - x) / d2 :=
          Nat.div_pos (Nat.le_of_dvd hpos hd2.1.1) (Nat.pos_of_dvd_of_pos hd2.1.1 hpos)
        exact Nat.eq_of_mul_eq_mul_left hkpos (h1.trans h2.symm)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hk ⊢
        obtain ⟨⟨⟨hkpos, _⟩, _⟩, hkdvd, hklt⟩ := hk
        refine ⟨(n - x) / k, ?_, ?_⟩
        · have hd_mul : k * ((n - x) / k) = n - x := Nat.mul_div_cancel' hkdvd
          have hd_dvd : (n - x) / k ∣ n - x := ⟨k, by rw [mul_comm, hd_mul]⟩
          have hd_gt : D < (n - x) / k := by
            by_contra hle
            push Not at hle
            have h1 : k * ((n - x) / k) ≤ k * D := Nat.mul_le_mul_left k hle
            omega
          exact ⟨⟨hd_dvd, Nat.ne_of_gt hpos⟩, hd_gt⟩
        · exact Nat.div_div_self hkdvd (Nat.ne_of_gt hpos)
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        have hdd : (n - x) / ((n - x) / d) = d := Nat.div_div_self hd.1.1 (Nat.ne_of_gt hpos)
        rw [hdd]
        ring
    rw [hlong, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun x _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    tauto


def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    (4 : ℝ) / 5 * n <
      -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    ∑ k ∈ (Finset.Icc 1 ((n - 1) / (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1))).filter
        (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧
            x + k * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n),
        Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
          Real.log (((n - x) / k : ℕ) : ℝ) ≤
      (1 : ℝ) / 2 * n

/-- `H2` is exactly the lower bound `R(n) >= S_D(n) - n/2`. -/
lemma h2_iff :
    H2 ↔ ∀ n : ℕ, 50000 < n → Even n →
      S n (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) - (1 : ℝ) / 2 * n ≤ R n := by
  constructor
  · intro h n hn he
    have hid := divisor_cutoff_identity
      n (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) (by omega)
    have h3 := h n hn he
    unfold R S
    linarith
  · intro h n hn he
    have hid := divisor_cutoff_identity
      n (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) (by omega)
    have h3 := h n hn he
    unfold R S at h3
    linarith

/-- `H1` and `H2` force `R(n) > 3n/10`. -/
private lemma R_lower (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, 50000 < n → Even n → (3 : ℝ) / 10 * n < R n := by
  intro n hn he
  have a := h1 n hn he
  have b := (h2_iff.mp h2) n hn he
  unfold S at b
  linarith

/-- Every term of `R(n)` is a term of the R3 sum `T(n)`. -/
private lemma R_le_T (n : ℕ) (hn : 2 < n) :
    R n ≤ ∑ x ∈ Finset.Icc 1 (n - 1),
      ArithmeticFunction.vonMangoldt x * ArithmeticFunction.vonMangoldt (n - x) := by
  unfold R
  have hsub : (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n) ⊆
      Finset.Icc 1 (n - 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    omega
  have hnonneg : ∀ x ∈ Finset.Icc 1 (n - 1),
      x ∉ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n) →
      0 ≤ ArithmeticFunction.vonMangoldt x * ArithmeticFunction.vonMangoldt (n - x) := by
    intro x hx hxnot
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hcongr :
      (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
          Real.log (x : ℝ) * ArithmeticFunction.vonMangoldt (n - x)) =
      (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
          ArithmeticFunction.vonMangoldt x * ArithmeticFunction.vonMangoldt (n - x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    rw [ArithmeticFunction.vonMangoldt_apply_prime hx.2.1]
  rw [hcongr]
  exact hsum

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R3.H1 := by
  intro h1 h2 n hn he
  have hR := R_lower h1 h2 n hn he
  have hT := R_le_T n (by omega)
  change (3 : ℝ) / 10 * n <
    ∑ x ∈ Finset.Icc 1 (n - 1),
      ArithmeticFunction.vonMangoldt x * ArithmeticFunction.vonMangoldt (n - x)
  linarith

end OMA.R_GoldbachConjecture_goldbach_R3_H1_R1
