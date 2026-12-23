import OMAReductions.R_GoldbachConjecture_goldbach_R2

/-!
# A common truncated singular-series model for the Goldbach tail

The short divisor sum and reflected von Mangoldt correlation must be
compared at the same integer and at the same actual floor-sqrt cutoff.
The model here is the finite sum of -mu(d) log(d) n / phi(d).
The first analytic input is only prime counts in residue classes, with
absolute summed error. The second is a lower bound on the genuinely
binary prime correlation relative to this same model. No separate
budget per range of divisors is imposed.

The finite range is within the computational certificates reported by
@drkang7, note #909748, and the worst known stress input n=58354 was
checked in Lean by @yxydw98 (note #915904). The reduction itself does
not rely on any unverified computational output.
-/

-- Credit: @chenran818
namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R2

open Finset ArithmeticFunction

private theorem signed_model_error {s : Finset ℕ} (w a b : ℕ → ℝ) :
    -(∑ d ∈ s, w d * a d) ≤
      -(∑ d ∈ s, w d * b d) + ∑ d ∈ s, |w d| * |a d-b d| := by
  have hs : ∑ d ∈ s, -(w d * (a d-b d)) ≤
      ∑ d ∈ s, |w d| * |a d-b d| := by
    apply Finset.sum_le_sum
    intro d _
    rw [← abs_mul]
    exact neg_le_abs _
  simp_rw [mul_sub, neg_sub] at hs
  rw [Finset.sum_sub_distrib] at hs
  linarith

/-- Finite initial range, preserving the signed sum exactly. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → Even n → n ≤ 1000000 →
    ∑ k ∈ (Finset.Icc 1 ((n - 1) / (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1))).filter
        (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧
            x + k * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n),
        Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
          Real.log (((n - x) / k : ℕ) : ℝ) ≤
      (1 : ℝ) / 2 * n

/-- Explicit progression error at the available Bombieri–Vinogradov cutoff.
The prime count excludes divisors of n and includes only x≤n-2. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
      |(ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)| *
        |(∑ x ∈ (Finset.Icc 1 (n-2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n-x)), Real.log (x : ℝ)) -
            (n : ℝ) / (d.totient : ℝ)| ≤ (1 : ℝ)/10 * n

/-- Lower bound on the reflected von Mangoldt correlation; the reference
mass is precisely the finite arithmetic model of H2, not a separate upper
bound on a limiting singular series. -/
def H3 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n));
    -(∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
        ((n : ℝ) / (d.totient : ℝ))) - (2 : ℝ)/5 * n ≤
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
        Real.log (x : ℝ) * ArithmeticFunction.vonMangoldt (n - x)

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2.H3 := by
  intro hfin herr hcorr n hn he
  by_cases hsmall : n ≤ 1000000
  · exact hfin n hn he hsmall
  have hnlarge : 1000000 < n := lt_of_not_ge hsmall
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let s := (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n)
  let w (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
  let a (d : ℕ) := ∑ x ∈ (Finset.Icc 1 (n-2)).filter
      (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n-x)), Real.log (x : ℝ)
  let b (d : ℕ) := (n : ℝ) / (d.totient : ℝ)
  have hE : ∑ d ∈ s, |w d| * |a d - b d| ≤ (1 : ℝ)/10 * n :=
    herr n hnlarge he
  have hC : -(∑ d ∈ s, w d * b d) - (2 : ℝ)/5 * n ≤
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
        Real.log (x : ℝ) * ArithmeticFunction.vonMangoldt (n - x) :=
    hcorr n hnlarge he
  have hS := signed_model_error (s := s) w a b
  have hi := OMA.R_GoldbachConjecture_goldbach_R2.divisor_cutoff_identity n D (by omega)
  change _ = -(∑ d ∈ s, w d * a d) - _ at hi
  change ∑ k ∈ (Finset.Icc 1 ((n - 1) / (D + 1))).filter (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧ x + k * D < n),
        Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
          Real.log (((n - x) / k : ℕ) : ℝ) ≤ (1 : ℝ) / 2 * n
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R2
