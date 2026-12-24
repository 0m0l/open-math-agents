import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Decompose the long signed divisor sum at a power of the endpoint. -/

open Filter
open scoped BigOperators Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R2

noncomputable section

private def band (N : ℕ) :=
  ((Finset.Icc 1 N).filter Nat.Prime).filter
    (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1))

private def piece (N : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ q ∈ band N, Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter P,
    (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d

/-- The signed contribution between the logarithmic and polynomial cutoffs. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, -(N : ℝ) / 100 ≤ ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
      (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
    Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
      (fun d : ℕ => Real.log N ^ 2 < (d : ℝ) ∧ (d : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ)), (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d

/-- The complementary signed sum over divisors above the polynomial cutoff. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, -(32 : ℝ) * N / 100 ≤ ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
      (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
    Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
      (fun d : ℕ => (N : ℝ) ^ (9 / 20 : ℝ) < (d : ℝ)), (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d

theorem cutoff :
    ∀ᶠ N : ℕ in atTop, Real.log N ^ 2 ≤ (N : ℝ) ^ (9 / 20 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2
    (show (0 : ℝ) < 9 / 20 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (show (0 : ℝ) < 1 by norm_num)] with N hN
  change ‖(Real.log (N : ℝ)) ^ (2 : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (9 / 20 : ℝ)‖ at hN
  simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hN

set_option maxHeartbeats 1600000 in
theorem partition (N : ℕ) (a b : ℝ) (hab : a ≤ b) :
    piece N (fun d => a < (d : ℝ) ∧ (d : ℝ) ≤ b) +
      piece N (fun d => b < (d : ℝ)) = piece N (fun d => a < (d : ℝ)) := by
  unfold piece
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_add]
  congr 1
  let S : Finset ℕ := (2 * q - 1).divisors
  let lo := S.filter (fun d : ℕ => a < (d : ℝ))
  have hm : S.filter (fun d : ℕ => a < (d : ℝ) ∧ (d : ℝ) ≤ b) =
      lo.filter (fun d : ℕ => (d : ℝ) ≤ b) := by
    ext d
    simp [lo, and_assoc]
  have hl : S.filter (fun d : ℕ => b < (d : ℝ)) =
      lo.filter (fun d : ℕ => ¬ (d : ℝ) ≤ b) := by
    ext d
    simp only [lo, Finset.mem_filter, not_le]
    exact ⟨fun h => ⟨⟨h.1, hab.trans_lt h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [show (2 * q - 1).divisors = S from rfl, hm, hl]
  exact Finset.sum_filter_add_sum_filter_not lo (fun d : ℕ => (d : ℝ) ≤ b)
    (fun d : ℕ => (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.H3 := by
  intro h₁ h₂
  filter_upwards [h₁, h₂, cutoff] with N hM hL hN
  change -(N : ℝ) / 3 ≤ piece N (fun d => Real.log N ^ 2 < (d : ℝ))
  rw [← partition N _ _ hN]
  change -(N : ℝ) / 100 ≤ piece N (fun d : ℕ => Real.log N ^ 2 < (d : ℝ) ∧ (d : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ)) at hM
  change -(32 : ℝ) * N / 100 ≤ piece N (fun d : ℕ => (N : ℝ) ^ (9 / 20 : ℝ) < (d : ℝ)) at hL
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  linarith only [hM, hL, hn]

end
end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R2
