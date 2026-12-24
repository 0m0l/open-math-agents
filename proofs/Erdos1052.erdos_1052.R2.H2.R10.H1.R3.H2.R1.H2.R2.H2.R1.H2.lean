import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R10.H1.R3.H2.R1.H2.R2.H2.R1.H2: each p with 3 dividing p+1 gives a factor 3 on the left; the right side is coprime to 3 apart from 1565001 = 3^4 * 139^2, so five such p would force 3^5 to divide 1565001
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1.H2 := by
  show ∀ (P : Finset ℕ) (x y : ℕ), (∀ p ∈ P, ¬ 3 ∣ p) → ¬ 3 ∣ y →
    x * (∏ p ∈ P, (p+1)) = y * 1565001 * (∏ p ∈ P, p) → (P.filter fun p => 3 ∣ p+1).card ≤ 4
  intro P x y hP hy heq
  by_contra hcon
  have h5 : 5 ≤ (P.filter fun p => 3 ∣ p+1).card := by omega
  have hA : 3 ^ (P.filter fun p => 3 ∣ p+1).card ∣ ∏ p ∈ P.filter (fun p => 3 ∣ p+1), (p+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have hB : (∏ p ∈ P.filter (fun p => 3 ∣ p+1), (p+1)) ∣ ∏ p ∈ P, (p+1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h243 : 3 ^ 5 ∣ y * 1565001 * (∏ p ∈ P, p) := by
    rw [← heq]
    exact Dvd.dvd.mul_left ((pow_dvd_pow 3 h5).trans (hA.trans hB)) x
  have hc1 : Nat.Coprime (3 ^ 5) y :=
    Nat.Coprime.pow_left 5 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hy)
  have hc2 : Nat.Coprime (3 ^ 5) (∏ p ∈ P, p) := by
    refine Nat.Coprime.pow_left 5 (Nat.Coprime.prod_right (s := fun p : ℕ => p) ?_)
    intro p hp
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (hP p hp)
  have h6 : 3 ^ 5 ∣ 1565001 := by
    have e : y * 1565001 * (∏ p ∈ P, p) = (y * (∏ p ∈ P, p)) * 1565001 := by ring
    rw [e] at h243
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_right hc1 hc2) h243
  exact absurd h6 (by decide)
