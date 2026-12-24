import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ A B C : ℤ, A + B = C → IsCoprime A B → (4 : ℤ) ∣ A + 1 → (32 : ℤ) ∣ B →
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = (A * B * C) ^ 2 ∧
      E.c₄ = A ^ 2 + A * B + B ^ 2 ∧
      IsCoprime (E.c₄ ^ 3) E.Δ ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ A * B * C → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ A * B * C →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0))) ∧
  (∀ j r0 s v : ℕ, j.Prime → 7 ≤ j → 0 < r0 → 0 < s → 0 < v → Odd s → Odd v →
    ∏ l ∈ (((s ^ 2) ^ j * (2 ^ (2 * j - 6) * (r0 ^ 2) ^ j) * v ^ j) ^ 2 / 2 ^ 8).primeFactors.filter
      (fun l => ¬ j ∣ padicValNat l (((s ^ 2) ^ j * (2 ^ (2 * j - 6) * (r0 ^ 2) ^ j) * v ^ j) ^ 2 / 2 ^ 8)), l = 2)

def H2 : Prop :=
  ∀ r0 s v : ℕ, 0 < r0 → 0 < s → 0 < v → Odd s → Odd v →
    (2 * r0).Coprime s → s.Coprime v → r0.Coprime v →
    (s ^ 2) ^ 5 + 16 * (r0 ^ 2) ^ 5 ≠ v ^ 5

def H3 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ j r0 s v : ℕ, j.Prime → 7 ≤ j → 0 < r0 → 0 < s → 0 < v → Odd s → Odd v →
    (2 * r0).Coprime s → s.Coprime v → r0.Coprime v →
    (s ^ 2) ^ j + 2 ^ (2 * j - 6) * (r0 ^ 2) ^ j = v ^ j →
    (∏ l ∈ (((s ^ 2) ^ j * (2 ^ (2 * j - 6) * (r0 ^ 2) ^ j) * v ^ j) ^ 2 / 2 ^ 8).primeFactors.filter
      (fun l => ¬ j ∣ padicValNat l (((s ^ 2) ^ j * (2 ^ (2 * j - 6) * (r0 ^ 2) ^ j) * v ^ j) ^ 2 / 2 ^ 8)), l = 2) →
    ∀ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((-(s ^ 2 : ℤ) ^ j) * (-(2 ^ (2 * j - 6) * (r0 ^ 2 : ℤ) ^ j)) * (-(v : ℤ) ^ j)) ^ 2 →
      IsCoprime (E.c₄ ^ 3) E.Δ →
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (-(s ^ 2 : ℤ) ^ j) * (-(2 ^ (2 * j - 6) * (r0 ^ 2 : ℤ) ^ j)) * (-(v : ℤ) ^ j) →
          (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (-(s ^ 2 : ℤ) ^ j) * (-(2 ^ (2 * j - 6) * (r0 ^ 2 : ℤ) ^ j)) * (-(v : ℤ) ^ j) →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      False

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro ⟨hS2, hFrey, hSerre⟩ h5 hMod j r0 s v hj hj_odd hj5 hr0 hs hv hs_odd hv_odd h2rs hsv hr0v heq
  by_cases hj5eq : j = 5
  · subst hj5eq
    exact h5 r0 s v hr0 hs hv hs_odd hv_odd h2rs hsv hr0v (by simpa using heq)
  · have hj7 : 7 ≤ j := by
      have : j ≠ 6 := fun h => by subst h; norm_num at hj
      omega
    set A : ℤ := -((s ^ 2 : ℤ) ^ j)
    set B : ℤ := -((2 : ℤ) ^ (2 * j - 6) * (r0 ^ 2 : ℤ) ^ j)
    set C : ℤ := -((v : ℤ) ^ j)
    have hABC : A + B = C := by
      have hZ : (s ^ 2 : ℤ) ^ j + (2 : ℤ) ^ (2 * j - 6) * (r0 ^ 2 : ℤ) ^ j = (v : ℤ) ^ j := by
        exact_mod_cast heq
      simp only [A, B, C]; linarith
    have hcop_nat : ((s ^ 2) ^ j).Coprime (2 ^ (2 * j - 6) * (r0 ^ 2) ^ j) := by
      have h2s : (2 : ℕ).Coprime s := (Nat.coprime_mul_iff_left.mp h2rs).1
      have hrs : r0.Coprime s := (Nat.coprime_mul_iff_left.mp h2rs).2
      exact (((h2s.symm.pow_right (2 * j - 6)).mul_right ((hrs.symm.pow_right 2).pow_right j)).pow_left 2).pow_left j
    have hcop : IsCoprime A B := by
      have h1 : IsCoprime (((s ^ 2) ^ j : ℕ) : ℤ) (((2 ^ (2 * j - 6) * (r0 ^ 2) ^ j : ℕ) : ℤ)) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hcop_nat)
      push_cast at h1
      exact h1.neg_left.neg_right
    have hA4 : (4 : ℤ) ∣ A + 1 := by
      change ((4 : ℕ) : ℤ) ∣ A + 1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      obtain ⟨k, hk⟩ := hs_odd
      have hs2 : ((s : ZMod 4) ^ 2) = 1 := by
        have hsz : (s : ZMod 4) = 2 * (k : ZMod 4) + 1 := by rw [hk]; push_cast; rfl
        have h4 : (4 : ZMod 4) = 0 := rfl
        rw [hsz]
        calc (2 * (k : ZMod 4) + 1) ^ 2 = 4 * ((k : ZMod 4) ^ 2 + k) + 1 := by ring
          _ = 1 := by rw [h4, zero_mul, zero_add]
      simp only [A, Int.cast_add, Int.cast_neg, Int.cast_pow, Int.cast_natCast, Int.cast_one]
      rw [hs2, one_pow]
      norm_num
    have hB32 : (32 : ℤ) ∣ B := by
      have h5le : 5 ≤ 2 * j - 6 := by omega
      have h32 : (32 : ℤ) ∣ (2 : ℤ) ^ (2 * j - 6) := by
        have h1 : (2 : ℤ) ^ 5 ∣ (2 : ℤ) ^ (2 * j - 6) := pow_dvd_pow 2 h5le
        simpa using h1
      exact dvd_neg.mpr (dvd_mul_of_dvd_left h32 _)
    obtain ⟨E, hΔ, _, hcopj, hsemi⟩ := hFrey A B C hABC hcop hA4 hB32
    have hcond := hSerre j r0 s v hj hj7 hr0 hs hv hs_odd hv_odd
    exact hMod hS2 j r0 s v hj hj7 hr0 hs hv hs_odd hv_odd h2rs hsv hr0v heq hcond E hΔ hcopj hsemi

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H1_R1
