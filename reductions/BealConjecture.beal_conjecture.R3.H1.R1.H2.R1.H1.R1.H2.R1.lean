import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 4 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 8 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ A B C : ℤ, A + B = C → A ≠ 0 → B ≠ 0 → C ≠ 0 → IsCoprime A B →
    ∃ E : WeierstrassCurve ℤ,
      E.Δ = 16 * (A * B * C) ^ 2 ∧
      E.c₄ = 16 * (A ^ 2 + A * B + B ^ 2) ∧
      (∃ P0 PA PB : ((E.baseChange ℚ).toAffine).Point,
        P0 ≠ 0 ∧ PA ≠ 0 ∧ PB ≠ 0 ∧ P0 ≠ PA ∧ P0 ≠ PB ∧ PA ≠ PB ∧
        P0 + P0 = 0 ∧ PA + PA = 0 ∧ PB + PB = 0 ∧ P0 + PA = PB) ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 → ¬ (l : ℤ) ∣ A * B * C → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 → (l : ℤ) ∣ A * B * C →
        (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
  (∀ j r s v : ℕ, j.Prime → 5 ≤ j → 0 < r → 0 < s → 0 < v → Odd r → Odd s → Odd v →
    ∏ l ∈ (64 * (r ^ 2 * s ^ 2 * v) ^ (2 * j)).primeFactors.filter
      (fun l => ¬ j ∣ padicValNat l (64 * (r ^ 2 * s ^ 2 * v) ^ (2 * j))), l = 2)

def H2 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 4 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 8 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ j r s v : ℕ, j.Prime → Odd j → 5 ≤ j → 0 < r → r < s → 0 < v →
    Odd r → Odd s → Odd v → r.Coprime s → r.Coprime v → s.Coprime v →
    (r ^ 2) ^ j + (s ^ 2) ^ j = 2 * v ^ j →
    (∏ l ∈ (64 * (r ^ 2 * s ^ 2 * v) ^ (2 * j)).primeFactors.filter
      (fun l => ¬ j ∣ padicValNat l (64 * (r ^ 2 * s ^ 2 * v) ^ (2 * j))), l = 2) →
    ∀ E : WeierstrassCurve ℤ,
      E.Δ = 16 * (((r ^ 2 : ℤ) ^ j) * ((s ^ 2 : ℤ) ^ j) * (2 * (v : ℤ) ^ j)) ^ 2 →
      (∃ P0 PA PB : ((E.baseChange ℚ).toAffine).Point,
        P0 ≠ 0 ∧ PA ≠ 0 ∧ PB ≠ 0 ∧ P0 ≠ PA ∧ P0 ≠ PB ∧ PA ≠ PB ∧
        P0 + P0 = 0 ∧ PA + PA = 0 ∧ PB + PB = 0 ∧ P0 + PA = PB) →
      (∀ l : ℕ, l.Prime → l ≠ 2 → (l : ℤ) ∣ ((r ^ 2 : ℤ) ^ j) * ((s ^ 2 : ℤ) ^ j) * (2 * (v : ℤ) ^ j) →
        (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0) →
      False

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro ⟨hS2, hS4, hS8, hFrey, hSerre⟩ hMod j r s v hj hj_odd hj5 hr hrs hv hr_odd hs_odd hv_odd hrs_cop hrv hsv heq
  have hs0 : 0 < s := lt_trans hr hrs
  have hABC : ((r ^ 2 : ℤ) ^ j) + ((s ^ 2 : ℤ) ^ j) = 2 * (v : ℤ) ^ j := by exact_mod_cast heq
  have hA0 : ((r ^ 2 : ℤ) ^ j) ≠ 0 := by positivity
  have hB0 : ((s ^ 2 : ℤ) ^ j) ≠ 0 := by positivity
  have hC0 : (2 * (v : ℤ) ^ j) ≠ 0 := by positivity
  have hcop : IsCoprime ((r ^ 2 : ℤ) ^ j) ((s ^ 2 : ℤ) ^ j) := by
    rw [Int.isCoprime_iff_nat_coprime]
    have h1 : ((r ^ 2) ^ j).Coprime ((s ^ 2) ^ j) :=
      ((hrs_cop.pow_left 2).pow_right 2).pow_left j |>.pow_right j
    simpa using h1
  obtain ⟨E, hΔ, _, htor, _, hmult⟩ := hFrey _ _ _ hABC hA0 hB0 hC0 hcop
  have hcond := hSerre j r s v hj hj5 hr hs0 hv hr_odd hs_odd hv_odd
  exact hMod hS2 hS4 hS8 j r s v hj hj_odd hj5 hr hrs hv hr_odd hs_odd hv_odd hrs_cop hrv hsv heq hcond E hΔ htor hmult

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1
