import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1

open Filter
open scoped Topology
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1

-- Mordell-Weil: E(K) is a finitely generated Z-module for every elliptic curve over a number field.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.Finite ℤ E.Point

-- The continuation is identically zero near s = 1, or its order is at most the Mordell-Weil rank plus one.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ⊤ ∨
      ∃ m : ℤ, meromorphicOrderAt L 1 = m ∧ m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

lemma eventually_of_top (D : ℕ → ℕ) {f : ℂ → ℂ} (hf : meromorphicOrderAt f 1 = ⊤) :
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∀ᶠ n in atTop, (3 / 8 : ℝ) * (D n : ℝ) * ‖f (z n)‖ ≤ (D (n + 1) : ℝ) * ‖f (z (n + 1))‖ := by
  intro z
  have hz : ∀ᶠ n in atTop, f (z n) = 0 :=
    dyadic_sample_tendsto.eventually (meromorphicOrderAt_eq_top_iff.mp hf)
  have hz1 : ∀ᶠ n in atTop, f (z (n + 1)) = 0 := (tendsto_add_atTop_nat 1).eventually hz
  filter_upwards [hz, hz1] with n hn hnext
  simp [hn, hnext]

lemma eventually_of_order {A : Type*} [AddCommGroup A] (hA : Module.Finite ℤ A)
    {f : ℂ → ℂ} (hf : MeromorphicAt f 1) {m : ℤ} (hm : meromorphicOrderAt f 1 = m)
    (hmr : m ≤ (Module.finrank ℤ A : ℤ) + 1) :
    let D (n : ℕ) := Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∀ᶠ n in atTop, (3 / 8 : ℝ) * (D n : ℝ) * ‖f (z n)‖ ≤ (D (n + 1) : ℝ) * ‖f (z (n + 1))‖ := by
  intro D z
  let r := Module.finrank ℤ A
  have hD : ∀ᶠ n in atTop, 0 < D n ∧ D (n + 1) = 2 ^ r * D n :=
    @eventual_dyadic_quot_growth A _ hA
  have hlim : Tendsto (fun n ↦ (2 : ℝ) ^ r * (‖f (z (n + 1))‖ / ‖f (z n)‖))
      atTop (𝓝 ((2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ m)) :=
    (tendsto_dyadic_ratio hf hm).const_mul _
  have hpow : (2 : ℝ) ^ ((r : ℤ) - m) = (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ m := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, inv_zpow]
  have hslack : (-1 : ℤ) ≤ (r : ℤ) - m := by omega
  have hgt : (3 / 8 : ℝ) < (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ m := by
    rw [← hpow]
    calc
      (3 / 8 : ℝ) < (2 : ℝ) ^ (-1 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((r : ℤ) - m) := zpow_le_zpow_right₀ (by norm_num) hslack
  have hb := hlim.eventually (lt_mem_nhds hgt)
  filter_upwards [hD, hb] with n hDn hbn
  by_cases hz : ‖f (z n)‖ = 0
  · rw [hz, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  · have hp : 0 < ‖f (z n)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hmul : (3 / 8 : ℝ) * ‖f (z n)‖ ≤ (2 : ℝ) ^ r * ‖f (z (n + 1))‖ := by
      have hdiv : (3 / 8 : ℝ) ≤ (2 : ℝ) ^ r * ‖f (z (n + 1))‖ / ‖f (z n)‖ := by
        calc
          (3 / 8 : ℝ) ≤ (2 : ℝ) ^ r * (‖f (z (n + 1))‖ / ‖f (z n)‖) := hbn.le
          _ = (2 : ℝ) ^ r * ‖f (z (n + 1))‖ / ‖f (z n)‖ := by rw [mul_div_assoc]
      exact (le_div_iff₀ hp).mp hdiv
    calc
      (3 / 8 : ℝ) * (D n : ℝ) * ‖f (z n)‖ = (D n : ℝ) * ((3 / 8 : ℝ) * ‖f (z n)‖) := by ring
      _ ≤ (D n : ℝ) * ((2 : ℝ) ^ r * ‖f (z (n + 1))‖) :=
        mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = (D (n + 1) : ℝ) * ‖f (z (n + 1))‖ := by
        rw [hDn.2, Nat.cast_mul, Nat.cast_pow]
        ring

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1.H2 := by
  intro hFin hOrd K _ _ _ E _ L hL
  rcases hOrd K E L hL with htop | ⟨m, hm, hmr⟩
  · simpa using
      (eventually_of_top
        (fun n ↦ Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range))
        htop).frequently
  · simpa using
      (eventually_of_order (A := E.Point) (hFin K E) (hf := hL.1 1) hm hmr).frequently

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1
