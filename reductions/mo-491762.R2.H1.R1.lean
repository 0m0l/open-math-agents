import OMAReductions.R_mo_491762_R2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Analytic interior of Sun's conjecture. H1 bounds the integrated positive deficit
of the Gaussian main term on the core. H2 transfers this estimate to the full
Fourier integral, accounting for the exterior. H3 recovers coefficient signs
from that integral at the saddle point. The repeated local definitions keep
each step self-contained.
-/
namespace OMA.R_mo_491762_R2_H1_R1
open Real Complex MeasureTheory OMA.S_mo_491762

def H1 : Prop :=
  ∀ (p : ℝ) (T : ℕ), 0 < p → p < 1 → 1 < T →
  2975/100 ≤ ((T : ℝ) - 1) * (p * (1 - p)) →
  let A := ℝ × ℝ × ℝ
  let q := 1 - p
  let h (a b c : ℝ) : ℂ :=
    ((q : ℂ) * Complex.exp (-(p * (a : ℂ) * I)) + p * (c : ℂ) * Complex.exp (q * (a : ℂ) * I)) ^ 2 -
    4 * (p : ℂ) * q * c * Complex.exp (((q - p : ℝ) : ℂ) * a * I) * ↑(Real.sin (b / 2) ^ 2)
  let g (t : ℝ) (u : A) :=
    let c := Real.sqrt (Real.cos (u.1 / 2))
    h (t / 2 + u.1 / 4) u.2.1 c * h (t / 2 - u.1 / 4) u.2.2 c
  let K (t : ℝ) (u v : A) :=
    (g t u ^ (T - 1) * g t v ^ (T - 1) * (g t u - g t v) ^ 2).re
  let n := (T : ℝ) - 1
  let Q (u : A) := p * (3 - p) / 8 * u.1 ^ 2 + p * q * (u.2.1 ^ 2 + u.2.2 ^ 2)
  let F (t : ℝ) (u : A) := p * q / 2 * t ^ 2 + Q u
  let B (t : ℝ) (u : A) :=
    |t| ≤ 1 ∧ |u.1| ≤ 7/5 ∧ |u.2.1| ≤ 9/10 ∧ |u.2.2| ≤ 9/10
  let C (t : ℝ) (u v : A) := B t u ∧ B t v ∧ n * (F t u + F t v) < 28
  let L (t : ℝ) (u v : A) : ℝ :=
    @ite ℝ (C t u v) (Classical.propDecidable _) (
      max ((Q u - Q v) ^ 2 * Real.exp (-n * (F t u + F t v)) - K t u v) 0) 0
  let Z := Real.sqrt (π / (1 * n * (p * (3 - p) / 8))) * Real.sqrt (π / (1 * n * (p * q))) ^ 2
  (∫ t, ∫ u, ∫ v, L t u v) ≤ 230/100 * (Real.sqrt (π / (n * (p * q))) * Z ^ 2 / n ^ 2)

def H2 : Prop :=
  ∀ (p : ℝ) (T : ℕ), 0 < p → p < 1 → 1 < T →
  2975/100 ≤ ((T : ℝ) - 1) * (p * (1 - p)) →
  let A := ℝ × ℝ × ℝ
  let q := 1 - p
  let h (a b c : ℝ) : ℂ :=
    ((q : ℂ) * Complex.exp (-(p * (a : ℂ) * I)) + p * (c : ℂ) * Complex.exp (q * (a : ℂ) * I)) ^ 2 -
    4 * (p : ℂ) * q * c * Complex.exp (((q - p : ℝ) : ℂ) * a * I) * ↑(Real.sin (b / 2) ^ 2)
  let g (t : ℝ) (u : A) :=
    let c := Real.sqrt (Real.cos (u.1 / 2))
    h (t / 2 + u.1 / 4) u.2.1 c * h (t / 2 - u.1 / 4) u.2.2 c
  let K (t : ℝ) (u v : A) :=
    (g t u ^ (T - 1) * g t v ^ (T - 1) * (g t u - g t v) ^ 2).re
  let n := (T : ℝ) - 1
  let Q (u : A) := p * (3 - p) / 8 * u.1 ^ 2 + p * q * (u.2.1 ^ 2 + u.2.2 ^ 2)
  let F (t : ℝ) (u : A) := p * q / 2 * t ^ 2 + Q u
  let B (t : ℝ) (u : A) :=
    |t| ≤ 1 ∧ |u.1| ≤ 7/5 ∧ |u.2.1| ≤ 9/10 ∧ |u.2.2| ≤ 9/10
  let C (t : ℝ) (u v : A) := B t u ∧ B t v ∧ n * (F t u + F t v) < 28
  let L (t : ℝ) (u v : A) : ℝ :=
    @ite ℝ (C t u v) (Classical.propDecidable _) (
      max ((Q u - Q v) ^ 2 * Real.exp (-n * (F t u + F t v)) - K t u v) 0) 0
  let Z := Real.sqrt (π / (1 * n * (p * (3 - p) / 8))) * Real.sqrt (π / (1 * n * (p * q))) ^ 2
  (∫ t, ∫ u, ∫ v, L t u v) ≤ 230/100 * (Real.sqrt (π / (n * (p * q))) * Z ^ 2 / n ^ 2) →
  let J := Set.Icc (-π) π
  let D := J ×ˢ (J ×ˢ J)
  0 ≤ ∫ t in J, ∫ u in D, ∫ v in D, K t u v

def H3 : Prop :=
  ∀ T m : ℕ, 0 < T → 0 < m → m < 4 * T →
  let p : ℝ := (m : ℝ) / (4 * T)
  let A := ℝ × ℝ × ℝ
  let q := 1 - p
  let h (a b c : ℝ) : ℂ :=
    ((q : ℂ) * Complex.exp (-(p * (a : ℂ) * I)) + p * (c : ℂ) * Complex.exp (q * (a : ℂ) * I)) ^ 2 -
    4 * (p : ℂ) * q * c * Complex.exp (((q - p : ℝ) : ℂ) * a * I) * ↑(Real.sin (b / 2) ^ 2)
  let g (t : ℝ) (u : A) :=
    let c := Real.sqrt (Real.cos (u.1 / 2))
    h (t / 2 + u.1 / 4) u.2.1 c * h (t / 2 - u.1 / 4) u.2.2 c
  let K (t : ℝ) (u v : A) :=
    (g t u ^ (T - 1) * g t v ^ (T - 1) * (g t u - g t v) ^ 2).re
  let J := Set.Icc (-π) π
  let D := J ×ˢ (J ×ˢ J)
  0 ≤ ∫ t in J, ∫ u in D, ∫ v in D, K t u v →
  0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m

theorem main : H1 → H2 → H3 → OMA.R_mo_491762_R2.H1 := by
  intro core transfer recover T m hT hm3 hmhi hcap _
  have hm_lt : m < 4 * T := by omega
  have hT_ge120 : 120 ≤ T := by
    have hsq : 4 * (m * (4 * T - m)) ≤ (4 * T) ^ 2 := by
      have h1 : m ≤ 4 * T := by omega
      zify [h1]
      nlinarith only [sq_nonneg ((2 : ℤ) * T - m)]
    have h2 : 4 * (480 * T) ≤ (4 * T) ^ 2 := le_trans (Nat.mul_le_mul_left 4 hcap) hsq
    nlinarith only [h2, hT]
  have hT1 : 1 < T := by omega
  let p : ℝ := (m : ℝ) / (4 * (T : ℝ))
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hp0 : 0 < p := by
    dsimp [p]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hp1 : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    exact_mod_cast hm_lt
  have h1mp : 1 - p = ((4 * T - m : ℕ) : ℝ) / (4 * (T : ℝ)) := by
    dsimp [p]
    rw [Nat.cast_sub (by omega : m ≤ 4 * T), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hTpos.ne']
  have hK : 2975 / 100 ≤ ((T : ℝ) - 1) * (p * (1 - p)) := by
    have hcapR : (480 : ℝ) * (T : ℝ) ≤ (m : ℝ) * ((4 * T - m : ℕ) : ℝ) := by
      exact_mod_cast hcap
    have hpq : (30 : ℝ) / (T : ℝ) ≤ p * (1 - p) := by
      rw [h1mp]; dsimp [p]
      rw [div_mul_div_comm, div_le_div_iff₀ hTpos (by positivity)]
      nlinarith only [hcapR, hTpos]
    have hT120R : (120 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge120
    have hT1pos : 0 ≤ (T : ℝ) - 1 := by linarith
    have hmul : ((T : ℝ) - 1) * ((30 : ℝ) / (T : ℝ)) ≤ ((T : ℝ) - 1) * (p * (1 - p)) :=
      mul_le_mul_of_nonneg_left hpq hT1pos
    have hfrac : (2975 / 100 : ℝ) ≤ ((T : ℝ) - 1) * ((30 : ℝ) / (T : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hTpos]
      linarith only [hT120R]
    linarith only [hfrac, hmul]
  exact recover T m hT (by omega) hm_lt
    (transfer p T hp0 hp1 hT1 hK (core p T hp0 hp1 hT1 hK))

end OMA.R_mo_491762_R2_H1_R1
