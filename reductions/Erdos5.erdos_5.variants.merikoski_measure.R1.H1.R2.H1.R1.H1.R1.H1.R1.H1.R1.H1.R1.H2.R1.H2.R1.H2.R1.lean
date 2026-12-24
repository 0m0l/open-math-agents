import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the trivial-character log-derivative bound.
- H1: the classical bound for the Riemann zeta function on 1 < Re s <= 2:
  Re(-zeta'/zeta(s)) <= Re 1/(s-1) + A log(|t|+2). It follows from the Landau lemma
  (Borel-Caratheodory) applied to (s-1) zeta(s), with the zero terms dropped by positivity.
- H2: the Euler-factor correction: removing the prime powers that share a factor with d
  changes the real part by at most sum over p | d of log p / (p - 1) <= log d.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Filter Real Finset Function Complex
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
    (-deriv riemannZeta s / riemannZeta s).re ≤
      (1 / (s - 1)).re + A * Real.log (|s.im| + 2)

def H2 : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ s : ℂ, 1 < s.re →
    (LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ)) s).re ≤
      (LSeries (fun n : ℕ => (Λ n : ℂ)) s).re + Real.log (d : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
  rintro ⟨A1, hA1, hb⟩ hcorr
  refine ⟨A1 + 1, by linarith, ?_⟩
  intro d _ hd s hs1 hs2
  have h1 := hcorr d s hs1
  have h2 := hb s hs1 hs2
  have e : LSeries (fun n : ℕ => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
  rw [e] at h1
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hab : 0 ≤ |s.im| := abs_nonneg _
  have ht : 0 ≤ Real.log (|s.im| + 2) := Real.log_nonneg (by linarith)
  have hsplit : Real.log ((d : ℝ) * (|s.im| + 2)) = Real.log (d : ℝ) + Real.log (|s.im| + 2) :=
    Real.log_mul (by positivity) (by positivity)
  rw [hsplit]
  nlinarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
