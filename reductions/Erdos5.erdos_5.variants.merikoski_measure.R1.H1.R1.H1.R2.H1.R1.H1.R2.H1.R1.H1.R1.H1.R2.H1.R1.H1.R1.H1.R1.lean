import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The classical de la Vallee Poussin argument for non-real primitive characters.
H1: Landau upper bound for the log derivative of a nonprincipal L-function on
1 < Re s ≤ 2 (no zero term). H2: the same bound with the contribution of one
zero ρ near the line Re s = 1. H3: the pole bound for the log derivative of the
Riemann zeta function. H4: the 3-4-1 positivity of the log derivatives.
The main theorem is the 3-4-1 combination at σ = 1 + δ / log (d (|γ| + 2)).
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

open Filter Real Finset
open scoped Topology BigOperators

-- Landau bound: -Re L'/L (s, χ) ≤ C log (d (|t| + 2)) for 1 < σ ≤ 2.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          C * Real.log ((d : ℝ) * (|t| + 2))

-- Landau bound with the term of one zero ρ = β + i γ, 7/8 < β < 1, at s = σ + i γ.
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)

-- Pole bound: -ζ'/ζ (σ) ≤ 1 / (σ - 1) + C for 1 < σ ≤ 2.
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C

-- 3-4-1 positivity: 3 + 4 cos θ + cos 2θ ≥ 0 applied to the von Mangoldt series.
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ), 1 < σ →
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re
      - 4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      - (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re


lemma key341 {C1 C2 C3 L β Z A B : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 ≤ C3)
    (hL1 : 1 ≤ L) (hβ1 : 0 < 1 - β)
    (hgap : (1 - β) * L < (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8)
    (hP : 0 ≤ -3 * Z - 4 * A - B)
    (hZ : -Z ≤ 1 / ((1 + (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / L) - 1) + C3)
    (hA : -A ≤ C2 * L - 1 / ((1 + (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / L) - β))
    (hB : -B ≤ 2 * C1 * L) : False := by
  generalize hK : 3 * C3 + 4 * C2 + 2 * C1 + 1 = K at hgap hZ hA
  have hKpos : 1 ≤ K := by rw [← hK]; linarith
  have hLpos : 0 < L := by linarith
  generalize hδ : 1 / (2 * K) = δ at hgap hZ hA
  have hδpos : 0 < δ := by rw [← hδ]; positivity
  have hδK : δ * K = 1 / 2 := by rw [← hδ]; field_simp
  have hσm1 : 1 + δ / L - 1 = δ / L := by ring
  rw [hσm1, one_div_div] at hZ
  have hx : 0 < 1 + δ / L - β := by
    have : 0 < δ / L := by positivity
    linarith
  have hxL : (1 + δ / L - β) * L = δ + (1 - β) * L := by field_simp; ring
  generalize hxd : 1 + δ / L - β = x at hA hx hxL
  have h1x : 1 / x * x = 1 := by field_simp
  have hLδ : L / δ = 2 * K * L := by
    rw [← hδ]; field_simp
  rw [hLδ] at hZ
  -- 4 / x ≤ 6 K L + 3 C3 + 4 C2 L + 2 C1 L ≤ 7 K L
  have hC3L : C3 ≤ C3 * L := by nlinarith
  have hcomb : 4 * (1 / x) ≤ 7 * K * L := by
    rw [← hK] at hZ ⊢
    nlinarith
  have hfin : 4 ≤ 7 * K * L * x := by
    have := mul_le_mul_of_nonneg_right hcomb hx.le
    rw [mul_assoc, h1x] at this
    linarith
  have hxL' : x * L < 9 * δ / 8 := by linarith
  have : K * (x * L) < K * (9 * δ / 8) := mul_lt_mul_of_pos_left hxL' (by linarith)
  nlinarith

lemma log_two_gamma {d : ℕ} (hd : 1 < d) (γ : ℝ) :
    Real.log ((d : ℝ) * (|2 * γ| + 2)) ≤ 2 * Real.log ((d : ℝ) * (|γ| + 2)) ∧
      1 ≤ Real.log ((d : ℝ) * (|γ| + 2)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγ0 : 0 ≤ |γ| := abs_nonneg γ
  have hprod : (4 : ℝ) ≤ (d : ℝ) * (|γ| + 2) := by nlinarith
  have hL1 : 1 ≤ Real.log ((d : ℝ) * (|γ| + 2)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨?_, hL1⟩
  have hpos : 0 < (d : ℝ) * (|γ| + 2) := by linarith
  have hle : (d : ℝ) * (|2 * γ| + 2) ≤ 2 * ((d : ℝ) * (|γ| + 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hpos2 : 0 < (d : ℝ) * (|2 * γ| + 2) := by positivity
  have h := Real.log_le_log hpos2 hle
  rw [Real.log_mul (by norm_num) hpos.ne'] at h
  have h2 := Real.log_two_lt_d9
  linarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩ ⟨C3, hC3, h3⟩ h4
  refine ⟨(1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8, by positivity, ?_⟩
  intro d _ hd χ _ hsq s hlo hhi hL0
  obtain ⟨hlog2, hL1⟩ := log_two_gamma hd s.im
  have hLpos : 0 < Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
  have hδpos : 0 < 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) := by positivity
  have hδle : 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hgap : (1 - s.re) * Real.log ((d : ℝ) * (|s.im| + 2)) <
      (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 := by
    have h' : 1 - s.re < (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 /
        Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
    rwa [lt_div_iff₀ hLpos] at h'
  have hβ1 : 0 < 1 - s.re := by linarith
  have hβ78 : 7 / 8 < s.re := by
    have : (1 - s.re) * 1 ≤ (1 - s.re) * Real.log ((d : ℝ) * (|s.im| + 2)) :=
      mul_le_mul_of_nonneg_left hL1 hβ1.le
    have : (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 ≤ 1 / 8 := by linarith
    linarith
  have hδL : 0 < 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) / Real.log ((d : ℝ) * (|s.im| + 2)) :=
    by positivity
  have hδL' : 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) / Real.log ((d : ℝ) * (|s.im| + 2)) ≤ 1 := by
    rw [div_le_one hLpos]; linarith
  have hσ1 : 1 < 1 + 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) /
      Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
  have hσ2 : 1 + 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) /
      Real.log ((d : ℝ) * (|s.im| + 2)) ≤ 2 := by linarith
  have hχ1 : χ ≠ 1 := by
    intro h; apply hsq; rw [h]; exact one_pow 2
  have hA := h2 d hd χ hχ1 s hβ78 hhi hL0 _ hσ1 hσ2
  have hB := h1 d hd (χ ^ 2) hsq _ (2 * s.im) hσ1 hσ2
  have hZ := h3 _ hσ1 hσ2
  have hP := h4 d χ _ s.im hσ1
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hlog2 hC1.le)
  rw [← mul_assoc, mul_comm C1 2] at hB'
  exact key341 hC1 hC2 hC3 hL1 hβ1 hgap hP hZ hA hB'

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
