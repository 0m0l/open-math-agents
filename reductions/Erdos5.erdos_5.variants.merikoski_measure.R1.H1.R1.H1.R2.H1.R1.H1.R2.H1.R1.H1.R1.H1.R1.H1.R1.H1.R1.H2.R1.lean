import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The de la Vallee Poussin argument for real characters (no non-real zero near 1).
For a real character the zeros come in conjugate pairs, so a zero ρ = β + i γ
with γ ≠ 0 gives two terms in the Landau bound at s = σ + i γ: the term
1 / (σ - β) of ρ and the term (σ - β) / ((σ - β)^2 + (2γ)^2) of conj ρ.
H1: Landau bound with the terms of ρ and conj ρ (real nonprincipal χ).
H2: pole bound for the log derivative of the principal L-function mod d.
H3: pole bound for the log derivative of the Riemann zeta function (real s).
H4: the 3-4-1 positivity of the log derivatives.
The main theorem is the 3-4-1 combination at σ = 1 + 1 / (2 K L).
The conj ρ term dominates the pole term of χ^2 = 1 at σ + 2 i γ for every γ,
so no case split in γ is necessary.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real Finset
open scoped Topology BigOperators

-- Landau bound with the two conjugate zeros ρ and conj ρ of a real character.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 = 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)
              - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2)

-- Pole bound for the principal character: -Re L'/L ≤ Re 1/(s-1) + C log (d (|t|+2)).
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv (1 : DirichletCharacter ℂ d).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C * Real.log ((d : ℝ) * (|t| + 2))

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

lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- The elementary 3-4-1 combination with the conjugate-zero term.
lemma key {C1 C2 C3 K L u v g Z A B : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 ≤ C3)
    (hK : K = 3 * C3 + 4 * C1 + 2 * C2 + 1) (hL : 1 ≤ L) (hu : u = 1 / (2 * K * L))
    (hv1 : u ≤ v) (hv2 : v ≤ 9 / 8 * u) (hg : 0 ≤ g)
    (hP : 0 ≤ -3 * Z - 4 * A - B)
    (hZ : -Z ≤ 1 / u + C3)
    (hA : -A ≤ C1 * L - 1 / v - v / (v ^ 2 + g))
    (hB : -B ≤ u / (u ^ 2 + g) + 2 * C2 * L) : False := by
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hKL : 0 < 2 * K * L := by positivity
  have hupos : 0 < u := by rw [hu]; positivity
  have hvpos : 0 < v := lt_of_lt_of_le hupos hv1
  have hu0 : u ≠ 0 := hupos.ne'
  have h1u : 1 / u = 2 * K * L := by rw [hu, one_div_one_div]
  have hden1 : 0 < u ^ 2 + g := by positivity
  have hden2 : 0 < v ^ 2 + g := by positivity
  have f1 : u / (u ^ 2 + g) ≤ 4 * v / (v ^ 2 + g) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have h4 : v ≤ 4 * u := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (le_of_lt (mul_pos hupos hvpos)),
      mul_le_mul_of_nonneg_left hv1 hg, mul_nonneg hvpos.le hg]
  have f1' : 4 * v / (v ^ 2 + g) = 4 * (v / (v ^ 2 + g)) := by ring
  have f2 : 1 / (9 / 8 * u) ≤ 1 / v :=
    one_div_le_one_div_of_le hvpos hv2
  have f2' : 1 / (9 / 8 * u) = 8 / 9 * (1 / u) := by field_simp
  have hKLe : K * L = 3 * C3 * L + 4 * C1 * L + 2 * C2 * L + L := by rw [hK]; ring
  have hC3L : C3 ≤ C3 * L := by nlinarith
  have p1 : 0 ≤ C1 * L := by positivity
  have p2 : 0 ≤ C2 * L := by positivity
  linarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C1, hC1, hz1⟩ ⟨C2, hC2, hz2⟩ ⟨C3, hC3, hz3⟩ h4
  set K : ℝ := 3 * C3 + 4 * C1 + 2 * C2 + 1 with hKdef
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith
  have hK0 : 0 < K := by linarith
  refine ⟨1 / (16 * K), by positivity, ?_⟩
  intro d _ hd χ hχ hsq s hs hre1 hL0
  by_contra hγ
  set L : ℝ := Real.log ((d : ℝ) * (|s.im| + 2)) with hLdef
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := hLpos.ne'
  have hKne : K ≠ 0 := hK0.ne'
  set u : ℝ := 1 / (2 * K * L) with hudef
  have hupos : 0 < u := by rw [hudef]; positivity
  have hule : u ≤ 1 / 2 := by
    rw [hudef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hK1 hL1 zero_le_one hK0.le]
  set σ : ℝ := 1 + u with hσdef
  have hσ1 : 1 < σ := by rw [hσdef]; linarith
  have hσ2 : σ ≤ 2 := by rw [hσdef]; linarith
  have hσu : σ - 1 = u := by rw [hσdef]; ring
  -- the zero is close to 1
  have hc : 1 / (16 * K) / L = u / 8 := by
    rw [hudef]; field_simp <;> ring
  have hβ : 1 - u / 8 < s.re := by rw [← hc]; exact hs
  have hβ78 : 7 / 8 < s.re := by linarith
  set v : ℝ := σ - s.re with hvdef
  have hv1 : u ≤ v := by rw [hvdef, hσdef]; linarith
  have hv2 : v ≤ 9 / 8 * u := by rw [hvdef, hσdef]; linarith
  -- the four bounds
  have hZ := hz3 σ hσ1 hσ2
  rw [hσu] at hZ
  have hχ1 : χ ≠ 1 := prim_ne_one hd χ hχ
  have hA := hz1 d hd χ hχ1 hsq s hβ78 hre1 hγ hL0 σ hσ1 hσ2
  have hB := hz2 d σ (2 * s.im) hσ1 hσ2
  rw [hσu] at hB
  have hP := h4 d χ σ s.im hσ1
  rw [hsq] at hP
  -- log (d (|2γ| + 2)) ≤ 2 L
  have hlog2 : Real.log ((d : ℝ) * (|2 * s.im| + 2)) ≤ 2 * L := by
    have hle : (d : ℝ) * (|2 * s.im| + 2) ≤ 2 * ((d : ℝ) * (|s.im| + 2)) := by
      rw [abs_mul, abs_two]
      nlinarith [abs_nonneg s.im]
    have hpos : 0 < (d : ℝ) * (|2 * s.im| + 2) := by positivity
    have h1 := Real.log_le_log hpos hle
    have hN0 : (d : ℝ) * (|s.im| + 2) ≠ 0 := by positivity
    have e : Real.log (2 * ((d : ℝ) * (|s.im| + 2))) = Real.log 2 + L := by
      rw [Real.log_mul (by norm_num) hN0]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [e] at h1
    linarith
  have hB' : -(logDeriv (1 : DirichletCharacter ℂ d).LFunction
      ((σ : ℂ) + ((2 * s.im : ℝ) : ℂ) * Complex.I)).re ≤
      u / (u ^ 2 + (2 * s.im) ^ 2) + 2 * C2 * L := by
    have := mul_le_mul_of_nonneg_left hlog2 hC2.le
    linarith
  exact key hC1 hC2 hC3 hKdef hL1 hudef hv1 hv2 (by positivity) hP hZ hA hB'

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
