import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the Goldfeld residue lower bound into:
- H1: the sign condition. Under the zero hypothesis, F(beta) = zeta(beta) L(beta, chi)
  L(beta, chi1) L(beta, psi) has real part at most 0 (zeta is negative on (0, 1) and the
  real L-values are nonnegative when no real zero lies in [beta, 1)).
- H2: the Estermann inequality (Taylor expansion of F at 2 with nonnegative coefficients):
  1 - lam (2 - beta)^M / (1 - beta) - 4 C1 (q1 q2)^2 (3/4)^M is at most Re F(beta).
The main proof picks M of size log (q1 q2) and turns the two facts into the residue bound.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators

-- Sign condition for F(beta) under the zero hypothesis.
def H1 : Prop :=
    ∀ (d₁ : ℕ) [NeZero d₁], 2 < d₁ →
    ∀ χ₁ : DirichletCharacter ℂ d₁, χ₁.IsPrimitive → χ₁ ^ 2 = 1 →
    ∀ β : ℝ, 99 / 100 ≤ β → β < 1 →
    (χ₁.LFunction (β : ℂ) = 0 ∨
      ∀ (d' : ℕ) [NeZero d'], 2 < d' →
        ∀ ψ : DirichletCharacter ℂ d', ψ.IsPrimitive → ψ ^ 2 = 1 →
          ∀ σ : ℝ, β ≤ σ → σ < 1 → ψ.LFunction (σ : ℂ) ≠ 0) →
    ∀ (d : ℕ) [NeZero d], 2 < d → d ≠ d₁ →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ) * χ₁.LFunction (β : ℂ) *
        (DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ *
          DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁).LFunction (β : ℂ)).re ≤ 0

-- Estermann inequality for two nontrivial real characters with nontrivial product.
def H2 : Prop :=
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
      (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
      χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
      DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
        DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂ ≠ 1 →
      ∀ β : ℝ, (7 / 8 : ℝ) ≤ β → β < 1 → ∀ M : ℕ, 1 ≤ M →
        1 - (χ₁.LFunction 1 * χ₂.LFunction 1 *
            (DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
              DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂).LFunction 1).re *
            ((2 - β) ^ M) / (1 - β) -
          4 * C₁ * (((q₁ : ℝ) * q₂) ^ 2) * ((3 / 4 : ℝ) ^ M) ≤
        (riemannZeta (β : ℂ) * χ₁.LFunction (β : ℂ) * χ₂.LFunction (β : ℂ) *
          (DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
            DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂).LFunction (β : ℂ)).re

lemma ne_one_of_prim {d : ℕ} [NeZero d] (hd : 2 < d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 : χ.conductor = 1 := by
    rw [h]
    exact DirichletCharacter.conductor_one
  rw [DirichletCharacter.isPrimitive_def] at hχ
  omega

lemma prod_ne_one {d d₁ : ℕ} [NeZero d] [NeZero d₁] (hdd : d ≠ d₁)
    {χ : DirichletCharacter ℂ d} {χ₁ : DirichletCharacter ℂ d₁}
    (hp : χ.IsPrimitive) (hp₁ : χ₁.IsPrimitive) (hs₁ : χ₁ ^ 2 = 1) :
    DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ *
      DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁ ≠ 1 := by
  intro h
  have h2 : DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁ = 1 := by
    rw [← map_mul, ← pow_two, hs₁, map_one]
  have h3 : DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ =
      DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁ := by
    have e1 := eq_inv_of_mul_eq_one_left h
    have e2 := eq_inv_of_mul_eq_one_left h2
    rw [e1, ← e2]
  have h4 := congrArg DirichletCharacter.conductor h3
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at h4
  rw [DirichletCharacter.isPrimitive_def] at hp hp₁
  exact hdd (by rw [← hp, ← hp₁]; exact h4)

/-- Real-analysis core: from the Estermann family of inequalities with a nonpositive
right side, get the residue lower bound. -/
lemma core_bound {C₁ X t lam : ℝ} (hC : 1 ≤ C₁) (hX : 12 ≤ X) (ht0 : 0 < t)
    (ht1 : t ≤ 1 / 100)
    (hE : ∀ M : ℕ, 1 ≤ M → 1 - lam * ((1 + t) ^ M) / t - 4 * C₁ * X ^ 2 * ((3 / 4 : ℝ) ^ M) ≤ 0) :
    (1 / 4) * t * X ^ (-(((Real.log (8 * C₁) + 2) / (-Real.log (3 / 4))) * t)) ≤ lam := by
  set a : ℝ := -Real.log (3 / 4) with ha_def
  have ha : 0 < a := by
    have : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  set K : ℝ := 8 * C₁ * X ^ 2 with hK_def
  have hXpos : 0 < X := by linarith
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ X ^ 2 := by nlinarith
    nlinarith
  have hKpos : 0 < K := by linarith
  set L : ℝ := Real.log K with hL_def
  have hL0 : 0 ≤ L := Real.log_nonneg hK1
  set M : ℕ := ⌈L / a⌉₊ + 1 with hM_def
  have hM1 : 1 ≤ M := by omega
  have hMlo : L / a ≤ (M : ℝ) - 1 := by
    have := Nat.le_ceil (L / a)
    rw [hM_def]; push_cast; linarith
  have hMhi : (M : ℝ) ≤ L / a + 2 := by
    have := Nat.ceil_lt_add_one (div_nonneg hL0 ha.le)
    rw [hM_def]; push_cast; linarith
  have hMa : L ≤ (M : ℝ) * a := by
    have := (div_le_iff₀ ha).mp (le_trans hMlo (by linarith : (M : ℝ) - 1 ≤ M))
    linarith
  -- (3/4)^M ≤ 1/K
  have h34 : ((3 / 4 : ℝ) ^ M) = Real.exp (-((M : ℝ) * a)) := by
    rw [ha_def, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h34le : ((3 / 4 : ℝ) ^ M) ≤ K⁻¹ := by
    rw [h34, ← Real.exp_log hKpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by rw [← hL_def]; linarith)
  have hterm : 4 * C₁ * X ^ 2 * ((3 / 4 : ℝ) ^ M) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left h34le (by positivity : (0 : ℝ) ≤ 4 * C₁ * X ^ 2)
    have : 4 * C₁ * X ^ 2 * K⁻¹ = 1 / 2 := by
      rw [hK_def]; field_simp; ring
    linarith
  have hmain := hE M hM1
  have hpowpos : 0 < (1 + t) ^ M := by positivity
  have hlam1 : t / 2 ≤ lam * (1 + t) ^ M := by
    have h1 : 1 / 2 ≤ lam * ((1 + t) ^ M) / t := by linarith
    rw [le_div_iff₀ ht0] at h1
    linarith
  -- (1+t)^M ≤ exp(M t)
  have hexp1 : (1 + t) ^ M ≤ Real.exp ((M : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) M
  set E : ℝ := (Real.log (8 * C₁) + 2) / a with hE_def
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlog8 : 0 ≤ Real.log (8 * C₁) := Real.log_nonneg (by linarith)
  have hLle : L ≤ (Real.log (8 * C₁) + 2) * Real.log X := by
    rw [hL_def, hK_def, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hMt : (M : ℝ) * t ≤ E * t * Real.log X + 2 * t := by
    have h1 : (M : ℝ) * t ≤ (L / a + 2) * t := mul_le_mul_of_nonneg_right hMhi ht0.le
    have h2 : L / a ≤ E * Real.log X := by
      rw [hE_def, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha]
      exact hLle
    nlinarith
  have hexp2 : Real.exp ((M : ℝ) * t) ≤ 2 * Real.exp (E * t * Real.log X) := by
    have h1 := Real.exp_le_exp.mpr hMt
    rw [Real.exp_add] at h1
    have h2 : Real.exp (2 * t) ≤ 2 := by
      have hl2 := Real.log_two_gt_d9
      have := Real.exp_le_exp.mpr (by linarith : 2 * t ≤ Real.log 2)
      rwa [Real.exp_log (by norm_num)] at this
    have hpos := Real.exp_pos (E * t * Real.log X)
    nlinarith
  have hXpow : X ^ (-(E * t)) = (Real.exp (E * t * Real.log X))⁻¹ := by
    rw [Real.rpow_def_of_pos hXpos, ← Real.exp_neg]
    ring_nf
  rw [hXpow]
  have hepos := Real.exp_pos (E * t * Real.log X)
  have hlam_pos : 0 ≤ lam := by
    by_contra hneg
    rw [not_le] at hneg
    have : lam * (1 + t) ^ M < 0 := mul_neg_of_neg_of_pos hneg hpowpos
    linarith
  have hchain : t / 2 ≤ lam * (2 * Real.exp (E * t * Real.log X)) :=
    le_trans hlam1 (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) hlam_pos)
  rw [show (1 / 4 : ℝ) * t * (Real.exp (E * t * Real.log X))⁻¹ =
      (t / 2) / (2 * Real.exp (E * t * Real.log X)) by field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  exact hchain

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hS ⟨C₁, hC₁, hEst⟩
  refine ⟨(Real.log (8 * C₁) + 2) / (-Real.log (3 / 4)), 1 / 4, ?_, by norm_num, ?_⟩
  · have : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h8 : 0 ≤ Real.log (8 * C₁) := Real.log_nonneg (by linarith)
    apply div_pos <;> linarith
  intro d₁ _ hd₁ χ₁ hp₁ hs₁ β hβ0 hβ1 hW d _ hd hdd χ hp hs
  have hsign := hS d₁ hd₁ χ₁ hp₁ hs₁ β hβ0 hβ1 hW d hd hdd χ hp hs
  have hne := prod_ne_one hdd hp hp₁ hs₁
  have hEst' := hEst d d₁ χ χ₁ (ne_one_of_prim hd hp) (ne_one_of_prim hd₁ hp₁) hs hs₁ hne β
    (by linarith) hβ1
  set lam : ℝ := (χ.LFunction 1 * χ₁.LFunction 1 *
      (DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ *
        DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁).LFunction 1).re with hlam
  have hX : (12 : ℝ) ≤ (d : ℝ) * d₁ := by
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have h4 : (3 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    have : d ≠ d₁ := hdd
    rcases Nat.lt_or_gt_of_ne this with h | h
    · have h4' : (4 : ℝ) ≤ d₁ := by exact_mod_cast (by omega : 4 ≤ d₁)
      nlinarith
    · have h4' : (4 : ℝ) ≤ d := by exact_mod_cast (by omega : 4 ≤ d)
      nlinarith
  have hcore := core_bound (C₁ := C₁) (X := (d : ℝ) * d₁) (t := 1 - β) (lam := lam) hC₁ hX
    (by linarith) (by linarith) (fun M hM => by
      have h := hEst' M hM
      have e : (2 : ℝ) - β = 1 + (1 - β) := by ring
      rw [e] at h
      linarith)
  have hre : lam ≤ ‖χ₁.LFunction 1‖ * ‖χ.LFunction 1‖ *
      ‖(DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ *
        DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁).LFunction 1‖ := by
    rw [hlam]
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul]
    ring
  exact hcore.trans hre

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
