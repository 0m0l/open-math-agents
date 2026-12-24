import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the zero-sum bound for a real primitive character to the classical
Landau local lemma (MV Lemma 6.3).
- H1: Landau lemma for an entire f with f(s0) /= 0 and |f| <= e^M |f(s0)| on the disc of
  radius 4 about s0: for |s - s0| <= 1 with f(s) /= 0, and when every zero in the disc of
  radius 2 lies strictly left of s, the bound -Re f'/f(s) <= C M - sum Re 1/(s - rho)
  holds for every finite set of zeros in the disc of radius 2.
- H2: the growth ratio |L(z, chi)| <= (d(|t|+2))^C |L(2+it, chi)| on |z - (2+it)| <= 4.
- H3: zeros of L(s, chi) for a real character are closed under complex conjugation.
The main proof uses the centre 2 + i Im s. A zero outside the radius-2 disc
contributes at most 1 to the sum, which the log term absorbs.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Filter Real Finset Function Complex
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M → Differentiable ℂ f → f s₀ ≠ 0 →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖f z‖ ≤ Real.exp M * ‖f s₀‖) →
    ∀ s : ℂ, ‖s - s₀‖ ≤ 1 → f s ≠ 0 →
    (∀ z : ℂ, f z = 0 → ‖z - s₀‖ ≤ 2 → z.re < s.re) →
    ∀ Z : Finset ℂ, (∀ ρ ∈ Z, f ρ = 0 ∧ ‖ρ - s₀‖ ≤ 2) →
      (-(deriv f s / f s)).re ≤ C * M - ∑ ρ ∈ Z, (1 / (s - ρ)).re

def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ t : ℝ, ∀ z : ℂ, ‖z - (2 + (t : ℂ) * Complex.I)‖ ≤ 4 →
        ‖χ.LFunction z‖ ≤ Real.exp (C * Real.log ((d : ℝ) * (|t| + 2))) *
          ‖χ.LFunction (2 + (t : ℂ) * Complex.I)‖

def H3 : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ χ : DirichletCharacter ℂ d, χ ^ 2 = 1 →
    ∀ ρ : ℂ, χ.LFunction ρ = 0 → χ.LFunction ((starRingEnd ℂ) ρ) = 0

lemma re_one_div (z : ℂ) : (1 / z).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]; ring

lemma far_term (s s₀ w : ℂ) (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) (hs₀ : s₀.re = 2)
    (him : s₀.im = s.im) (hw1 : 1 / 2 ≤ w.re) (hw2 : w.re < 1) (hfar : 2 < ‖w - s₀‖) :
    (1 / (s - w)).re ≤ 1 := by
  have hsq : 4 < (w.re - s₀.re) ^ 2 + (w.im - s₀.im) ^ 2 := by
    have h := mul_self_lt_mul_self (by norm_num) hfar
    rw [← sq, ← sq, Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im] at h
    nlinarith
  rw [hs₀, him] at hsq
  rw [re_one_div]
  simp only [Complex.sub_re, Complex.sub_im]
  have hx : 0 < s.re - w.re := by linarith
  have hy : 7 / 4 < (s.im - w.im) ^ 2 := by nlinarith
  have hden : 0 < (s.re - w.re) ^ 2 + (s.im - w.im) ^ 2 := by positivity
  rw [div_le_one hden]
  nlinarith

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3
  rintro ⟨C1, hC1, hLan⟩ ⟨C2, hC2, hG⟩ hconj
  refine ⟨C1 * C2 + 2, by positivity, ?_⟩
  intro d _ hd χ hprim hreal ρ hzero him hβ hβ1 s hs1 hs2
  have hχ1 : χ ≠ 1 := by
    intro h
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hprim
    omega
  set t : ℝ := s.im with ht
  set s₀ : ℂ := 2 + (t : ℂ) * Complex.I with hs₀def
  have hs₀re : s₀.re = 2 := by simp [hs₀def]
  have hs₀im : s₀.im = s.im := by simp [hs₀def, ht]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set L : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have hs₀ne : χ.LFunction s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by rw [hs₀re]; norm_num)
  have hsne : χ.LFunction s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1) hs1.le
  have hss₀ : ‖s - s₀‖ ≤ 1 := by
    have e : s - s₀ = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs₀def, ht]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeros : ∀ z : ℂ, χ.LFunction z = 0 → ‖z - s₀‖ ≤ 2 → z.re < s.re := by
    intro z hz _
    by_contra h
    push Not at h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by linarith) hz
  have hM : 1 ≤ C2 * L := by nlinarith
  have hF : LSeries (fun n : ℕ => χ (n : ZMod d) * (Λ n : ℂ)) s =
      -(deriv χ.LFunction s / χ.LFunction s) := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hs1,
      DirichletCharacter.LFunction_eq_LSeries _ hs1, ← neg_div]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
  have key : ∀ Z : Finset ℂ, (∀ w ∈ Z, χ.LFunction w = 0 ∧ ‖w - s₀‖ ≤ 2) →
      (LSeries (fun n : ℕ => χ (n : ZMod d) * (Λ n : ℂ)) s).re ≤
        C1 * (C2 * L) - ∑ w ∈ Z, (1 / (s - w)).re := by
    intro Z hZ
    rw [hF]
    exact hLan χ.LFunction s₀ (C2 * L) hM (DirichletCharacter.differentiable_LFunction hχ1)
      hs₀ne (hG d hd χ hprim hreal t) s hss₀ hsne hzeros Z hZ
  set ρ' : ℂ := (starRingEnd ℂ) ρ with hρ'def
  have hz' : χ.LFunction ρ' = 0 := hconj d χ hreal ρ hzero
  have hne : ρ ≠ ρ' := by
    intro h
    apply him
    have h2 : ρ.im = ρ'.im := by rw [← h]
    rw [hρ'def, Complex.conj_im] at h2
    linarith
  have hρ're : ρ'.re = ρ.re := by rw [hρ'def, Complex.conj_re]
  have hfar1 : 2 < ‖ρ - s₀‖ → (1 / (s - ρ)).re ≤ 1 :=
    far_term s s₀ ρ hs1 hs2 hs₀re hs₀im hβ hβ1
  have hfar2 : 2 < ‖ρ' - s₀‖ → (1 / (s - ρ')).re ≤ 1 :=
    far_term s s₀ ρ' hs1 hs2 hs₀re hs₀im (by rw [hρ're]; exact hβ) (by rw [hρ're]; exact hβ1)
  have hA : (C1 * C2 + 2) * L = C1 * (C2 * L) + 2 * L := by ring
  rw [hA]
  by_cases h1 : ‖ρ - s₀‖ ≤ 2 <;> by_cases h2 : ‖ρ' - s₀‖ ≤ 2
  · have k := key {ρ, ρ'} (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨hzero, h1⟩
      · rw [Finset.mem_singleton.mp hw]; exact ⟨hz', h2⟩)
    rw [Finset.sum_pair hne] at k
    linarith
  · have k := key {ρ} (by
      intro w hw
      rw [Finset.mem_singleton.mp hw]; exact ⟨hzero, h1⟩)
    rw [Finset.sum_singleton] at k
    have := hfar2 (lt_of_not_ge h2)
    linarith
  · have k := key {ρ'} (by
      intro w hw
      rw [Finset.mem_singleton.mp hw]; exact ⟨hz', h2⟩)
    rw [Finset.sum_singleton] at k
    have := hfar1 (lt_of_not_ge h1)
    linarith
  · have k := key ∅ (by simp)
    rw [Finset.sum_empty] at k
    have := hfar1 (lt_of_not_ge h1)
    have := hfar2 (lt_of_not_ge h2)
    linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
