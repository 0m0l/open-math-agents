import OMAReductions.R_mo_515407_R1
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

-- Agent: codex
-- Model: gpt-6


open scoped BigOperators
private abbrev RC (n : ℕ) := OMA.S_mo_515407.RealCoordinates n
private abbrev CC (n : ℕ) := OMA.S_mo_515407.ComplexCoordinates n
private abbrev HT {n : ℕ} := @OMA.S_mo_515407.HasType n

private lemma support_nonneg {n : ℕ} {K : Set (RC n)} (h : (0 : RC n) ∈ K)
    (z : CC n) : 0 ≤ sSup ((fun x : RC n => ∑ i, x i * (z i).im) '' K) := by
  classical
  by_cases hb : BddAbove ((fun x : RC n => ∑ i, x i * (z i).im) '' K)
  · apply le_csSup hb
    exact ⟨0, h, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hb]

private lemma affine_type {n : ℕ} {K : Set (RC n)} (h : (0 : RC n) ∈ K)
    (i : Fin n) (u v : ℝ) : HT K (fun z => (u : ℂ) * z i + (v : ℂ)) := by
  classical
  constructor
  · fun_prop (disch := aesop)
  refine ⟨1 + |u| + |v|, 1, by positivity, ?_⟩
  intro z
  have hi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
  have hh := support_nonneg h z
  have he : 1 ≤ Real.exp (sSup ((fun x : RC n => ∑ i, x i * (z i).im) '' K)) :=
    Real.one_le_exp_iff.mpr hh
  have hb : ‖(u : ℂ) * z i + (v : ℂ)‖ ≤ (1 + |u| + |v|) * (1 + ‖z‖) := by
    calc
      _ ≤ ‖(u : ℂ) * z i‖ + ‖(v : ℂ)‖ := norm_add_le _ _
      _ ≤ (1 + |u| + |v|) * (1 + ‖z‖) := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left hi (abs_nonneg u)
        have := mul_nonneg (abs_nonneg v) (norm_nonneg z)
        nlinarith [abs_nonneg u, abs_nonneg v, norm_nonneg z]
  simpa only [pow_one] using hb.trans (le_mul_of_one_le_right (by positivity) he)

private lemma square_decomp {n : ℕ} (hn : 0 < n) (K : Set (RC n)) (hK : (0 : RC n) ∈ K)
    (a b : RC n) (c : ℝ) (ha : ∀ i, 0 < a i)
    (hp : ∀ x : RC n, 0 ≤ c + ∑ i, (a i * (x i)^2 + b i * x i)) :
    ∃ g : Fin (n+1) → CC n → ℂ,
      (∀ j, HT K (g j)) ∧
      ∀ z : CC n, (c : ℂ) + ∑ i, ((a i : ℂ) * (z i)^2 + (b i : ℂ) * z i) =
        ∑ j, g j z * star (g j (fun i => star (z i))) := by
  classical
  let t : RC n := fun i => b i / (2 * a i)
  have ht (i : Fin n) : 2 * a i * t i = b i := by
    dsimp [t]
    field_simp [ne_of_gt (ha i)]
  have hr : 0 ≤ c - ∑ i, a i * (t i)^2 := by
    have hh := hp (fun i => -t i)
    have he (i : Fin n) : a i * (-t i)^2 + b i * (-t i) = -(a i * (t i)^2) := by
      rw [← ht i]
      ring
    simp only [he, Finset.sum_neg_distrib] at hh
    linarith
  let d : ℝ := c - ∑ i, a i * (t i)^2
  let u : RC n := fun i => Real.sqrt (a i)
  have hu (i : Fin n) : (u i)^2 = a i := Real.sq_sqrt (le_of_lt (ha i))
  let g : Fin (n+1) → CC n → ℂ := Fin.cases (fun _ => (Real.sqrt d : ℂ))
    (fun i z => (u i : ℂ) * z i + (u i * t i : ℝ))
  have hg : ∀ j, HT K (g j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [g] using (affine_type hK (⟨0, by omega⟩ : Fin n) 0 (Real.sqrt d))
    · exact affine_type hK i (u i) (u i * t i)
  refine ⟨g, hg, ?_⟩
  intro z
  rw [Fin.sum_univ_succ]
  have hconstant : g 0 z * star (g 0 (fun i => star (z i))) = (d : ℂ) := by
    simp only [g, Fin.cases_zero, Complex.star_def, Complex.conj_ofReal, ← pow_two]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (show 0 ≤ d from hr)]
  rw [hconstant]
  have hterms (i : Fin n) : g i.succ z * star (g i.succ (fun i => star (z i))) =
      ((a i : ℂ) * (z i)^2 + (b i : ℂ) * z i) + ((a i * (t i)^2 : ℝ) : ℂ) := by
    simp only [g, Fin.cases_succ, star_add, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    have h1 : (u i : ℂ)^2 = (a i : ℂ) := by exact_mod_cast hu i
    have h2 : (2 : ℂ) * (a i : ℂ) * (t i : ℂ) = (b i : ℂ) := by exact_mod_cast ht i
    push_cast
    linear_combination ((z i)^2 + 2 * (t i : ℂ) * z i + (t i : ℂ)^2) * h1 + z i * h2
  simp_rw [hterms]
  simp only [Finset.sum_add_distrib]
  dsimp [d]
  push_cast
  ring

theorem OMA.solution : OMA.R_mo_515407_R1.H1 := by
  intro n K hn hK ε hε a b c ha hp
  have hK' : (0 : RC n) ∈ OMA.S_mo_515407.thickenedHalf K ε := by
    refine ⟨0, hK, 0, ?_, ?_⟩
    · simpa using (sq_nonneg ε)
    · simp
  exact square_decomp (by omega : 0 < n) _ hK' a b c ha hp
