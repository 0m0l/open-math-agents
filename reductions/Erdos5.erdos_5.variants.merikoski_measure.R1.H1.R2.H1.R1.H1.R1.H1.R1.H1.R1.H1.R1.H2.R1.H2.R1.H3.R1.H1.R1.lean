import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the Landau lemma with a finite set of zero terms to the version without
zero terms.
- H1: the Landau lemma without zero terms (same discs 4, 2, 1 and the same hypotheses).
- H2: dividing out one zero rho in the disc of radius 2 (g = dslope f rho) keeps the bound
  |g z| <= e^M |g s0| on the disc of radius 4 (maximum modulus principle).
The proof is induction on Z: f = (z - rho) g gives f'/f = 1/(s - rho) + g'/g, the zeros of g
are zeros of f, and every element of Z other than rho is a zero of g.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

open Complex

-- Landau's lemma without zero terms: every zero in the disc of radius 2 lies left of s.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M → Differentiable ℂ f → f s₀ ≠ 0 →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖f z‖ ≤ Real.exp M * ‖f s₀‖) →
    ∀ s : ℂ, ‖s - s₀‖ ≤ 1 → f s ≠ 0 →
    (∀ z : ℂ, f z = 0 → ‖z - s₀‖ ≤ 2 → z.re < s.re) →
      (-(deriv f s / f s)).re ≤ C * M

-- Dividing out one zero in the disc of radius 2 keeps the growth bound on the disc of radius 4.
def H2 : Prop :=
  ∀ (f : ℂ → ℂ) (s₀ ρ : ℂ) (M : ℝ), Differentiable ℂ f → f s₀ ≠ 0 →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖f z‖ ≤ Real.exp M * ‖f s₀‖) →
    f ρ = 0 → ‖ρ - s₀‖ ≤ 2 →
    ∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖dslope f ρ z‖ ≤ Real.exp M * ‖dslope f ρ s₀‖

lemma factor (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma diff_dslope (f : ℂ → ℂ) (ρ : ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f ρ) := by
  intro z
  exact ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
    hf.differentiableOn).differentiableAt Filter.univ_mem

lemma aux (C : ℝ) (s₀ s : ℂ) (M : ℝ) (hdiv : H2)
    (hL : ∀ f : ℂ → ℂ, Differentiable ℂ f → f s₀ ≠ 0 →
      (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖f z‖ ≤ Real.exp M * ‖f s₀‖) → f s ≠ 0 →
      (∀ z : ℂ, f z = 0 → ‖z - s₀‖ ≤ 2 → z.re < s.re) →
      (-(deriv f s / f s)).re ≤ C * M)
    (Z : Finset ℂ) : ∀ f : ℂ → ℂ, Differentiable ℂ f → f s₀ ≠ 0 →
      (∀ z : ℂ, ‖z - s₀‖ ≤ 4 → ‖f z‖ ≤ Real.exp M * ‖f s₀‖) → f s ≠ 0 →
      (∀ z : ℂ, f z = 0 → ‖z - s₀‖ ≤ 2 → z.re < s.re) →
      (∀ ρ ∈ Z, f ρ = 0 ∧ ‖ρ - s₀‖ ≤ 2) →
      (-(deriv f s / f s)).re ≤ C * M - ∑ ρ ∈ Z, (1 / (s - ρ)).re := by
  induction Z using Finset.induction_on with
  | empty =>
    intro f hf hf0 hbd hfs hleft _
    simpa using hL f hf hf0 hbd hfs hleft
  | insert ρ Z hρZ ih =>
    intro f hf hf0 hbd hfs hleft hZ
    have hρ := hZ ρ (Finset.mem_insert_self ρ Z)
    have hfg := factor f ρ hρ.1
    have hgd := diff_dslope f ρ hf
    have hsρ : s ≠ ρ := fun h => hfs (h ▸ hρ.1)
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgs : dslope f ρ s ≠ 0 := by
      intro h; apply hfs; rw [hfg, h, mul_zero]
    have hgleft : ∀ z : ℂ, dslope f ρ z = 0 → ‖z - s₀‖ ≤ 2 → z.re < s.re := by
      intro z hz hz2
      by_cases hzρ : z = ρ
      · rw [hzρ]; exact hleft ρ hρ.1 (hzρ ▸ hz2)
      · exact hleft z (by rw [hfg, hz, mul_zero]) hz2
    have hgZ : ∀ w ∈ Z, dslope f ρ w = 0 ∧ ‖w - s₀‖ ≤ 2 := by
      intro w hw
      have hwρ : w ≠ ρ := fun h => hρZ (h ▸ hw)
      obtain ⟨h1, h2⟩ := hZ w (Finset.mem_insert_of_mem hw)
      refine ⟨?_, h2⟩
      rw [hfg] at h1
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hwρ)
    have hgb := hdiv f s₀ ρ M hf hf0 hbd hρ.1 hρ.2
    have key := ih (dslope f ρ) hgd hg0 hgb hgs hgleft hgZ
    have hderiv : deriv f s = dslope f ρ s + (s - ρ) * deriv (dslope f ρ) s := by
      have h := ((hasDerivAt_id s).sub_const ρ).mul (hgd s).hasDerivAt
      have h2 : HasDerivAt f (1 * dslope f ρ s + (id s - ρ) * deriv (dslope f ρ) s) s :=
        h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
          simp only [Pi.mul_apply, id]; exact hfg z))
      rw [h2.deriv]
      simp
    have hsub : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    have hsplit : deriv f s / f s = 1 / (s - ρ) + deriv (dslope f ρ) s / dslope f ρ s := by
      rw [hderiv, hfg s]
      field_simp
    rw [Finset.sum_insert hρZ, hsplit]
    simp only [neg_add, Complex.add_re, Complex.neg_re] at key ⊢
    linarith

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨C, hC, hL⟩ hdiv
  refine ⟨C, hC, ?_⟩
  intro f s₀ M hM hf hf0 hbd s hs hfs hleft Z hZ
  exact aux C s₀ s M hdiv (fun g hg hg0 hgb hgs hgl => hL g s₀ M hM hg hg0 hgb s hs hgs hgl)
    Z f hf hf0 hbd hfs hleft hZ

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
