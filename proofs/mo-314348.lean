import OMAStatements.S_mo_314348
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace Fab3
open OMA.S_mo_314348

abbrev E := ℝ × ℝ

def D : Set E := Set.Icc (0 : E) 1

theorem mem_D {x : E} : x ∈ D ↔ (0 ≤ x.1 ∧ 0 ≤ x.2) ∧ (x.1 ≤ 1 ∧ x.2 ≤ 1) := by
  simp [D, Prod.le_def]

theorem D_compact : IsCompact D := isCompact_Icc

theorem D_convex : Convex ℝ D := convex_Icc 0 1

noncomputable def two (p q : E) : Measure E :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac p + (2⁻¹ : ℝ≥0∞) • Measure.dirac q

instance (p q : E) : IsFiniteMeasure (two p q) :=
  ⟨by rw [two]; simp [ENNReal.inv_two_add_inv_two]⟩

theorem int_two (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (p q : E) (f : E → ℝ) :
    ∫ x, f x ∂(a • Measure.dirac p + b • Measure.dirac q) =
      a.toReal * f p + b.toReal * f q := by
  have h1 : Integrable f (a • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ha
  have h2 : Integrable f (b • Measure.dirac q) :=
    (integrable_dirac (by simp)).smul_measure hb
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul]

theorem half_toReal : (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 := by simp

theorem I_two (p q : E) (f : E → ℝ) : ∫ x, f x ∂(two p q) = (f p + f q) / 2 := by
  rw [two, int_two _ _ (by simp) (by simp), half_toReal]; ring

theorem convex_sq (φ : E → ℝ)
    (hφ : ∀ (x y : E) (a b : ℝ), a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y) :
    ConvexOn ℝ D (fun x => φ x ^ 2) := by
  refine ⟨D_convex, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [hφ x y a b hab]
  have hae : a = 1 - b := by linarith
  subst hae
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (φ x - φ y))]

theorem convex_aff (ℓ : E → ℝ)
    (hℓ : ∀ (x y : E) (a b : ℝ), a + b = 1 → ℓ (a • x + b • y) = a * ℓ x + b * ℓ y)
    (c d : ℝ) : ConvexOn ℝ D (fun x => c * ℓ x + d) := by
  refine ⟨D_convex, fun x _ y _ a b ha hb hab => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  rw [hℓ x y a b hab]
  linear_combination (-d) * hab

theorem maximal_two (p q : E) (hp : p ∈ D) (hq : q ∈ D)
    (g ℓ : E → ℝ) (hgc : Continuous g) (hgconv : ConvexOn ℝ D g)
    (hg0 : ∀ x ∈ D, 0 ≤ g x) (hg1 : ∀ x ∈ D, g x ≤ 1)
    (hgeq : ∀ x ∈ D, g x = 1 → x = p ∨ x = q) (hgp : g p = 1) (hgq : g q = 1)
    (hℓc : Continuous ℓ)
    (hℓ : ∀ (x y : E) (a b : ℝ), a + b = 1 → ℓ (a • x + b • y) = a * ℓ x + b * ℓ y)
    (hℓp : ℓ p = 0) (hℓq : ℓ q = 1) :
    Maximal D (two p q) := by
  have hpq : p ≠ q := by
    rintro rfl; rw [hℓp] at hℓq; exact zero_ne_one hℓq
  refine ⟨?_, ?_⟩
  · have h1 : ∀ᵐ x ∂(Measure.dirac p), x ∈ D := by simp [ae_dirac_eq, hp]
    have h2 : ∀ᵐ x ∂(Measure.dirac q), x ∈ D := by simp [ae_dirac_eq, hq]
    rw [two]
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure h1 _, Measure.ae_smul_measure h2 _⟩
  · intro ν' _ hν H
    have hm : ν'.real Set.univ ≤ 1 := by
      have := H (fun _ => (-1 : ℝ)) continuousOn_const (convexOn_const _ D_convex)
      rw [I_two] at this
      simp at this
      linarith
    have hgi : Integrable g ν' := Integrable.of_bound hgc.aestronglyMeasurable 1
      (hν.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x hx)]; exact hg1 x hx)
    have hg_ge : 1 ≤ ∫ x, g x ∂ν' := by
      have := H g hgc.continuousOn hgconv
      rw [I_two, hgp, hgq] at this
      linarith
    have hzero : ∫ x, (1 - g x) ∂ν' = 0 := by
      have h1 : ∫ x, (1 - g x) ∂ν' = ν'.real Set.univ - ∫ x, g x ∂ν' := by
        rw [integral_sub (integrable_const _) hgi]; simp
      have h2 : 0 ≤ ∫ x, (1 - g x) ∂ν' :=
        integral_nonneg_of_ae (hν.mono fun x hx => sub_nonneg.mpr (hg1 x hx))
      linarith
    have hae : (fun x => 1 - g x) =ᵐ[ν'] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hν.mono fun x hx => sub_nonneg.mpr (hg1 x hx))
        ((integrable_const _).sub hgi)).mp hzero
    have hconc : ∀ᵐ x ∂ν', x ∈ ({p, q} : Set E) := by
      filter_upwards [hν, hae] with x hx hx0
      have h0 : 1 - g x = 0 := hx0
      have h1 : g x = 1 := by linarith
      simpa using hgeq x hx h1
    obtain ⟨a, b, ha, hb, hdecomp⟩ : ∃ a b : ℝ≥0∞, a ≠ ⊤ ∧ b ≠ ⊤ ∧
        ν' = a • Measure.dirac p + b • Measure.dirac q := by
      refine ⟨ν' {p}, ν' {q}, measure_ne_top _ _, measure_ne_top _ _, ?_⟩
      have h1 : ν'.restrict {p, q} = ν' := Measure.restrict_eq_self_of_ae_mem hconc
      rw [Set.insert_eq, Measure.restrict_union (Set.disjoint_singleton.mpr hpq)
        (measurableSet_singleton q), Measure.restrict_singleton,
        Measure.restrict_singleton] at h1
      exact h1.symm
    subst hdecomp
    have Hc : ∀ c d : ℝ, (c * ℓ p + d + (c * ℓ q + d)) / 2 ≤
        a.toReal * (c * ℓ p + d) + b.toReal * (c * ℓ q + d) := by
      intro c d
      have := H (fun x => c * ℓ x + d) (by fun_prop : Continuous fun x => c * ℓ x + d).continuousOn
        (convex_aff ℓ hℓ c d)
      rwa [I_two, int_two a b ha hb] at this
    have e1 := Hc 1 0
    have e2 := Hc (-1) 0
    have e3 := Hc (-1) 1
    have e4 := Hc 1 (-1)
    rw [hℓp, hℓq] at e1 e2 e3 e4
    have hA : a.toReal = 1 / 2 := by linarith
    have hB : b.toReal = 1 / 2 := by linarith
    have ha' : a = 2⁻¹ :=
      (ENNReal.toReal_eq_toReal_iff' ha (by simp)).mp (by rw [hA, half_toReal])
    have hb' : b = 2⁻¹ :=
      (ENNReal.toReal_eq_toReal_iff' hb (by simp)).mp (by rw [hB, half_toReal])
    rw [ha', hb']; rfl

noncomputable def jd (p q : E) : JordanDecomposition E where
  posPart := two p q
  negPart := 0
  mutuallySingular := Measure.MutuallySingular.zero_right

noncomputable def μs (p q : E) : SignedMeasure E := (jd p q).toSignedMeasure

theorem μs_jd (p q : E) : (μs p q).toJordanDecomposition = jd p q :=
  JordanDecomposition.toJordanDecomposition_toSignedMeasure _

theorem boundary_of (p q : E) (h : Maximal D (two p q)) : Boundary D (μs p q) := by
  unfold Boundary
  rw [μs_jd]
  show OMA.S_mo_314348.Maximal D (two p q + 0)
  rw [add_zero]; exact h

theorem eval_eq (p q : E) (f : E → ℝ) : Evaluation (μs p q) f = (f p + f q) / 2 := by
  unfold Evaluation
  rw [μs_jd]
  show (∫ x, f x ∂(two p q)) - ∫ x, f x ∂(0 : Measure E) = _
  rw [I_two]; simp

def p1 : E := (0, 0)
def q1 : E := (1, 1)
def p2 : E := (1, 0)
def q2 : E := (0, 1)

theorem max1 : Maximal D (two p1 q1) := by
  have hφ : ∀ (x y : E) (a b : ℝ), a + b = 1 →
      ((a • x + b • y).1 + (a • x + b • y).2 - 1) =
        a * (x.1 + x.2 - 1) + b * (y.1 + y.2 - 1) := by
    intro x y a b hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination hab
  refine maximal_two p1 q1 (by simp [mem_D, p1]) (by simp [mem_D, q1])
    (fun x => (x.1 + x.2 - 1) ^ 2) (fun x => x.1) (by fun_prop)
    (convex_sq (fun x => x.1 + x.2 - 1) hφ) (fun x _ => sq_nonneg _) ?_ ?_
    (by simp [p1]) (by simp [q1]) (by fun_prop) (by intro x y a b _; simp)
    (by simp [p1]) (by simp [q1])
  · intro x hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_D.mp hx
    nlinarith
  · intro x hx hg
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_D.mp hx
    have hf : (x.1 + x.2 - 1 - 1) * (x.1 + x.2 - 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hf with h | h
    · right
      exact Prod.ext (by show x.1 = 1; linarith) (by show x.2 = 1; linarith)
    · left
      exact Prod.ext (by show x.1 = 0; linarith) (by show x.2 = 0; linarith)

theorem max2 : Maximal D (two p2 q2) := by
  have hφ : ∀ (x y : E) (a b : ℝ), a + b = 1 →
      ((a • x + b • y).1 - (a • x + b • y).2) = a * (x.1 - x.2) + b * (y.1 - y.2) := by
    intro x y a b _
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine maximal_two p2 q2 (by simp [mem_D, p2]) (by simp [mem_D, q2])
    (fun x => (x.1 - x.2) ^ 2) (fun x => x.2) (by fun_prop)
    (convex_sq (fun x => x.1 - x.2) hφ) (fun x _ => sq_nonneg _) ?_ ?_
    (by simp [p2]) (by simp [q2]) (by fun_prop) (by intro x y a b _; simp)
    (by simp [p2]) (by simp [q2])
  · intro x hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_D.mp hx
    nlinarith
  · intro x hx hg
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_D.mp hx
    have hf : (x.1 - x.2 - 1) * (x.1 - x.2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hf with h | h
    · left
      exact Prod.ext (by show x.1 = 1; linarith) (by show x.2 = 0; linarith)
    · right
      exact Prod.ext (by show x.1 = 0; linarith) (by show x.2 = 1; linarith)

end Fab3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314348.main) := by
  intro h
  have hmain := h Fab3.E Fab3.D Fab3.D_compact Fab3.D_convex
    (Fab3.μs Fab3.p1 Fab3.q1) (Fab3.μs Fab3.p2 Fab3.q2)
    (Fab3.boundary_of _ _ Fab3.max1) (Fab3.boundary_of _ _ Fab3.max2)
    (fun f _ haff => by
      rw [Fab3.eval_eq, Fab3.eval_eq]
      have e1 := haff Fab3.p1 (by simp [Fab3.mem_D, Fab3.p1]) Fab3.q1
        (by simp [Fab3.mem_D, Fab3.q1]) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have e2 := haff Fab3.p2 (by simp [Fab3.mem_D, Fab3.p2]) Fab3.q2
        (by simp [Fab3.mem_D, Fab3.q2]) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have e : (1 / 2 : ℝ) • Fab3.p1 + (1 / 2 : ℝ) • Fab3.q1 =
          (1 / 2 : ℝ) • Fab3.p2 + (1 / 2 : ℝ) • Fab3.q2 := by
        ext <;> simp [Fab3.p1, Fab3.q1, Fab3.p2, Fab3.q2]
      rw [e] at e1
      linarith)
  have h1 := congrArg (fun s : SignedMeasure Fab3.E => s.toJordanDecomposition.posPart) hmain
  simp only [Fab3.μs_jd] at h1
  have h2 := congrArg (fun m : Measure Fab3.E => m {Fab3.p1}) h1
  simp [Fab3.jd, Fab3.two, Fab3.p1, Fab3.q1, Fab3.p2, Fab3.q2] at h2
