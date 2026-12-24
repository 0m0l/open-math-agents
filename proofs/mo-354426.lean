import OMAStatements.S_mo_354426
import Mathlib

-- Credit: @pankajarm
open Function OMA.S_mo_354426

theorem OMA.crit354 : StableSectionCriterion := by
  intro G P X _ L R s hL hR hLR hL1 hR1 hst hbij p q
  have hA : ∀ (k g : G) (x : X), ∃ y, R k (R g⁻¹ (L g (s x))) = R g⁻¹ (L g (s y)) := by
    intro k g x
    obtain ⟨y, hy⟩ := hst (g⁻¹ * k * g) x
    refine ⟨y, ?_⟩
    rw [← hy]
    simp only [hLR, hR]
    congr 1
    group
  have hB : ∀ (k g : G) (x : X), ∃ y,
      L k (R g⁻¹ (L g (s x))) = R (k * g)⁻¹ (L (k * g) (s y)) := by
    intro k g x
    obtain ⟨y, hy⟩ := hst (g⁻¹ * k * g) x
    refine ⟨y, ?_⟩
    rw [← hy]
    simp only [hLR, hL, hR]
    congr 1
    group
  obtain ⟨⟨g0, x0⟩, rfl⟩ := hbij.2 p
  obtain ⟨⟨g1, y1⟩, rfl⟩ := hbij.2 q
  obtain ⟨x, hx⟩ := hA (g0 * g1⁻¹)⁻¹ g0 x0
  obtain ⟨y, hy⟩ := hB (g0 * g1⁻¹) g1 y1
  simp only [inv_mul_cancel_right] at hy
  refine ⟨(g0, x, y), ⟨g0 * g1⁻¹, hx, hy⟩, ?_⟩
  rintro ⟨t1, x', y'⟩ ⟨h, h1, h2⟩
  obtain ⟨x'', hx''⟩ := hA h⁻¹ g0 x0
  obtain ⟨y'', hy''⟩ := hB h g1 y1
  have e1 : (g0, x'') = (t1, x') := hbij.1 (hx''.symm.trans h1)
  have e2 : (h * g1, y'') = (t1, y') := hbij.1 (hy''.symm.trans h2)
  simp only [Prod.mk.injEq] at e1 e2
  have hh : h = g0 * g1⁻¹ := by
    rw [e1.1, ← e2.1]; group
  subst hh
  have e3 : (t1, x') = (g0, x) := hbij.1 (h1.symm.trans hx)
  have e4 : (t1, y') = (g0, y) := hbij.1 (h2.symm.trans hy)
  simp only [Prod.mk.injEq] at e3 e4
  rw [e3.1, e3.2, e4.2]

theorem OMA.orig354 (a b : ℂ) (hab : a + b ≠ 0) : IsAnalyticIso (original a b) := by
  have hf : original a b = fun p : ℂ × ℂ => (p.1 + a * p.2, b * p.2 + -p.1) := by
    funext p; simp [original, right, left, line]
  rw [hf]
  refine ⟨by fun_prop, fun q : ℂ × ℂ => (q.1 - a * ((q.1 + q.2) / (a + b)), (q.1 + q.2) / (a + b)),
    by fun_prop, ?_, ?_⟩
  · intro p
    ext <;> simp <;> field_simp <;> ring
  · intro p
    ext <;> simp <;> field_simp <;> ring

theorem OMA.diag354 (a b : ℂ) (hab : a + b ≠ 0) : IsAnalyticIso (diagonal a b) ↔ a ≠ b := by
  have hf : diagonal a b = fun p : ℂ × ℂ × ℂ =>
      (p.1 + a * p.2.1, b * p.2.2 + -p.1, b * p.2.1 + a * p.2.2) := by
    funext p; simp [diagonal, quotientCoordinates, right, left, line]
  rw [hf]
  constructor
  · rintro ⟨_, inv, _, hl, _⟩ hab'
    subst hab'
    have := hl.injective (a₁ := ((-a : ℂ), (1 : ℂ), (-1 : ℂ))) (a₂ := 0) (by ext <;> simp)
    simp at this
  · intro hne
    have hD : a ^ 2 - b ^ 2 ≠ 0 := by
      have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [this]; exact mul_ne_zero (sub_ne_zero.mpr hne) hab
    refine ⟨by fun_prop, fun q : ℂ × ℂ × ℂ =>
      (q.1 - a * ((a * (q.1 + q.2.1) - b * q.2.2) / (a ^ 2 - b ^ 2)),
        (a * (q.1 + q.2.1) - b * q.2.2) / (a ^ 2 - b ^ 2),
        (a * q.2.2 - b * (q.1 + q.2.1)) / (a ^ 2 - b ^ 2)), by fun_prop, ?_, ?_⟩
    · intro p
      ext <;> simp <;> field_simp <;> ring
    · intro p
      ext <;> simp <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_354426.main := by
  refine ⟨OMA.crit354, ?_, ?_, ?_⟩
  · intro z
    exact ⟨((z.1, z.2.2), (0, z.2.1)), by simp [quotientCoordinates]⟩
  · intro p q
    constructor
    · intro h
      simp only [quotientCoordinates, Prod.mk.injEq] at h
      refine ⟨q.2.1 - p.2.1, ?_⟩
      obtain ⟨h1, h2, h3⟩ := h
      ext <;> simp [right, left, h1, h2] <;> first | linear_combination h3 | linear_combination -h3
    · rintro ⟨g, rfl⟩
      simp only [quotientCoordinates, right, left]
      ext <;> simp
  · intro a b hab
    exact ⟨OMA.orig354 a b hab, OMA.diag354 a b hab⟩
