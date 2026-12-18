import OMAStatements.S_mo_236384
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236384.main) := by
  intro H
  let s : ℂ × ℂ → ℂ × ℂ := fun x => (star x.2, star x.1)
  let a : ℂ × ℂ := (Complex.I, -Complex.I)
  have h1 : ∀ x, s (s x) = x := fun x => by simp [s]
  have h2 : ∀ x y, s (x + y) = s x + s y := fun x y => by
    ext <;> simp [s]
  have h3 : ∀ x y, s (x * y) = s y * s x := fun x y => by
    ext <;> simp [s, mul_comm]
  have h4 : ∀ (c : ℂ) x, s (c • x) = star c • s x := fun c x => by
    ext <;> simp [s]
  have h5 : ∀ x, ‖s x‖ = ‖x‖ := fun x => by
    simp only [s, Prod.norm_def, norm_star]
    exact max_comm _ _
  have ha : s a = a := by
    ext <;> simp [s, a]
  obtain ⟨φ, -, -⟩ := H (ℂ × ℂ) s h1 h2 h3 h4 h5 a ha
  have hempty : ∀ t : ℝ, t ∉ spectrum ℝ a := by
    intro t ht
    rw [spectrum.mem_iff] at ht
    apply ht
    rw [Algebra.algebraMap_eq_smul_one, Prod.isUnit_iff]
    constructor
    · apply isUnit_iff_ne_zero.2
      intro h
      have := congrArg Complex.im h
      simp [a] at this
    · apply isUnit_iff_ne_zero.2
      intro h
      have := congrArg Complex.im h
      simp [a] at this
  have hsub : ∀ f g : C(spectrum ℝ a, ℂ), f = g := fun f g => by
    ext x
    exact absurd x.2 (hempty x.1)
  have e1 : φ 1 = 1 := φ.map_one
  have e0 : φ 0 = 0 := φ.map_zero
  have e := congrArg φ (hsub 1 0)
  exact one_ne_zero (e1.symm.trans (e.trans e0))
