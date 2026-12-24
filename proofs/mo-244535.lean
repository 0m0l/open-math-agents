import OMAStatements.S_mo_244535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244535.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Λ
    let E : Subring ℂ :=
      { carrier := {z : ℂ | ∀ w ∈ Λ, z * w ∈ Λ}
        mul_mem' := fun {x y} hx hy w hw ↦ by rw [mul_assoc]; exact hx _ (hy w hw)
        one_mem' := fun w hw ↦ by simpa using hw
        add_mem' := fun {x y} hx hy w hw ↦ by rw [add_mul]; exact Λ.add_mem (hx w hw) (hy w hw)
        zero_mem' := fun w _ ↦ by simp
        neg_mem' := fun {x} hx w hw ↦ by rw [neg_mul]; exact Λ.neg_mem (hx w hw) }
    refine ⟨E, rfl, fun τ a b c hτ ha hquad hΛ ↦ ?_⟩
    constructor
    · intro w hw
      have hmem : ∀ z : ℂ, z ∈ Λ ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ := fun z ↦ by
        change z ∈ (Λ : Set ℂ) ↔ _; rw [hΛ]; rfl
      obtain ⟨m, n, rfl⟩ := (hmem w).mp hw
      refine (hmem _).mpr ⟨-n * c, m * a - n * b, ?_⟩
      have hsq : (a : ℂ) * τ ^ 2 = -((b : ℂ) * τ) - (c : ℂ) := by linear_combination hquad
      push_cast
      calc (a : ℂ) * τ * ((m : ℂ) + (n : ℂ) * τ)
          = (m : ℂ) * (a : ℂ) * τ + (n : ℂ) * ((a : ℂ) * τ ^ 2) := by ring
        _ = (m : ℂ) * (a : ℂ) * τ + (n : ℂ) * (-((b : ℂ) * τ) - (c : ℂ)) := by rw [hsq]
        _ = -(n : ℂ) * (c : ℂ) + ((m : ℂ) * (a : ℂ) - (n : ℂ) * (b : ℂ)) * τ := by ring
    · intro k heq
      have him := congrArg Complex.im heq
      simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at him
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      exact hτ ((mul_eq_zero.mp him).resolve_left ha0)
  · intro t n f O mul
    refine ⟨dvd_zero _, ?_, ?_, ?_, by ring⟩
    · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2; exact dvd_add h1 h2
    · rintro ⟨a, b⟩ h; exact dvd_neg.mpr h
    · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2
      dsimp only [O, mul] at h1 h2 ⊢
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h2 a1) (dvd_mul_of_dvd_left h1 a2))
        (dvd_mul_of_dvd_right h2 (t * b1))
  · intro Λi z
    constructor
    · intro hz
      have h1 : (1 : ℂ) ∈ Λi := ⟨1, 0, by simp⟩
      simpa using hz 1 h1
    · rintro ⟨m, n, rfl⟩ w ⟨p, q, rfl⟩
      refine ⟨m * p - n * q, m * q + n * p, ?_⟩
      push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (n : ℂ) * (q : ℂ) * hI
  · intro F D V _ _ _ _ _ _ _ _ _ _ _ _ _ d g hDF hV
    have h1 : Module.finrank ℚ D = Module.finrank ℚ F * Module.finrank F D :=
      (Module.finrank_mul_finrank ℚ F D).symm
    have h2 : Module.finrank ℚ V = Module.finrank ℚ D * Module.finrank D V :=
      (Module.finrank_mul_finrank ℚ D V).symm
    rw [hDF] at h1
    rw [h1, hV] at h2
    refine ⟨Module.finrank D V, ?_⟩
    linarith
