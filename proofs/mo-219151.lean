import OMAStatements.S_mo_219151
import Mathlib

open MvPolynomial

theorem h4z {n m : ℕ} (q : Fin m → MvPolynomial (Fin (n+1)) ℂ) (x : Fin (n+1) → ℂ) :
    x ∈ zeroLocus ℂ (Ideal.span (Set.range q)) ↔ ∀ j, eval x (q j) = 0 := by
  constructor
  · intro h j
    have := h (q j) (Ideal.subset_span ⟨j, rfl⟩)
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  · intro h p hp
    have hle : Ideal.span (Set.range q) ≤ vanishingIdeal ℂ ({x} : Set (Fin (n+1) → ℂ)) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simpa [MvPolynomial.coe_aeval_eq_eval] using h j
    exact (mem_vanishingIdeal_iff.mp (hle hp)) x rfl

theorem OMA.solution : type_of% @OMA.S_mo_219151.main := by
  intro n m q _
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  constructor
  · intro h i
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [h4z] at hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact absurd ⟨x, hx0, hx⟩ h
  · rintro h ⟨x, hx0, hx⟩
    apply hx0
    funext i
    have := (mem_vanishingIdeal_iff.mp (h i)) x ((h4z q x).mpr hx)
    simpa using this
