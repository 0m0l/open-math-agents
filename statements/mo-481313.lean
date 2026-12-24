import Mathlib

namespace OMA.S_mo_481313

/-- The unitary group `U(n)` acting on `ℂⁿ` preserves the real inner product `g(u, v) = Re ⟨u, v⟩`,
commutes with the complex structure `J(u) = i u`, and preserves the non-degenerate alternating
2-form `ω(u, v) = g(J u, v)`. -/
theorem main :
    ∀ (n : ℕ),
      let g : (Fin n → ℂ) → (Fin n → ℂ) → ℝ :=
        fun u v => ∑ i : Fin n, (u i * starRingEnd ℂ (v i)).re
      let J : (Fin n → ℂ) → (Fin n → ℂ) :=
        fun u i => Complex.I * u i
      let ω : (Fin n → ℂ) → (Fin n → ℂ) → ℝ :=
        fun u v => g (J u) v
      (∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (u v : Fin n → ℂ),
        g (U.1.mulVec u) (U.1.mulVec v) = g u v) ∧
      (∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (u : Fin n → ℂ),
        U.1.mulVec (J u) = J (U.1.mulVec u)) ∧
      (∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (u v : Fin n → ℂ),
        ω (U.1.mulVec u) (U.1.mulVec v) = ω u v) ∧
      (∀ u : Fin n → ℂ, ω u u = 0) ∧
      (∀ u : Fin n → ℂ, (∀ v : Fin n → ℂ, ω u v = 0) → u = 0) := by
  sorry

end OMA.S_mo_481313
