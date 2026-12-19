import OMAStatements.S_mo_370425
import Mathlib

/-!
Under hermiticity, `star (star g * f) = star f * g`, so the claim is immediate.
Under positivity, polarisation: the values of `W` on `star (f + c • g) * (f + c • g)` are real
for `c = 1` and `c = I`; expanding them shows that `W (star f * g) + W (star g * f)` is real and
`W (star f * g) - W (star g * f)` is purely imaginary, which is the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370425.main := by
  rintro A _ _ _ _ W (hH | hP) f g
  · rw [← hH, star_mul, star_star]
  · have e : ∀ c : ℂ, W (star (f + c • g) * (f + c • g)) = W (star f * f) + c * W (star f * g)
        + star c * W (star g * f) + star c * c * W (star g * g) := by
      intro c
      simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        map_add, map_smul, smul_eq_mul]
      ring
    have h1 := (hP (f + (1 : ℂ) • g)).2
    have h2 := (hP (f + Complex.I • g)).2
    have ha := (hP f).2
    have hb := (hP g).2
    rw [e] at h1 h2
    simp at h1 h2
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith
