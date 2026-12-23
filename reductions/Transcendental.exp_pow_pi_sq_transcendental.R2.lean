import FormalConjectures.Wikipedia.Transcendental
import Mathlib

/-!
The quadratic pair (z, -z²) at z = πi has exponentials -1 and exp(π²).
If both exponentials were algebraic, only one generator could contribute
to the transcendence degree. The lower bound H2 specializes the theorem
OAI.NumberTheory.Transcendence.schanuel in openai/math at
0a7d702ba75db81ba09de7600adeefcd637588c1, lean/OAI/NumberTheory/Transcendence/Schanuel.lean.
This reduction does not contain that external proof.
-/

namespace OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R2

open IntermediateField

/-- Upper bound for a quadratic pair whose exponentials are both algebraic. -/
def H1 : Prop :=
  ∀ z : ℂ, IsAlgebraic ℚ (Complex.exp z) → IsAlgebraic ℚ (Complex.exp (-(z ^ 2))) →
    Algebra.trdeg ℚ (adjoin ℚ (Set.range ![z, -(z ^ 2)] ∪
      Set.range (Complex.exp ∘ ![z, -(z ^ 2)]))) ≤ ((1 : ℕ) : Cardinal)

/-- Schanuel restricted to independent quadratic pairs. -/
def H2 : Prop :=
  ∀ z : ℂ, LinearIndependent ℚ ![z, -(z ^ 2)] →
    ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range ![z, -(z ^ 2)] ∪
      Set.range (Complex.exp ∘ ![z, -(z ^ 2)])))

lemma quadratic_pair (x : ℝ) (hx : x ≠ 0) :
    LinearIndependent ℚ ![(x : ℂ) * Complex.I, -(((x : ℂ) * Complex.I) ^ 2)] := by
  rw [mul_pow, Complex.I_sq, mul_neg_one, neg_neg, Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  change g 0 • ((x : ℂ) * Complex.I) + g 1 • ((x : ℂ) ^ 2) = 0 at hg
  have h : (((g 1 : ℝ) * x ^ 2 : ℝ) : ℂ) +
      (((g 0 : ℝ) * x : ℝ) : ℂ) * Complex.I = 0 := by
    rw [← hg]
    simp only [Rat.smul_def]
    push_cast
    ring
  have h' : (g 1 : ℝ) * x ^ 2 = 0 ∧ (g 0 : ℝ) * x = 0 := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.zero_re, Complex.add_im, Complex.mul_I_im, zero_add,
      Complex.zero_im] using Complex.ext_iff.mp h
  intro i
  fin_cases i
  · exact_mod_cast (mul_eq_zero.mp h'.2).resolve_right hx
  · exact_mod_cast (mul_eq_zero.mp h'.1).resolve_right (pow_ne_zero 2 hx)

theorem main : H1 → H2 → type_of% @Transcendental.exp_pow_pi_sq_transcendental := by
  intro upper lower h
  have ha : IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * Complex.I)) := by
    rw [Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  have hb : IsAlgebraic ℚ (Complex.exp (-(((Real.pi : ℂ) * Complex.I) ^ 2))) := by
    rw [mul_pow, Complex.I_sq, mul_neg_one, neg_neg, ← Complex.ofReal_pow, ← Complex.ofReal_exp]
    exact IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ) h
  have lim := (lower _ (quadratic_pair Real.pi Real.pi_ne_zero)).trans (upper _ ha hb)
  have : (2 : ℕ) ≤ 1 := by exact_mod_cast lim
  omega

end OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R2
