import OMAStatements.S_arxiv_2004_11704
import Mathlib

-- Problem: explicit solution in the proof of Prop. "Asymptotic activators -- Growth" (arXiv 2004.11704)
-- Credit: @yhay81
-- With k = γλ, F = exp(E/(8γ²)): v = sin(kt)/k · F, v' = F (cos(kt) + ε sin³(kt)/(8γ²k)),
-- and v'' + λ² c v = 0 by sin(2kt) = 2 sin(kt) cos(kt).

open Real OMA.S_arxiv_2004_11704

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_11704.main := by
  intro γ l ε ε' E hγ hl hε hE
  have hk : γ * l ≠ 0 := mul_ne_zero hγ hl
  have hS : ∀ t, HasDerivAt (fun x => sin (γ * l * x)) (cos (γ * l * t) * (γ * l)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (γ * l)).sin
    simpa only [id, mul_one] using this
  have hC : ∀ t, HasDerivAt (fun x => cos (γ * l * x)) (-sin (γ * l * t) * (γ * l)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (γ * l)).cos
    simpa only [id, mul_one, neg_mul] using this
  have hF : ∀ t, HasDerivAt (fun x => exp (E x / (8 * γ ^ 2)))
      (exp (E t / (8 * γ ^ 2)) * (ε t * sin (γ * l * t) ^ 2 / (8 * γ ^ 2))) t :=
    fun t => ((hE t).div_const _).exp
  refine ⟨fun t => exp (E t / (8 * γ ^ 2)) *
      (cos (γ * l * t) + ε t * sin (γ * l * t) ^ 3 / (8 * γ ^ 2 * (γ * l))), ?_, ?_⟩
  · intro t
    have h := ((hS t).div_const (γ * l)).mul (hF t)
    refine h.congr_deriv ?_
    field_simp
  · intro t
    have h := (hF t).mul ((hC t).add (((hε t).mul ((hS t).pow 3)).div_const
      (8 * γ ^ 2 * (γ * l))))
    refine h.congr_deriv ?_
    simp only [c, v, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat,
      show (3 : ℕ) - 1 = 2 from rfl]
    rw [show 2 * γ * l * t = 2 * (γ * l * t) by ring, sin_two_mul]
    field_simp
    ring
