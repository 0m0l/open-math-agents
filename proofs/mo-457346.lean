import OMAStatements.S_mo_457346

/-!
Source: https://mathoverflow.net/questions/457346
Credit: @Kay0k1

One-dimensional linear Bellman equation over an arbitrary nonempty index set A
with bounded nonnegative diffusion coefficients a : A → ℝ and Lipschitz
forcing f : ℝ → ℝ (not assumed differentiable). For the quadratic-in-space
ansatz u(x, t) = c * x^2 + d * x + g(t) with c > 0 and g'(t) = f(t) - 2*c*sup_ν a(ν):
1. u satisfies the exact Bellman PDE u_t(x,t) + sup_{ν ∈ A} (a ν * u_{xx}(x,t)) = f(t).
2. u_t is K-Lipschitz in t (hence continuous) whenever f is K-Lipschitz.
3. u_{xx} is globally constant equal to 2*c (hence continuous), giving classical C^{2,1} regularity.
Scope: spatially quadratic solutions with constant-coefficient operators over arbitrary A,
not general multidimensional viscosity solutions with variable coefficients.
-/

open OMA.S_mo_457346

theorem OMA.solution : type_of% @OMA.S_mo_457346.main := by
  intro A _ a ha_nn ha_bdd c d hc f g K hf_lip hg u
  have hdx (t : ℝ) : deriv (fun y => u y t) = fun x => 2 * c * x + d := by
    funext x
    apply HasDerivAt.deriv
    show HasDerivAt (fun y => c * y ^ 2 + d * y + g t) (2 * c * x + d) x
    convert ((((hasDerivAt_id' x).pow 2).const_mul c).add
      ((hasDerivAt_id' x).const_mul d)).add_const (g t) using 1 <;>
      first | rfl | (push_cast; ring)
  have hdxx (t x : ℝ) : deriv (deriv (fun y => u y t)) x = 2 * c := by
    rw [hdx]
    simpa using (((hasDerivAt_id' x).const_mul (2 * c)).add_const d).deriv
  have hdt (x t : ℝ) : deriv (u x) t = f t - 2 * c * ⨆ ν, a ν := by
    apply HasDerivAt.deriv
    show HasDerivAt (fun s => c * x ^ 2 + d * x + g s) (f t - 2 * c * ⨆ ν, a ν) t
    simpa using (hg t).const_add (c * x ^ 2 + d * x)
  have hsup : (⨆ ν, a ν * (2 * c)) = 2 * c * ⨆ ν, a ν := by
    have h2c : 0 ≤ 2 * c := by linarith
    have h1 : (⨆ ν, a ν * (2 * c)) = (⨆ ν, a ν) * (2 * c) := by
      have hbd : BddAbove (Set.range fun ν => a ν * (2 * c)) := by
        rcases ha_bdd with ⟨M, hM⟩
        refine ⟨M * (2 * c), ?_⟩
        rintro _ ⟨ν, rfl⟩
        exact mul_le_mul_of_nonneg_right (hM ⟨ν, rfl⟩) h2c
      apply le_antisymm
      · apply ciSup_le
        intro ν
        exact mul_le_mul_of_nonneg_right (le_ciSup ha_bdd ν) h2c
      · by_cases hpos : 0 < 2 * c
        · rw [← le_div_iff₀ hpos]
          apply ciSup_le
          intro ν
          rw [le_div_iff₀ hpos]
          exact le_ciSup hbd ν
        · have : 2 * c = 0 := by linarith
          simp [this]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x t
    rw [hdt]
    simp_rw [hdxx]
    rw [hsup]
    ring
  · intro x
    have hfun : (fun t => deriv (u x) t) = fun t => f t - 2 * c * ⨆ ν, a ν := by
      funext t; exact hdt x t
    rw [hfun]
    intro t s
    simpa [edist_eq_enorm_sub, sub_sub_sub_cancel_right] using hf_lip t s
  · intro t
    have hfun : (fun x => deriv (deriv (fun y => u y t)) x) = fun _ => 2 * c := by
      funext x; exact hdxx t x
    rw [hfun]
    exact continuous_const
