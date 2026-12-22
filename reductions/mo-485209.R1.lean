import OMAStatements.S_mo_485209

open OMA.S_mo_485209

-- Reduction mo-485209.R1 of Solution to delay differential equation with periodic modulation?
-- Credit: @experimental-penguin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_485209_R1

/-- Existence: the method-of-steps construction `solution` really solves the delay DDE. -/
def H1 : Prop :=
  ∀ (Ω Γ d k : ℝ), 0 < d → Solves Ω Γ d k (solution Ω Γ d k)

/-- Uniqueness: any two solutions agree on the nonnegative half-line. -/
def H2 : Prop :=
  ∀ (Ω Γ d k : ℝ), 0 < d → ∀ f, Solves Ω Γ d k f →
    Set.EqOn f (solution Ω Γ d k) (Set.Ici 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_485209.main := by
  intro h1 h2 Ω Γ d k hd
  unfold H1 at h1
  unfold H2 at h2
  exact ⟨h1 Ω Γ d k hd, h2 Ω Γ d k hd⟩

end OMA.R_mo_485209_R1
