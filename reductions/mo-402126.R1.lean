import OMAStatements.S_mo_402126
import Mathlib

namespace OMA.R_mo_402126_R1

open S_mo_402126 (Plane outwardDirection starVelocity starPosition guardianPosition canReunite)
open MeasureTheory
open scoped Interval

-- Credit: @bigdegenenergy.

/-- Exact speed criterion for two antipodal stars. -/
def H1 : Prop :=
  ∀ g : ℝ, canReunite 2 g ↔ 1 < g

/-- Lower speed bound for systems of three or more stars. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ g : ℝ, canReunite n g → (n : ℝ) - 1 ≤ g

/-- For three or more stars, there are feasible speeds arbitrarily close to
`n - 1` from above. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ g : ℝ, canReunite n g ∧ (n : ℝ) - 1 < g ∧ g < ((n : ℝ) - 1) + ε

/-- The exact two-star criterion gives an open ray. For larger systems,
the lower bound is greatest because the approximation hypothesis rules out
any larger lower bound. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_402126.main := by
  intro h1 h2 h3 n hn
  by_cases he : n = 2
  · subst n
    have hset : {g : ℝ | canReunite 2 g} = Set.Ioi (1 : ℝ) := by
      ext g
      exact h1 g
    rw [hset]
    norm_num
    exact isGLB_Ioi
  · have hn' : 3 ≤ n := by omega
    constructor
    · intro g hg
      exact h2 n hn' g hg
    · intro b hb
      by_contra! hlt
      obtain ⟨g, hg, -, hclose⟩ := h3 n hn' (b - ((n : ℝ) - 1)) (sub_pos.mpr hlt)
      have hbg : b ≤ g := hb hg
      linarith

end OMA.R_mo_402126_R1
