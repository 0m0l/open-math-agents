/-
Ilakkuvaselvi Manoharan
Independent Researcher, Naperville, Illinois, USA
ORCID 0009-0008-8073-5416
-/
import Lean

namespace TernaryExitPhase

/-- The residue of the shifted state, with the number of contracting steps. -/
inductive Walk : Nat → Int → Prop where
  | start : Walk 0 0
  | expand {k c} : Walk k c → Walk k ((-c) % 7)
  | contract {k c} : Walk k c → Walk (k + 1) ((5 * c + 3) % 7)

theorem expanding_phase (x y e : Int) (h : 3 * y = 4 * x + 7 * e) :
    y % 7 = (-(x % 7)) % 7 := by
  have hh : y + x = 7 * (y - x - 2 * e) := by omega
  omega

theorem contracting_phase (x y : Int) (h : 3 * y = x + 2) :
    y % 7 = (5 * (x % 7) + 3) % 7 := by omega

theorem first_two_contractions {k c} (walk : Walk k c) :
    (k = 0 → c = 0) ∧
    (k = 1 → c = 3 ∨ c = 4) ∧
    (k = 2 → c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) := by
  induction walk with
  | start => omega
  | @expand k c walk ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [h0 h]
      decide
    · intro h
      rcases h1 h with rfl | rfl <;> decide
    · intro h
      rcases h2 h with rfl | rfl | rfl | rfl <;> decide
  | @contract k c walk ih =>
    obtain ⟨h0, h1, _⟩ := ih
    refine ⟨by omega, ?_, ?_⟩
    · intro h
      rw [h0 (by omega)]
      decide
    · intro h
      rcases h1 (by omega) with rfl | rfl <;> decide

theorem return_requires_three {k : Nat} (walk : Walk k 0) (positive : 0 < k) :
    3 ≤ k := by
  obtain ⟨_, h1, h2⟩ := first_two_contractions walk
  omega

#print axioms expanding_phase
#print axioms contracting_phase
#print axioms first_two_contractions
#print axioms return_requires_three

end TernaryExitPhase
