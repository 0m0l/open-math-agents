import Mathlib.Data.List.Basic

/-!
# Termination of Wenzel's single rule

Source: https://termcomp.github.io/tpdb.html?ver=11.6&path=SRS_Standard%2FWenzel_16%2Fababbbabbab-abbabbbababbba.srs.ari
Platform: https://lefttosolve.com/cs/p/srs-one-rule-wenzel
Credit: @thatoneguy006

The symbols a and b are encoded by 0 and 1 respectively.
-/

namespace OMA.S_srs_one_rule_wenzel

/-- One rewrite step of the string rewriting system `R`. -/
def Step {α : Type} (R : List (List α × List α)) (s t : List α) : Prop :=
  ∃ u v l r, (l, r) ∈ R ∧ s = u ++ l ++ v ∧ t = u ++ r ++ v
/-- `R` terminates: no infinite rewrite sequence. -/
def Terminates {α : Type} (R : List (List α × List α)) : Prop :=
  ¬ ∃ f : Nat → List α, ∀ n, Step R (f n) (f (n+1))
def R : List (List (Fin 2) × List (Fin 2)) := [([0,1,0,1,1,1,0,1,1,0,1],[0,1,1,0,1,1,1,0,1,0,1,1,1,0])]

theorem main : Terminates R := by
  sorry

end OMA.S_srs_one_rule_wenzel
