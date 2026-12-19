import Mathlib

/-!
# On point sets with many distinct distances

Source: https://mathoverflow.net/questions/269997
Credit: @Aryan-Poonacha

The author asks: Must P contain a subset of points P' of size Ω(n) so that
the segments with endpoints in P' have all distinct distances?
Cosmin Pohoata (2017-05-17) suggested the negative answer and cited Dubickas,
Schoen, Silva and Šarka (2013). There was no accepted answer on 2026-11-29 UTC.
The proof here independently constructs planar counterexamples. The later
questions about collinearity restrictions and two-dimensional obstructions
are omitted. Points are indexed injectively in the Euclidean complex plane.
-/

namespace OMA.S_mo_269997

open Sym2

def segmentsAt {I : Type} (p : I → ℂ) (d : ℝ) : Set (Sym2 I) :=
  {e | ∃ a b, a ≠ b ∧ dist (p a) (p b) = d ∧ e = s(a,b)}

theorem main : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (I : Type) [Fintype I] (p : I → ℂ),
    Function.Injective p → N ≤ Fintype.card I →
    (∀ d, (segmentsAt p d).ncard ≤ 5) →
    ∃ Q : Finset I, c * Fintype.card I ≤ (Q.card : ℝ) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ a' ∈ Q, ∀ b' ∈ Q, a ≠ b → a' ≠ b' →
        dist (p a) (p b) = dist (p a') (p b') → s(a,b) = s(a',b') := by
  sorry

end OMA.S_mo_269997
