import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A080866 — shortest edges in Tammes configurations

Source: https://oeis.org/A080866
Credit: @AuroraDysis

The conjectured entries for 15 through 50 points count contacts in the proposed
optimal configurations. We ask for an optimizer realizing each count, since the
source does not assert uniqueness. Chordal distance has the same ordering as
angular distance on the unit sphere.
-/

namespace OMA.S_oeis_a080866

abbrev UnitSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

noncomputable def separation {n : ℕ} (x : Fin n ↪ UnitSphere) : ℝ :=
  sInf {d : ℝ | ∃ i j : Fin n, i < j ∧ dist (x i) (x j) = d}

noncomputable def contactCount {n : ℕ} (x : Fin n ↪ UnitSphere) : ℕ := by
  classical
  exact (Finset.univ.filter (fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ dist (x ij.1) (x ij.2) = separation x)).card

def predictedContacts : List ℕ :=
  [30, 32, 34, 34, 34, 39, 40, 42, 43, 60, 48, 46,
   52, 52, 54, 63, 60, 66, 66, 68, 66, 72, 66, 72,
   76, 78, 81, 85, 82, 88, 84, 91, 89, 120, 96, 102]

theorem main :
    ∀ k : Fin predictedContacts.length, ∃ x : Fin (15 + k.val) ↪ UnitSphere,
      (∀ y : Fin (15 + k.val) ↪ UnitSphere, separation y ≤ separation x) ∧
      contactCount x = predictedContacts.get k := by
  sorry

end OMA.S_oeis_a080866
