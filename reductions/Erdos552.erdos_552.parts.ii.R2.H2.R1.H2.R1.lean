import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1
import Mathlib

/-!
# Regular factors and forbidden orders in the quadrilateral versus star problem

A graph with minimum degree close to the square-root bound can be tested for a
spanning factor of a prescribed even degree. At that degree the possible orders
fall into a half-open interval between two squares. H1 poses the factor problem.
H2 asks for a missing order in arbitrarily high degree intervals. The latter
condition is also necessary, by saturation and degree monotonicity.

Lean formalization by @tharunekam.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1

open SimpleGraph

/-- Near the square-root bound, extract a spanning regular subgraph of the
largest even degree at most one below the guaranteed minimum degree. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], ¬ (cycleGraph 4).IsContained G →
      (∀ v, N.sqrt ≤ G.degree v + c) →
      ∃ F : SimpleGraph (Fin N), F ≤ G ∧
        ∀ [DecidableRel F.Adj] (v : Fin N), F.degree v = 2 * ((N.sqrt - c - 1) / 2)

/-- For arbitrarily large even degrees, some order in the indicated interval
forces a quadrilateral in every regular graph of that degree. -/
def H2 : Prop :=
  ∀ c K : ℕ, ∃ k : ℕ, K ≤ k ∧ k % 2 = 0 ∧ ∃ N : ℕ,
    (k + c + 1) ^ 2 ≤ N ∧ N < (k + c + 3) ^ 2 ∧
      ∀ (F : SimpleGraph (Fin N)) [DecidableRel F.Adj],
        (∀ v, F.degree v = k) → (cycleGraph 4).IsContained F

/-- An even degree is prescribed at exactly the orders between these squares. -/
theorem degree_interval {N c k : ℕ} (large : c + 1 ≤ N.sqrt) (even : k % 2 = 0) :
    2 * ((N.sqrt - c - 1) / 2) = k ↔
      (k + c + 1) ^ 2 ≤ N ∧ N < (k + c + 3) ^ 2 := by
  have upper : N < (k + c + 3) ^ 2 ↔ N.sqrt < k + c + 3 := by
    have cut := Nat.le_sqrt' (m := k + c + 3) (n := N)
    omega
  rw [← Nat.le_sqrt', upper]
  omega

/-- Saturating a regular graph shows that the missing-order condition is
necessary for the parent statement. This direction needs no factor theorem. -/
theorem necessary
    (complete : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1.H1)
    (deficient : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1.H2) : H2 := by
  classical
  intro c K
  obtain ⟨N, room, sparse⟩ := deficient (c + K + 3)
  let k := 2 * ((N.sqrt - c - 1) / 2)
  have even : k % 2 = 0 := by dsimp [k]; omega
  have band := (degree_interval (N := N) (c := c) (k := k) (by omega) even).mp rfl
  refine ⟨k, by dsimp [k]; omega, even, N, band.1, band.2, ?_⟩
  intro F _ regular
  by_contra free
  obtain ⟨S, sub, hS, saturated⟩ := complete N F free
  obtain ⟨v, hv⟩ := sparse S hS saturated
  have mono : F.degree v ≤ S.degree v := F.degree_le_of_le sub
  have degree := regular v
  dsimp [k] at degree
  omega

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1.H2 := by
  classical
  intro extract obstruct c
  obtain ⟨B, factor⟩ := extract c
  obtain ⟨k, hk, even, N, lo, hi, force⟩ := obstruct c B
  have room : k + c + 1 ≤ N.sqrt := Nat.le_sqrt'.mpr lo
  have bound := Nat.sqrt_le_self N
  have eq := (degree_interval (N := N) (c := c) (k := k) (by omega) even).mpr ⟨lo, hi⟩
  refine ⟨N, by omega, ?_⟩
  intro G _ free _
  by_contra! all
  obtain ⟨F, sub, regular⟩ := factor N (by omega) G free (fun v => Nat.le_of_lt (all v))
  exact free ((force F (fun v => (regular v).trans eq)).trans (IsContained.of_le sub))

end OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1
