import Mathlib

namespace OMA.S_e_freezetag_ratio

abbrev Vec := ℝ × ℝ

noncomputable def sqV (x : Vec) : ℝ := x.1 ^ 2 + x.2 ^ 2

noncomputable def travel (x y : Vec) : ℝ :=
  Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)

/-- One awake robot at x can wake exactly the sleepers in S within time T.
The first visit consumes a single edge. The two robots then available at
that visit receive disjoint sets of remaining indices and the same deadline.
An empty branch costs zero. Indices at equal positions remain distinct. -/
inductive Wake {n : ℕ} (p : Fin n → Vec) : Vec → Finset (Fin n) → ℝ → Prop where
  | done {x : Vec} {T : ℝ} (ht : 0 ≤ T) : Wake p x ∅ T
  | visit {x : Vec} {S : Finset (Fin n)} {T : ℝ}
      (i : Fin n) (hi : i ∈ S) (A B : Finset (Fin n)) (t : ℝ)
      (hd : Disjoint A B) (hu : A ∪ B = S.erase i)
      (ht : travel x (p i) + t ≤ T)
      (ha : Wake p (p i) A t) (hb : Wake p (p i) B t) : Wake p x S T

/-- A uniform bound for the Euclidean freeze-tag wake-up ratio in the unit disk. -/
theorem main : ∀ (n : ℕ) (p : Fin n → Vec), (∀ i, sqV (p i) ≤ 1) →
    Wake p (0, 0) Finset.univ (41 / 10) := by sorry

end OMA.S_e_freezetag_ratio
