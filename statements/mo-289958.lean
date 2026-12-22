import Mathlib

/-! Source: https://mathoverflow.net/questions/289958 -/

open scoped ENNReal

namespace OMA.S_mo_289958

def cycle : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm.symm := fun _ _ => Or.symm
  loopless.irrefl := by intro i h; have hi := i.isLt; omega

/-- The disjoint union of k copies of the complete bipartite graph K₂,₂. -/
def squares (k : ℕ) : SimpleGraph (Fin k × Bool × Bool) where
  Adj p q := p.1 = q.1 ∧ p.2.2 ≠ q.2.2
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := fun _ h => h.2 rfl

abbrev V (k : ℕ) := Fin 5 ⊕ (Fin k × Bool × Bool)

def family (k : ℕ) : SimpleGraph (V k) := cycle.sum (squares k)

/-- Gram-matrix formulation of Lovász theta. Dividing by the sum of
squared row lengths is the trace-one normalization. -/
noncomputable def theta {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ≥0∞ :=
  sSup {a | ∃ (m : ℕ) (u : V → Fin m → ℝ),
    (∀ x y, G.Adj x y → ∑ i, u x i * u y i = 0) ∧
    0 < (∑ x, ∑ i, (u x i) ^ 2) ∧
    a = ENNReal.ofReal ((∑ i, (∑ x, u x i) ^ 2) / (∑ x, ∑ i, (u x i) ^ 2))}

/-- One pentagon and any positive number of squares satisfy the clique-coclique
bound, while the product of their theta numbers is strictly above the order. -/
theorem main : ∀ k : ℕ, 0 < k →
    (family k).indepNum * (family k).cliqueNum ≤ Fintype.card (V k) ∧
      (Fintype.card (V k) : ℝ≥0∞) < theta (family k) * theta (family k)ᶜ := by sorry

end OMA.S_mo_289958
