import Mathlib
/-! # A fiber bundle of the Euclidean space over an orbifold
https://mathoverflow.net/questions/352829 -/
namespace OMA.S_mo_352829
abbrev G := Bool
def act (g : G) (x : ℝ) := if g then -x else x
def diag (g : G) (z : ℝ × G) := (act g z.1, xor g z.2)
def q (z : ℝ × G) := act z.2 z.1
def b (x : ℝ) : Set.Ici (0 : ℝ) := ⟨|x|, by exact abs_nonneg x⟩
theorem main :
    (∀ g h x, act (xor g h) x = act g (act h x)) ∧
    (∀ g z, diag g z = z → g = false) ∧
    Topology.IsQuotientMap q ∧ Topology.IsQuotientMap b ∧
    (∀ z w, q z = q w ↔ ∃ g, diag g z = w) ∧
    (∀ x y, b x = b y ↔ ∃ g, act g x = y) ∧
    (∀ z, b (q z) = b z.1) ∧
    (∀ i : G, ContDiff ℝ ⊤ (fun x : ℝ => q (x,i))) ∧
    CompactSpace G ∧ Nontrivial G := by sorry
end OMA.S_mo_352829
