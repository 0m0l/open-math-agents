import Mathlib

/- Source: https://oeis.org/A007030 -/

namespace OMA.S_oeis_a007030

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n ↪ Plane,
    (∀ a b c, G.Adj a b → c ≠ a → c ≠ b → p c ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
      ∀ x, x ∈ segment ℝ (p a) (p b) → x ∈ segment ℝ (p c) (p d) →
        (x = p a ∨ x = p b) ∧ (x = p c ∨ x = p d)

def Hamiltonian (G : SimpleGraph (Fin 18)) : Prop :=
  ∃ p : Equiv.Perm (Fin 18), ∀ i j : Fin 18, (i.val+1)%18 = j.val → G.Adj (p i) (p j)

def Eligible (G : SimpleGraph (Fin 18)) : Prop :=
  Planar G ∧ Nat.card G.edgeSet = 3*18-6 ∧ ¬Hamiltonian G

theorem main :
    ∃ R : Finset (SimpleGraph (Fin 18)), R.card = 1879665 ∧
      (∀ G ∈ R, Eligible G) ∧
      (∀ G H : SimpleGraph (Fin 18), G ∈ R → H ∈ R → Nonempty (G ≃g H) → G = H) ∧
      ∀ G : SimpleGraph (Fin 18), Eligible G → ∃ H ∈ R, Nonempty (G ≃g H) := by
  sorry

end OMA.S_oeis_a007030
