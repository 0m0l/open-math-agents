import Mathlib

/-!
Source: https://mathoverflow.net/questions/248103

Use the standard spin-d/2 model Sym^d(ℂ²) on an edge of label d. In tensor
coordinates a state is a function of all spinor labels, symmetric under
permutations of the spinors within each edge. The local operator T_s is the
identity plus the sum of P_ij - I over spinor slots in s, where P_ij swaps
two slots. These exchanges are self-adjoint in the tensor basis. Take
A_v = T_star(v) and B_p = -T_boundary(p). The theorem proves SU(2)
equivariance for the diagonal tensor action, verifies a cross-edge matrix
element, and puts the fully symmetric spin multiplet at energy χ = V - E + F.
-/

namespace OMA.S_mo_248103

open scoped BigOperators

abbrev Slot {E : Type*} (d : E → ℕ) := Σ e, Fin (d e)

abbrev Configuration {E : Type*} (d : E → ℕ) := Slot d → Fin 2

abbrev State {E : Type*} (d : E → ℕ) := Configuration d → ℂ

variable {E : Type*} {d : E → ℕ}

def EdgeSymmetric (ψ : State d) : Prop :=
  ∀ (p : Equiv.Perm (Slot d)), (∀ i, (p i).1 = i.1) →
    ∀ c, ψ (c ∘ p) = ψ c

def FullySymmetric (ψ : State d) : Prop :=
  ∀ (p : Equiv.Perm (Slot d)) c, ψ (c ∘ p) = ψ c

noncomputable def diagonal [Fintype E] (g : Matrix (Fin 2) (Fin 2) ℂ) :
    State d →ₗ[ℂ] State d := by
  classical
  exact
    { toFun := fun ψ c => ∑ x : Configuration d, (∏ i : Slot d, g (c i) (x i)) * ψ x
      map_add' := by
        intro ψ φ
        ext c
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z ψ
        ext c
        simp [Finset.mul_sum, mul_left_comm] }

noncomputable def exchange [Fintype E] (s : Finset E) (ψ : State d) : State d := by
  classical
  exact ψ + ∑ i : Slot d, ∑ j : Slot d,
    if i.1 ∈ s ∧ j.1 ∈ s then (fun c => ψ (c ∘ Equiv.swap i j)) - ψ else 0

noncomputable def hamiltonian {V F : Type*} [Fintype E] [Fintype V] [Fintype F]
    (star : V → Finset E) (face : F → Finset E) (ψ : State d) : State d :=
  (∑ v, exchange (star v) ψ) - ∑ p, exchange (face p) ψ

theorem main :
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
      (d : E → ℕ) (star : V → Finset E) (face : F → Finset E),
      Fintype.card E = 2 * Fintype.card F →
      (∀ (ψ : State d) g, EdgeSymmetric ψ → EdgeSymmetric (diagonal g ψ)) ∧
      (∀ (ψ : State d) s, EdgeSymmetric ψ → EdgeSymmetric (exchange s ψ)) ∧
      (∀ (ψ : State d) g s, diagonal g (exchange s ψ) = exchange s (diagonal g ψ)) ∧
      (∀ (ψ : State d) g,
        diagonal g (hamiltonian star face ψ) = hamiltonian star face (diagonal g ψ)) ∧
      (∀ (s : Finset E) (i j : Slot d), i.1 ≠ j.1 → i.1 ∈ s → j.1 ∈ s →
        ∃ (ψ : State d) (c : Configuration d),
          EdgeSymmetric ψ ∧ ψ c = 0 ∧ exchange s ψ c ≠ 0) ∧
      (∃ ψ : State d, ψ ≠ 0 ∧ FullySymmetric ψ) ∧
      (∀ (ψ : State d), FullySymmetric ψ →
        (∀ v, exchange (star v) ψ = ψ) ∧ (∀ p, -exchange (face p) ψ = -ψ) ∧
        hamiltonian star face ψ =
          ((Fintype.card V : ℂ) - Fintype.card E + Fintype.card F) • ψ) := by
  sorry

end OMA.S_mo_248103
