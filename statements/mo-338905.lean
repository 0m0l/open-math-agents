import Mathlib

/-!
# Noncrossing partitions as geodesic permutations

Source: https://mathoverflow.net/questions/338905
Credit: @romechenko

One further realization of noncrossing partitions is by permutations on
a shortest transposition path from the identity to the long cycle.
Their cycles, including singletons, are the blocks of the partition.
The second clause gives the block-size refinement of the Narayana count.
-/

namespace OMA.S_mo_338905

def IsNoncrossing {n : ℕ} (P : Setoid (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → P.r a c → P.r b d → P.r a b

noncomputable def transpositionLength {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  n - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

def IsGeodesic {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  transpositionLength σ + transpositionLength (σ⁻¹ * finRotate n) = n - 1

noncomputable def blocksOfSize {n : ℕ} (P : Setoid (Fin n)) (j : ℕ) : ℕ :=
  Nat.card {B : Quotient P // Nat.card {i : Fin n // Quotient.mk P i = B} = j}

theorem main :
    (∀ n : ℕ, ∃ e : {σ : Equiv.Perm (Fin n) // IsGeodesic σ} ≃
        {P : Setoid (Fin n) // IsNoncrossing P},
      ∀ σ, (e σ).1 = Equiv.Perm.SameCycle.setoid σ.1) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ), (∑ i : Fin n, (i.val + 1) * m i) = n →
      Nat.card {P : Setoid (Fin n) //
        IsNoncrossing P ∧ ∀ i : Fin n, blocksOfSize P (i.val + 1) = m i} =
          n.factorial / ((n + 1 - ∑ i : Fin n, m i).factorial *
            ∏ i : Fin n, (m i).factorial)) := by
  sorry

end OMA.S_mo_338905
