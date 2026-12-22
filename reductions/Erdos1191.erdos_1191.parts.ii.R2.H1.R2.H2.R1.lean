import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2

/-!
# Sparse near-scale repetitions imply thinning of Sidon blocks

The first hypothesis isolates the arithmetic input: in every upper block, the
positive differences which also occur in a nearby lower block form a list of
size at most one third of a mark per unit of block index. The second is the
general graph-theoretic operation of thinning a finite Sidon set while avoiding
a list of forbidden positive differences. The loss from that operation is
`2*k+1`; the factor three in `H1` makes this at most `j+1` and therefore costs
exactly one additional power of the block index after squaring.
-/

-- Reduction Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H2.R1 of step Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H2
-- Credit: @EN1AK

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R1

open Finset

/-- Near-scale repeated positive differences have a sparse list in each upper block. -/
def H1 : Prop :=
  ∀ A : ℕ → Finset ℕ,
    (∀ j, A j ⊆ Finset.Ico (2^j) (2^(j+1))) →
    (∀ j, ∀ a ∈ A j, ∀ b ∈ A j, ∀ u ∈ A j, ∀ v ∈ A j,
      a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
    ∀ j, ∃ F : Finset ℕ, F.card ≤ (A j).card * ((j+1)/3) ∧
      ∀ i, j/3 < i → i < j → ∀ a ∈ A i, ∀ b ∈ A i, ∀ u ∈ A j, ∀ v ∈ A j,
        b < a → v < u → a - b = u - v → u - v ∈ F

/-- A finite Sidon set can be thinned through any sufficiently short list of
forbidden positive differences. -/
def H2 : Prop :=
  ∀ (S F : Finset ℕ) (k : ℕ),
    (∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
    F.card ≤ S.card * k →
    ∃ T ⊆ S, S.card ≤ T.card * (2*k+1) ∧
      ∀ a ∈ T, ∀ b ∈ T, b < a → a - b ∉ F

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H2 := by
  intro hSparse hThin A d J hloc hSidon hDense
  choose F hFcard hF using hSparse A hloc hSidon
  choose B hsub hsize hsafe using fun j =>
    hThin (A j) (F j) ((j+1)/3) (hSidon j) (hFcard j)
  refine ⟨B, hsub, ?_, ?_⟩
  · intro j hj
    have hfactor : 2*((j+1)/3)+1 ≤ j+1 := by omega
    have hAj : (A j).card ≤ (B j).card * (j+1) :=
      (hsize j).trans (Nat.mul_le_mul_left _ hfactor)
    calc
      2^j ≤ (A j).card^2 * (j+1)^(2*(d+1)) := hDense j hj
      _ ≤ ((B j).card * (j+1))^2 * (j+1)^(2*(d+1)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAj 2)
      _ = (B j).card^2 * (j+1)^(2*(d+2)) := by
        rw [mul_pow]
        ring_nf
  · intro i j hji hij a ha b hb u hu v hv hba hvu heq
    exact hsafe j u hu v hv hvu
      (hF j i hji hij a (hsub i ha) b (hsub i hb) u (hsub j hu) v (hsub j hv)
        hba hvu heq)

end OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R1
