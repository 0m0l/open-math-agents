import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1

/-!
# Repairing an ordinary Sidon set before reduction modulo `M`

An ordinary Sidon set in `[0,M)` can acquire new sum coincidences modulo `M`.
These occur when two positive differences add to `M`. Record the endpoints of
the smaller difference of each such pair in `F`, including ties when `M` is even.
Deleting the upper endpoint of each recorded difference costs at most `F.card`
marks. The remaining existence question concerns only differences of integers.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2

/-- A cyclic Sidon set can retain all but at most one mark per recorded pair. -/
def H1 : Prop :=
  ∀ (M : ℕ) (A : Finset ℕ) (F : Finset (ℕ × ℕ)),
    (∀ a ∈ A, a < M) → IsSidon (A : Set ℕ) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      b < a → d < c → a - b ≤ c - d → (a - b) + (c - d) = M → (a, b) ∈ F) →
    ∃ S : Finset (ZMod M), IsSidon (S : Set (ZMod M)) ∧ A.card ≤ S.card + F.card

/-- Ordinary Sidon sets with few complementary differences at near-square scale. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ M : ℕ, 0 < M ∧ M ≤ m ^ 2 ∧ ∃ (A : Finset ℕ) (F : Finset (ℕ × ℕ)),
      (∀ a ∈ A, a < M) ∧ IsSidon (A : Set ℕ) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        b < a → d < c → a - b ≤ c - d → (a - b) + (c - d) = M → (a, b) ∈ F) ∧
      (m : ℝ) - (m : ℝ) ^ ε ≤ (A.card : ℝ) - (F.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1.H2 := by
  intro repair construct ε hε
  obtain ⟨K, hK⟩ := construct ε hε
  refine ⟨K, fun m hm ↦ ?_⟩
  obtain ⟨M, hM, hMm, A, F, hbound, hSidon, hcover, hsize⟩ := hK m hm
  obtain ⟨S, hS, hloss⟩ := repair M A F hbound hSidon hcover
  refine ⟨M, hM, hMm, S, hS, hsize.trans ?_⟩
  have hcard : (A.card : ℝ) ≤ (S.card : ℝ) + (F.card : ℝ) := by exact_mod_cast hloss
  linarith

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2
