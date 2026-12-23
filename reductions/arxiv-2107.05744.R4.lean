import OMAStatements.S_arxiv_2107_05744
import Mathlib

namespace OMA.R_arxiv_2107_05744_R4
open Finset OMA.S_arxiv_2107_05744

/-- Count the missing set and express all its moments by ordered differences. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (GroupPoints p)), S.card = p → IsSidon S →
    ∃ D : Finset (GroupPoints p), (D : Set (GroupPoints p)) = missingDifferences S ∧
      D.card = p ∧ ∀ F : GroupPoints p → ZMod p,
      (∑ z ∈ D, F z) + (∑ x ∈ S, ∑ y ∈ S, F (x-y)) = ∑ z, F z

/-- Vanishing of moments below an index doubles under autocorrelation. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S D : Finset (GroupPoints p)) (k : ℕ),
    (∀ F : GroupPoints p → ZMod p,
      (∑ z ∈ D, F z) + (∑ x ∈ S, ∑ y ∈ S, F (x-y)) = ∑ z, F z) →
    (∀ i j : ℕ, i+j < k → ∑ z ∈ S, z.1^i * z.2^j = 0) →
    ∀ i j : ℕ, i+j < 2*k → i+j < p-1 → ∑ z ∈ D, z.1^i * z.2^j = 0

/-- The large moment index case on the symmetric missing set. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 100000 < p →
    ∀ S D : Finset (GroupPoints p), S.card = p → IsSidon S →
      (D : Set (GroupPoints p)) = missingDifferences S → D.card = p →
      (∀ i j : ℕ, i+j ≤ p/4+20 → ∑ z ∈ D, z.1^i * z.2^j = 0) →
      ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = D

/-- Remaining range of primes and configurations having a nonzero low moment. -/
def H4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (GroupPoints p)), S.card = p → IsSidon S →
    (p ≤ 100000 ∨ ∃ i j : ℕ, i+j ≤ p/8+10 ∧ ∑ z ∈ S, z.1^i * z.2^j ≠ 0) →
    ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = missingDifferences S

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2107_05744.main := by
  intro count double high low p hp S size sid
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,eq,ds,formula⟩ := count p S size sid
  have result : ∃ H : AddSubgroup (GroupPoints p),
      (H : Set (GroupPoints p)) = missingDifferences S := by
    by_cases small : p ≤ 100000 ∨ ∃ i j : ℕ, i+j ≤ p/8+10 ∧ ∑ z ∈ S, z.1^i * z.2^j ≠ 0
    · exact low p S size sid small
    have big : 100000 < p := lt_of_not_ge (fun e => small (.inl e))
    have van (i j : ℕ) (h : i+j < p/8+11) : ∑ z ∈ S, z.1^i * z.2^j = 0 := by
      by_contra ne
      exact small (.inr ⟨i,j,by omega,ne⟩)
    rw [← eq]
    apply high p big S D size sid eq ds
    intro i j h
    exact double p S D _ formula van i j (by omega) (by omega)
  obtain ⟨H,h⟩ := result
  refine ⟨H,h,?_⟩
  change Nat.card ↥(H : Set (GroupPoints p)) = p
  rw [h, ← eq]
  change Nat.card ↥D = p
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, ds]

end OMA.R_arxiv_2107_05744_R4
