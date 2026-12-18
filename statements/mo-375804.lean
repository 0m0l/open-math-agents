import Mathlib

namespace OMA.S_mo_375804

open Metric Topology Filter InnerProductSpace

def SuperharmonicOn {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  LowerSemicontinuousOn w U ∧
    ∀ (V : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen V → closure V ⊆ U → IsCompact (closure V) →
        ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
          HarmonicContOnCl h V → (∀ x ∈ frontier V, h x ≤ w x) → ∀ x ∈ V, h x ≤ w x

def IsLocalBarrier {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ρ > 0, SuperharmonicOn w (Ω ∩ ball 0 ρ) ∧
    (∀ x ∈ Ω ∩ ball 0 ρ, 0 < w x) ∧ Tendsto w (𝓝[Ω] 0) (𝓝 0)

theorem main :
    ∀ (n : ℕ) (hn : 3 ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω →
      (∃ a m r : ℝ, 0 < a ∧ 0 < m ∧ 0 < r ∧
        ∀ x ∈ Ω ∩ ball 0 r,
          x ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ <
            a * (Real.sqrt (∑ i : Fin (n - 1), (x (Fin.castLE (Nat.sub_le n 1) i)) ^ 2)) ^ (1 / m)) →
      ∃ w, IsLocalBarrier w Ω := by
  sorry

end OMA.S_mo_375804
