import OMAReductions.R_mo_294150_R1

/-!
Split `mo-294150.R1.H2` (`m < n`) into:
- `H1`: zero-dimensional base (`m = 0`).
- `H2`: positive-dimensional base (`1 ≤ m`).
-/

namespace OMA.R_mo_294150_R1_H2_R1

open Filter Topology
open OMA.S_mo_294150 (ClosedRiemannian Alexandrov BundlesOver)

/-- Zero-dimensional Riemannian base (`m = 0`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (k : ℝ), 0 < n →
    ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ClosedRiemannian 0 Y →
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
        [∀ i, Nonempty (X i)],
        (∀ i, Alexandrov n k (X i)) →
        Tendsto (fun i => GromovHausdorff.ghDist (X i) Y) atTop (𝓝 0) →
        ∀ᶠ i in atTop, BundlesOver (X i) Y

/-- Positive-dimensional Riemannian base (`1 ≤ m`). -/
def H2 : Prop :=
  ∀ (n m : ℕ) (k : ℝ), 1 ≤ m → m < n →
    ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ClosedRiemannian m Y →
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
        [∀ i, Nonempty (X i)],
        (∀ i, Alexandrov n k (X i)) →
        Tendsto (fun i => GromovHausdorff.ghDist (X i) Y) atTop (𝓝 0) →
        ¬ (m = 1 ∧ Nonempty (Y ≃ₜ AddCircle (1 : ℝ)) ∧
          ∀ᶠ i in atTop, ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
            Nonempty (X i ≃ₜ ((Fin n → ℝ) ⧸
              (AddSubgroup.pi Set.univ (fun _ : Fin n => AddSubgroup.zmultiples (1 : ℝ))).map
                e.toLinearEquiv.toAddEquiv.toAddMonoidHom))) →
        ∀ᶠ i in atTop, BundlesOver (X i) Y

theorem main : H1 → H2 → OMA.R_mo_294150_R1.H2 := by
  intro h1 h2 n m k hmn Y _ _ _ hY X _ _ _ hX hlim hnot
  cases m with
  | zero => exact h1 n k hmn Y hY X hX hlim
  | succ m => exact h2 n (m + 1) k (Nat.succ_pos m) hmn Y hY X hX hlim hnot

end OMA.R_mo_294150_R1_H2_R1
