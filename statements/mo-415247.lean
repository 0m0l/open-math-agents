import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace OMA.S_mo_415247

/-- A smooth (`C^infty`) atlas of dimension `n` on a topological space `M`, modeling a smooth
`n`-manifold without boundary. -/
structure SmoothAtlas (n : ℕ) (M : Type) [TopologicalSpace M] where
  Idx : Type
  chart : Idx → OpenPartialHomeomorph M (Fin n → ℝ)
  covers : ∀ p : M, ∃ i : Idx, p ∈ (chart i).source
  smooth_transition : ∀ i j : Idx,
    ContDiffOn ℝ (⊤ : ℕ∞) ((chart j) ∘ (chart i).symm)
      ((chart i).target ∩ (chart i).symm ⁻¹' (chart j).source)

/-- Concatenation of coordinates `(Fin m -> R)` and `(Fin n -> R)` into `(Fin (m + n) -> R)`. -/
def finCombine {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) : Fin (m + n) → ℝ :=
  Fin.addCases u v

/-- Splitting of coordinates `(Fin (m + n) -> R)` into `(Fin m -> R) x (Fin n -> R)`. -/
def finSplit {m n : ℕ} (w : Fin (m + n) → ℝ) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (fun a => w (Fin.castAdd n a), fun b => w (Fin.natAdd m b))

/-- `AP` represents the canonical product smooth structure on `M x N` induced by `AM` and `AN`. -/
def IsProductAtlas {m n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (AM : SmoothAtlas m M) (AN : SmoothAtlas n N)
    (AP : SmoothAtlas (m + n) (M × N)) : Prop :=
  ∀ (i : AM.Idx) (j : AN.Idx) (l : AP.Idx),
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Fin (m + n) → ℝ =>
        (AP.chart l) ((AM.chart i).symm (finSplit w).1, (AN.chart j).symm (finSplit w).2))
      ({w : Fin (m + n) → ℝ |
          (finSplit w).1 ∈ (AM.chart i).target ∧ (finSplit w).2 ∈ (AN.chart j).target} ∩
        (fun w : Fin (m + n) → ℝ =>
          ((AM.chart i).symm (finSplit w).1, (AN.chart j).symm (finSplit w).2)) ⁻¹'
            (AP.chart l).source) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Fin (m + n) → ℝ =>
        finCombine ((AM.chart i) ((AP.chart l).symm w).1) ((AN.chart j) ((AP.chart l).symm w).2))
      ((AP.chart l).target ∩
        (AP.chart l).symm ⁻¹' ((AM.chart i).source ×ˢ (AN.chart j).source))

/-- A smooth `k`-dimensional regular foliation on a smooth `n`-manifold `(M, A)`, given by a
covering family of smooth foliated charts `phi : U -> R^k x R^(n - k)` compatible with `A` whose
transition maps have transverse coordinate locally independent of the leaf coordinate. -/
structure SmoothFoliation {n : ℕ} {M : Type} [TopologicalSpace M]
    (A : SmoothAtlas n M) (k : ℕ) where
  Idx : Type
  chart : Idx → OpenPartialHomeomorph M ((Fin k → ℝ) × (Fin (n - k) → ℝ))
  covers : ∀ p : M, ∃ α : Idx, p ∈ (chart α).source
  smooth_from_atlas : ∀ (α : Idx) (i : A.Idx),
    ContDiffOn ℝ (⊤ : ℕ∞) ((chart α) ∘ (A.chart i).symm)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (chart α).source)
  smooth_to_atlas : ∀ (α : Idx) (i : A.Idx),
    ContDiffOn ℝ (⊤ : ℕ∞) ((A.chart i) ∘ (chart α).symm)
      ((chart α).target ∩ (chart α).symm ⁻¹' (A.chart i).source)
  leaf_preserving : ∀ (α β : Idx) (w : (Fin k → ℝ) × (Fin (n - k) → ℝ)),
    w ∈ (chart α).target → (chart α).symm w ∈ (chart β).source →
      ∃ (U : Set (Fin k → ℝ)) (V : Set (Fin (n - k) → ℝ)),
        IsOpen U ∧ IsOpen V ∧ w.1 ∈ U ∧ w.2 ∈ V ∧
        U ×ˢ V ⊆ (chart α).target ∩ (chart α).symm ⁻¹' (chart β).source ∧
        ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y ∈ V,
          ((chart β) ((chart α).symm (x₁, y))).2 = ((chart β) ((chart α).symm (x₂, y))).2

/-- A plaque of `F`: a connected open horizontal slice in a foliated chart of `F`. -/
def IsPlaque {n k : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (F : SmoothFoliation A k) (P : Set M) : Prop :=
  ∃ (α : F.Idx) (U : Set (Fin k → ℝ)) (c : Fin (n - k) → ℝ),
    IsOpen U ∧
    IsConnected U ∧
    U ×ˢ ({c} : Set (Fin (n - k) → ℝ)) ⊆ (F.chart α).target ∧
    P = (F.chart α).symm '' (U ×ˢ ({c} : Set (Fin (n - k) → ℝ)))

/-- Plaque-chain equivalence for a smooth foliation `F`. -/
def PlaqueConnected {n k : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (F : SmoothFoliation A k) (p q : M) : Prop :=
  ∃ (r : ℕ) (P : Fin (r + 1) → Set M),
    (∀ s : Fin (r + 1), IsPlaque F (P s)) ∧
    p ∈ P 0 ∧
    q ∈ P (Fin.last r) ∧
    ∀ s : Fin r, (P s.castSucc ∩ P s.succ).Nonempty

/-- A leaf of a smooth foliation `F`: a plaque-chain equivalence class in `M`. -/
def IsLeaf {n k : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (F : SmoothFoliation A k) (L : Set M) : Prop :=
  ∃ p : M, L = {q : M | PlaqueConnected F p q}

/-- There exist two compact connected smooth manifolds `M` and `N`, each admitting a foliation of
non-trivial dimension, such that every foliation of `M` of non-trivial dimension and every
foliation of `N` of non-trivial dimension has at least one compact leaf, whereas their product
`M x N` admits a foliation of non-trivial dimension without any compact leaf. -/
theorem main :
    ∃ (m n : ℕ)
      (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (AM : SmoothAtlas m M)
      (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (AN : SmoothAtlas n N)
      (AP : SmoothAtlas (m + n) (M × N)),
      IsProductAtlas AM AN AP ∧
      (∃ k : ℕ, 0 < k ∧ k < m ∧ Nonempty (SmoothFoliation AM k)) ∧
      (∃ k : ℕ, 0 < k ∧ k < n ∧ Nonempty (SmoothFoliation AN k)) ∧
      (∀ k : ℕ, 0 < k → k < m → ∀ F : SmoothFoliation AM k,
        ∃ L : Set M, IsLeaf F L ∧ IsCompact L) ∧
      (∀ k : ℕ, 0 < k → k < n → ∀ F : SmoothFoliation AN k,
        ∃ L : Set N, IsLeaf F L ∧ IsCompact L) ∧
      (∃ (k : ℕ) (F : SmoothFoliation AP k),
        0 < k ∧ k < m + n ∧ ∀ L : Set (M × N), IsLeaf F L → ¬ IsCompact L) := by
  sorry

end OMA.S_mo_415247
