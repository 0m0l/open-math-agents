import Mathlib

open scoped Manifold ContDiff Topology
noncomputable section
namespace OMA.S_mo_234584

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Order k tests are the compact-open tests on the k-fold tangent map. -/
def orderTop {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace W] (I : ModelWithCorners ℝ V W) (M : Type)
    [TopologicalSpace M] [ChartedSpace W M] [IsManifold I ∞ M] (k : ℕ) : TopologicalSpace (M → M) :=
  match k with
  | 0 => TopologicalSpace.generateFrom
      {s | ∃ K U : Set M, IsCompact K ∧ IsOpen U ∧ s = {f | Set.MapsTo f K U}}
  | n+1 => TopologicalSpace.induced (tangentMap I I)
      (orderTop I.tangent (TangentBundle I M) n)
termination_by structural k

abbrev Diff := Diffeomorph I I M M ∞

/-- Compact-open C∞ topology, including order zero. -/
instance diffTopology : TopologicalSpace (Diff I M) :=
  TopologicalSpace.induced (fun f : Diff I M => (f : M → M)) (⨅ k, orderTop I M k)

abbrev base := Diffeomorph.refl I M ∞

variable {M}
/-- The homomorphism must evaluate every representative at x. -/
def Evaluates (x : M) (n : ℕ)
    (φ : π_ (n+1) (Diff I M) (base I M) →* π_ (n+1) M x) : Prop :=
  ∀ p : GenLoop (Fin (n+1)) (Diff I M) (base I M),
    ∃ q : GenLoop (Fin (n+1)) M x, (∀ t, q t = p t x) ∧ φ ⟦p⟧ = ⟦q⟧

abbrev Cyl := Circle × ℝ
abbrev model := (𝓡 1).prod 𝓘(ℝ, ℝ)
abbrev pt : Cyl := (1, 0)


theorem main :
    (∀ {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] (x : M) (n : ℕ),
      ∃ φ : π_ (n+1) (Diff I M) (base I M) →* π_ (n+1) M x, Evaluates I x n φ) ∧
    (¬ CompactSpace Cyl ∧ Nontrivial (π_ 1 (Diff model Cyl) (base model Cyl)) ∧
      ∃ φ : π_ 1 (Diff model Cyl) (base model Cyl) →* π_ 1 Cyl pt,
        Evaluates model pt 0 φ ∧ ∃ a, φ a ≠ 1) := by sorry

end OMA.S_mo_234584
