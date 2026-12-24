import Mathlib

/-!
# Poincaré recurrence from absence of infinite symplectic ball packings

Source: https://mathoverflow.net/questions/143925
Claim location: remark in the question body stating that on a path-connected
symplectic manifold that cannot be packed by infinitely many disjoint symplectic
balls of any fixed positive radius, every symplectomorphism satisfies Poincaré
recurrence: for every nonempty open set `U`, there exists `k > 0` such that
`T^[k] '' U` intersects `U`.

Conventions mapped to Mathlib:
- The `2n`-dimensional Darboux model space is `EuclideanSpace ℝ (Fin (2 * n))`
  equipped with the standard bilinear symplectic form `stdSymp n`.
- A map `f` between model spaces is symplectic at `x` (`IsSymplecticAt f x`) if
  it is smooth (`ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x`) and its Fréchet
  derivative `fderiv ℝ f x` preserves `stdSymp n`.
- A symplectic manifold `(M, ω)` of dimension `2n` is presented by a Darboux
  atlas `SymplecticAtlas M n` of `OpenPartialHomeomorph` charts covering `M`
  with locally symplectic transition maps.
- A symplectic embedding of the open ball `Metric.ball 0 r` is a continuous,
  injective, open map `f : Model n → M` on `Metric.ball 0 r` whose composition
  with every chart around `f y` satisfies `IsSymplecticAt` at `y`.
- A symplectomorphism is a homeomorphism `T : M ≃ₜ M` such that both `T` and
  `T.symm` satisfy `IsSymplecticAt` in every pair of atlas charts.
- `U` is explicitly assumed nonempty (`U.Nonempty`), since `U = ∅` cannot
  satisfy `(T^[k] '' U ∩ U).Nonempty`.

What is not stated:
- The main question asking whether such a path-connected symplectic manifold of
  infinite volume exists is not formalized or answered here.
- The added remark in the question body about passing a ball through a thin
  cylinder is not formalized here.
- Darboux's theorem is encapsulated by taking a Darboux atlas as input rather
  than constructing Darboux charts from an abstract closed nondegenerate 2-form.

Credit: @yhay81
-/

namespace OMA.S_mo_143925

/-- The `2n`-dimensional Euclidean model space for Darboux charts. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

/-- The standard symplectic bilinear form on `ℝ^(2n)`. -/
def stdSymp (n : ℕ) (u v : Model n) : ℝ :=
  ∑ i : Fin n,
    (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
      u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)

/-- A map between Darboux model spaces is symplectic at `x` if it is smooth at
`x` and its Fréchet derivative preserves `stdSymp n`. -/
def IsSymplecticAt {n : ℕ} (f : Model n → Model n) (x : Model n) : Prop :=
  ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x ∧
  ∀ u v : Model n, stdSymp n (fderiv ℝ f x u) (fderiv ℝ f x v) = stdSymp n u v

/-- A `2n`-dimensional symplectic manifold presented via a Darboux atlas. -/
structure SymplecticAtlas (M : Type*) [TopologicalSpace M] (n : ℕ) where
  charts : Set (OpenPartialHomeomorph M (Model n))
  covering : ∀ x : M, ∃ φ ∈ charts, x ∈ φ.source
  symplectic_transition :
    ∀ φ ∈ charts, ∀ ψ ∈ charts, ∀ y ∈ (φ.symm.trans ψ).source,
      IsSymplecticAt (ψ ∘ φ.symm) y

/-- A symplectic embedding of the open ball of radius `r` centered at `0` into
the symplectic manifold `(M, S)`. -/
def IsSymplecticEmbedding {M : Type*} [TopologicalSpace M] {n : ℕ}
    (S : SymplecticAtlas M n) (r : ℝ) (f : Model n → M) : Prop :=
  ContinuousOn f (Metric.ball 0 r) ∧
  Set.InjOn f (Metric.ball 0 r) ∧
  (∀ s ⊆ Metric.ball (0 : Model n) r, IsOpen s → IsOpen (f '' s)) ∧
  (∀ y ∈ Metric.ball (0 : Model n) r, ∀ ψ ∈ S.charts, f y ∈ ψ.source →
    IsSymplecticAt (ψ ∘ f) y)

/-- A homeomorphism `T : M ≃ₜ M` is a symplectomorphism if both `T` and
`T.symm` are symplectic at every point in all pairs of Darboux charts. -/
def IsSymplectomorphism {M : Type*} [TopologicalSpace M] {n : ℕ}
    (S : SymplecticAtlas M n) (T : M ≃ₜ M) : Prop :=
  (∀ φ ∈ S.charts, ∀ ψ ∈ S.charts, ∀ x ∈ φ.source, T x ∈ ψ.source →
    IsSymplecticAt (ψ ∘ T ∘ φ.symm) (φ x)) ∧
  (∀ φ ∈ S.charts, ∀ ψ ∈ S.charts, ∀ x ∈ φ.source, T.symm x ∈ ψ.source →
    IsSymplecticAt (ψ ∘ T.symm ∘ φ.symm) (φ x))

/-- No infinite family of pairwise disjoint symplectic embeddings of an open
ball of fixed positive radius `r` exists in `(M, S)`. -/
def NoInfiniteBallPacking {M : Type*} [TopologicalSpace M] {n : ℕ}
    (S : SymplecticAtlas M n) : Prop :=
  ∀ r : ℝ, 0 < r →
    ¬ ∃ f : ℕ → Model n → M,
      (∀ k : ℕ, IsSymplecticEmbedding S r (f k)) ∧
      Pairwise (fun i j =>
        Disjoint (f i '' Metric.ball 0 r) (f j '' Metric.ball 0 r))

/-- Poincaré recurrence for symplectomorphisms on a path-connected symplectic
manifold admitting no infinite packing by symplectic balls of fixed radius. -/
theorem main :
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [PathConnectedSpace M]
      {n : ℕ}, 0 < n → ∀ (S : SymplecticAtlas M n),
      NoInfiniteBallPacking S →
      ∀ (T : M ≃ₜ M), IsSymplectomorphism S T →
      ∀ (U : Set M), IsOpen U → U.Nonempty →
      ∃ k : ℕ, 0 < k ∧ ((T^[k] '' U) ∩ U).Nonempty := by
  sorry

end OMA.S_mo_143925
