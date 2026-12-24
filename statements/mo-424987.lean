import Mathlib

/-!
# Type F_n and quasi-isometry with highly connected space

Source: https://mathoverflow.net/questions/424987

For a finitely generated group `G` and an integer `n ≥ 1`, is `G` being of type `F_n` equivalent
to `G` being quasi-isometric to an `(n - 1)`-connected geodesic metric space?

Conventions and equivalences:
* A group `G` is of type `F_n` if it admits a classifying space `K(G, 1)` (a CW-complex with
  fundamental group `G` and contractible universal cover) with finite `n`-skeleton.
  - Type `F_1` is equivalent to `G` being finitely generated (`Group.FG G`).
  - For every `n ≥ 2`, by Wall (1965) / Brown (*Cohomology of Groups*, Prop. VIII.7.1) /
    Geoghegan (*Topological Methods in Group Theory*, Thm. 7.2.21), `G` is of type `F_n` if and
    only if `G` is finitely presented (`IsFinitelyPresented G`) and of type `FP_n`
    (`IsTypeFP n G`, i.e., the trivial `ℤ[G]`-module `ℤ` admits a resolution
    `P_n → P_{n-1} → ⋯ → P_0 → ℤ → 0` by finitely generated projective `ℤ[G]`-modules).
* For a finite generating set `S : Finset G`, `wordDist S g h` is the standard word metric on `G`
  with respect to `S ∪ S⁻¹`.
* A metric space `Y` is a geodesic metric space (`IsGeodesicSpace Y`) if every pair of points
  `x, y : Y` is joined by an isometric embedding `[0, dist x y] → Y`.
* A topological space `Y` is `m`-connected (`IsKConnected m Y`) if `Y` is nonempty and for every
  `0 ≤ k ≤ m`, every continuous map from the unit `k`-sphere in `ℝ^{k+1}` to `Y` extends to a
  continuous map from the closed unit `(k + 1)`-ball to `Y`.
-/

namespace OMA.S_mo_424987

/-- Word-length distance in `ℕ` on a group `G` with respect to a finite generating set `S`
(symmetrized to `S ∪ S⁻¹`). -/
noncomputable def wordDistNat {G : Type*} [Group G] (S : Finset G) (g h : G) : ℕ :=
  sInf {k : ℕ | ∃ l : List G, l.length = k ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ g * l.prod = h}

/-- Real-valued word metric on `G` with respect to a finite generating set `S`. -/
noncomputable def wordDist {G : Type*} [Group G] (S : Finset G) (g h : G) : ℝ :=
  (wordDistNat S g h : ℝ)

/-- `Y` is a geodesic metric space: any two points `x, y : Y` are joined by an isometric
embedding of `[0, dist x y]`. -/
def IsGeodesicSpace (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ x y : Y, ∃ γ : ℝ → Y,
    γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ dist x y → 0 ≤ t → t ≤ dist x y → dist (γ s) (γ t) = |s - t|

/-- `Y` is `m`-connected: `Y` is nonempty and every continuous map `S^k → Y` (`0 ≤ k ≤ m`)
extends continuously to `D^{k+1} → Y`. -/
def IsKConnected (m : ℕ) (Y : Type*) [TopologicalSpace Y] : Prop :=
  Nonempty Y ∧
    ∀ k : ℕ, k ≤ m →
      ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y),
        ∃ F : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y),
          ∀ (x : EuclideanSpace ℝ (Fin (k + 1)))
            (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1),
            F ⟨x, Metric.sphere_subset_closedBall hx⟩ = f ⟨x, hx⟩

/-- `(G, wordDist S)` is quasi-isometric to the metric space `(Y, dist)`. -/
def IsQuasiIsometric {G : Type*} [Group G] (S : Finset G) (Y : Type*) [MetricSpace Y] : Prop :=
  ∃ (f : G → Y) (L C : ℝ),
    1 ≤ L ∧ 0 ≤ C ∧
      (∀ g h : G,
        (1 / L) * wordDist S g h - C ≤ dist (f g) (f h) ∧
        dist (f g) (f h) ≤ L * wordDist S g h + C) ∧
      (∀ y : Y, ∃ g : G, dist y (f g) ≤ C)

/-- `G` is finitely presented: isomorphic to a group with finitely many generators and
finitely many relators. -/
def IsFinitelyPresented (G : Type) [Group G] : Prop :=
  ∃ (m : ℕ) (R : Finset (FreeGroup (Fin m))),
    Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin m))))

/-- Augmentation ring homomorphism `ℤ[G] →+* ℤ` sending every group element to `1`. -/
noncomputable def augRingHom (G : Type) [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom

/-- The trivial `ℤ[G]`-module `ℤ`, where every `g : G` acts trivially. -/
def TrivialZModule (_G : Type) : Type := ℤ

instance (G : Type) : AddCommGroup (TrivialZModule G) :=
  inferInstanceAs (AddCommGroup ℤ)

noncomputable instance (G : Type) [Group G] : Module (MonoidAlgebra ℤ G) (TrivialZModule G) :=
  Module.compHom ℤ (augRingHom G)

/-- `G` is of type `FP_n`: the trivial `ℤ[G]`-module `ℤ` admits an exact sequence
`P_n → P_{n-1} → ⋯ → P_0 → ℤ → 0` of finitely generated projective `ℤ[G]`-modules. -/
def IsTypeFP (n : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (P : Fin (n + 1) → Type)
    (_ : ∀ i, AddCommGroup (P i))
    (_ : ∀ i, Module (MonoidAlgebra ℤ G) (P i))
    (d : ∀ i : Fin n, P i.succ →ₗ[MonoidAlgebra ℤ G] P i.castSucc)
    (ε : P 0 →ₗ[MonoidAlgebra ℤ G] TrivialZModule G),
    (∀ i, Module.Finite (MonoidAlgebra ℤ G) (P i)) ∧
    (∀ i, Module.Projective (MonoidAlgebra ℤ G) (P i)) ∧
    Function.Surjective ε ∧
    (∀ h0 : 0 < n, LinearMap.range (d ⟨0, h0⟩) = LinearMap.ker ε) ∧
    (∀ (i : ℕ) (hi : i + 1 < n),
      LinearMap.range (d ⟨i + 1, hi⟩) = LinearMap.ker (d ⟨i, Nat.lt_of_succ_lt hi⟩))

/-- `G` is of type `F_n` (for `n ≥ 1`): finitely generated for `n = 1`, and finitely presented
of type `FP_n` for `n ≥ 2` (equivalent to admitting a `K(G, 1)` with finite `n`-skeleton). -/
def IsTypeF (n : ℕ) (G : Type) [Group G] : Prop :=
  if n ≤ 1 then Group.FG G else IsFinitelyPresented G ∧ IsTypeFP n G

/-- MathOverflow 424987: for every `n ≥ 1` and every finitely generated group `G` (with finite
generating set `S`), `G` is of type `F_n` if and only if `G` is quasi-isometric to an
`(n - 1)`-connected geodesic metric space. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : Type) [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        (IsTypeF n G ↔
          ∃ (Y : Type) (_ : MetricSpace Y),
            IsGeodesicSpace Y ∧ IsKConnected (n - 1) Y ∧ IsQuasiIsometric S Y) := by
  sorry

end OMA.S_mo_424987
