import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Real.Basic

/-!
# Closed Inclusions as Hurewicz Cofibrations (Strøm–Steenrod Characterization)

This file formalizes the mathematical answer to MathOverflow 434070:
when is a closed inclusion `A ⊆ X` of topological spaces a Hurewicz cofibration,
which closure properties do closed Hurewicz cofibrations satisfy, which concrete
subcategories of topological spaces have the property that every closed inclusion
is a Hurewicz cofibration, and why naive subcategories such as all closed subsets
of manifolds (even `ℝ`) fail this property.

All topological notions (Euclidean/real topology, subspace and product topologies,
unit interval `I = [0, 1]`, the homotopy extension property, mapping cylinder
retractions, NDR-pairs, collared closed subsets, closed convex subsets of `ℝ^d`,
and geometric realizations of finite simplicial complexes) are built from first
principles on top of `TopologicalSpace` and `ℝ`.
-/

namespace OMA.S_mo_434070

/-! ### 1. Standard Topologies and the Unit Interval -/

/-- The standard Euclidean metric topology on `ℝ`. -/
abbrev realTop : TopologicalSpace ℝ where
  IsOpen U := ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, |y - x| < ε → y ∈ U
  isOpen_univ := fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩
  isOpen_inter s t hs ht x hx := by
    rcases hs x hx.1 with ⟨ε₁, hε₁, h1⟩
    rcases ht x hx.2 with ⟨ε₂, hε₂, h2⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy => ⟨h1 y ?_, h2 y ?_⟩⟩
    · exact lt_of_lt_of_le hy (min_le_left ε₁ ε₂)
    · exact lt_of_lt_of_le hy (min_le_right ε₁ ε₂)
  isOpen_sUnion S hS x hx := by
    rcases hx with ⟨U, hUS, hxU⟩
    rcases hS U hUS x hxU with ⟨ε, hε, hU⟩
    exact ⟨ε, hε, fun y hy => ⟨U, hUS, hU y hy⟩⟩

/-- The subspace topology on `{ x : X // x ∈ A }` induced from `tX`. -/
abbrev subspaceTop {X : Type} (tX : TopologicalSpace X) (A : Set X) :
    TopologicalSpace { x : X // x ∈ A } where
  IsOpen U := ∃ V : Set X, @IsOpen X tX V ∧ ∀ a : { x : X // x ∈ A }, a ∈ U ↔ a.val ∈ V
  isOpen_univ := ⟨Set.univ, tX.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter s t hs ht := by
    rcases hs with ⟨V₁, hV₁, h1⟩
    rcases ht with ⟨V₂, hV₂, h2⟩
    exact ⟨V₁ ∩ V₂, tX.isOpen_inter V₁ V₂ hV₁ hV₂, fun a =>
      ⟨fun ha => ⟨(h1 a).mp ha.1, (h2 a).mp ha.2⟩,
       fun ha => ⟨(h1 a).mpr ha.1, (h2 a).mpr ha.2⟩⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨{ x : X | ∃ U ∈ S, ∃ V : Set X, @IsOpen X tX V ∧
        (∀ a : { x : X // x ∈ A }, a ∈ U ↔ a.val ∈ V) ∧ x ∈ V }, ?_, ?_⟩
    · have hEq :
          { x : X | ∃ U ∈ S, ∃ V : Set X, @IsOpen X tX V ∧
              (∀ a : { x : X // x ∈ A }, a ∈ U ↔ a.val ∈ V) ∧ x ∈ V } =
          ⋃₀ { V : Set X | @IsOpen X tX V ∧ ∃ U ∈ S,
              ∀ a : { x : X // x ∈ A }, a ∈ U ↔ a.val ∈ V } := by
        ext x
        constructor
        · rintro ⟨U, hUS, V, hV, hUV, hxV⟩
          exact ⟨V, ⟨hV, U, hUS, hUV⟩, hxV⟩
        · rintro ⟨V, ⟨hV, U, hUS, hUV⟩, hxV⟩
          exact ⟨U, hUS, V, hV, hUV, hxV⟩
      rw [hEq]
      exact tX.isOpen_sUnion _ (fun _ hV => hV.1)
    · intro a
      constructor
      · rintro ⟨U, hUS, haU⟩
        rcases hS U hUS with ⟨V, hV, hUV⟩
        exact ⟨U, hUS, V, hV, hUV, (hUV a).mp haU⟩
      · rintro ⟨U, hUS, V, _, hUV, haV⟩
        exact ⟨U, hUS, (hUV a).mpr haV⟩

/-- The product topology on `X × Y` induced from `tX` and `tY`. -/
abbrev prodTop {X Y : Type} (tX : TopologicalSpace X) (tY : TopologicalSpace Y) :
    TopologicalSpace (X × Y) where
  IsOpen W := ∀ p ∈ W, ∃ (U : Set X) (V : Set Y),
    @IsOpen X tX U ∧ @IsOpen Y tY V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ ∀ x y, x ∈ U → y ∈ V → (x, y) ∈ W
  isOpen_univ := fun _ _ => ⟨Set.univ, Set.univ, tX.isOpen_univ, tY.isOpen_univ, trivial, trivial,
    fun _ _ _ _ => trivial⟩
  isOpen_inter s t hs ht p hp := by
    rcases hs p hp.1 with ⟨U₁, V₁, hU₁, hV₁, hx1, hy1, h1⟩
    rcases ht p hp.2 with ⟨U₂, V₂, hU₂, hV₂, hx2, hy2, h2⟩
    exact ⟨U₁ ∩ U₂, V₁ ∩ V₂, tX.isOpen_inter _ _ hU₁ hU₂, tY.isOpen_inter _ _ hV₁ hV₂,
      ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, fun x y hx hy => ⟨h1 x y hx.1 hy.1, h2 x y hx.2 hy.2⟩⟩
  isOpen_sUnion S hS p hp := by
    rcases hp with ⟨W, hWS, hpW⟩
    rcases hS W hWS p hpW with ⟨U, V, hU, hV, hx, hy, hW⟩
    exact ⟨U, V, hU, hV, hx, hy, fun x y hx' hy' => ⟨W, hWS, hW x y hx' hy'⟩⟩

/-- The closed unit interval `I = [0, 1]`. -/
def UnitInterval : Type := { t : ℝ // 0 ≤ t ∧ t ≤ 1 }

/-- The subspace topology on `I = [0, 1]`. -/
abbrev unitTop : TopologicalSpace UnitInterval :=
  subspaceTop realTop { t : ℝ | 0 ≤ t ∧ t ≤ 1 }

/-- The left endpoint `0 ∈ I`. -/
def unitZero : UnitInterval := ⟨0, le_refl 0, zero_le_one⟩

/-- The right endpoint `1 ∈ I`. -/
def unitOne : UnitInterval := ⟨1, zero_le_one, le_refl 1⟩

/-- The half-open interval `[0, 1)` used for collar neighborhoods. -/
def HalfOpenInterval : Type := { s : ℝ // 0 ≤ s ∧ s < 1 }

/-- The subspace topology on `[0, 1)`. -/
abbrev halfOpenTop : TopologicalSpace HalfOpenInterval :=
  subspaceTop realTop { s : ℝ | 0 ≤ s ∧ s < 1 }

/-- The standard Euclidean topology on `ℝ^d = Fin d → ℝ`. -/
abbrev euclidTop (d : Nat) : TopologicalSpace (Fin d → ℝ) where
  IsOpen U := ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ y : Fin d → ℝ, (∀ i, |y i - x i| < ε) → y ∈ U
  isOpen_univ := fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩
  isOpen_inter s t hs ht x hx := by
    rcases hs x hx.1 with ⟨ε₁, hε₁, h1⟩
    rcases ht x hx.2 with ⟨ε₂, hε₂, h2⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy =>
      ⟨h1 y (fun i => lt_of_lt_of_le (hy i) (min_le_left _ _)),
       h2 y (fun i => lt_of_lt_of_le (hy i) (min_le_right _ _))⟩⟩
  isOpen_sUnion S hS x hx := by
    rcases hx with ⟨U, hUS, hxU⟩
    rcases hS U hUS x hxU with ⟨ε, hε, hU⟩
    exact ⟨ε, hε, fun y hy => ⟨U, hUS, hU y hy⟩⟩

/-! ### 2. Hurewicz Cofibrations, Cylinder Retractions, and NDR-Pairs -/

/-- The Homotopy Extension Property (Hurewicz cofibration) for `A ⊆ X`:
every continuous map `f : X → Y` and homotopy `h : A × I → Y` starting at `f|_A`
extend to a continuous homotopy `H : X × I → Y`. -/
def HasHEP {X : Type} (tX : TopologicalSpace X) (A : Set X) : Prop :=
  ∀ (Y : Type) (tY : TopologicalSpace Y) (f : X → Y)
    (h : { a : X // a ∈ A } × UnitInterval → Y),
    @Continuous X Y tX tY f →
    @Continuous ({ a : X // a ∈ A } × UnitInterval) Y (prodTop (subspaceTop tX A) unitTop) tY h →
    (∀ a : { a : X // a ∈ A }, h (a, unitZero) = f a.val) →
    ∃ H : X × UnitInterval → Y,
      @Continuous (X × UnitInterval) Y (prodTop tX unitTop) tY H ∧
      (∀ x : X, H (x, unitZero) = f x) ∧
      (∀ (a : { a : X // a ∈ A }) (t : UnitInterval), H (a.val, t) = h (a, t))

/-- The mapping cylinder subspace `X × {0} ∪ A × I ⊆ X × I`. -/
def MappingCylSubspace {X : Type} (A : Set X) : Set (X × UnitInterval) :=
  { p | p.2 = unitZero ∨ p.1 ∈ A }

/-- Existence of a continuous retraction `X × I → X × {0} ∪ A × I`. -/
def HasCylRetraction {X : Type} (tX : TopologicalSpace X) (A : Set X) : Prop :=
  ∃ r : X × UnitInterval → X × UnitInterval,
    @Continuous (X × UnitInterval) (X × UnitInterval) (prodTop tX unitTop) (prodTop tX unitTop) r ∧
    (∀ p, r p ∈ MappingCylSubspace A) ∧
    (∀ p, p ∈ MappingCylSubspace A → r p = p)

/-- A closed Hurewicz cofibration `A ↪ X`. -/
def IsClosedHurewiczCofibration {X : Type} (tX : TopologicalSpace X) (A : Set X) : Prop :=
  @IsClosed X tX A ∧ HasHEP tX A

/-- Strøm–Steenrod NDR-pair `(X, A)`: there exist continuous `u : X → I` and
`H : X × I → X` such that `A = u⁻¹(0)`, `H(-, 0) = id`, `H(a, t) = a` for `a ∈ A`,
and `H(x, 1) ∈ A` whenever `u(x) < 1`. -/
def IsNDRPair {X : Type} (tX : TopologicalSpace X) (A : Set X) : Prop :=
  ∃ (u : X → UnitInterval) (H : X × UnitInterval → X),
    @Continuous X UnitInterval tX unitTop u ∧
    @Continuous (X × UnitInterval) X (prodTop tX unitTop) tX H ∧
    (∀ x : X, (u x).val = 0 ↔ x ∈ A) ∧
    (∀ x : X, H (x, unitZero) = x) ∧
    (∀ a : X, a ∈ A → ∀ t : UnitInterval, H (a, t) = a) ∧
    (∀ x : X, (u x).val < 1 → H (x, unitOne) ∈ A)

/-! ### 3. Geometric and Combinatorial Subcategories -/

/-- A closed subset `A ⊆ X` admits an open collar neighborhood `A × [0, 1) ≃ W ⊆ X`. -/
def HasCollar {X : Type} (tX : TopologicalSpace X) (A : Set X) : Prop :=
  @IsClosed X tX A ∧
  ∃ (W : Set X) (c : { a : X // a ∈ A } × HalfOpenInterval → { x : X // x ∈ W })
    (π : { x : X // x ∈ W } → { a : X // a ∈ A })
    (τ : { x : X // x ∈ W } → HalfOpenInterval),
    @IsOpen X tX W ∧
    (∀ a : X, a ∈ A → a ∈ W) ∧
    @Continuous ({ a : X // a ∈ A } × HalfOpenInterval) { x : X // x ∈ W }
      (prodTop (subspaceTop tX A) halfOpenTop) (subspaceTop tX W) c ∧
    @Continuous { x : X // x ∈ W } { a : X // a ∈ A } (subspaceTop tX W) (subspaceTop tX A) π ∧
    @Continuous { x : X // x ∈ W } HalfOpenInterval (subspaceTop tX W) halfOpenTop τ ∧
    (∀ a : { a : X // a ∈ A }, (c (a, ⟨0, le_refl 0, zero_lt_one⟩)).val = a.val) ∧
    (∀ p, π (c p) = p.1) ∧
    (∀ p, τ (c p) = p.2) ∧
    (∀ w : { x : X // x ∈ W }, c (π w, τ w) = w) ∧
    @IsClosed X tX { x : X | ∃ h : x ∈ W, (τ ⟨x, h⟩).val ≤ 1 / 2 }

/-- Convexity of a subset of `ℝ^d`. -/
def IsConvex (d : Nat) (S : Set (Fin d → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t : UnitInterval,
    (fun i => (1 - t.val) * x i + t.val * y i) ∈ S

/-- An abstract finite simplicial complex on vertex set `Fin m`: a downward-closed
collection of nonempty vertex subsets (faces). -/
structure SimplicialComplex (m : Nat) where
  isFace : (Fin m → Prop) → Prop
  nonempty_of_face : ∀ σ, isFace σ → ∃ v, σ v
  down_closed : ∀ σ τ, isFace τ → (∀ v, σ v → τ v) → (∃ v, σ v) → isFace σ

/-- A full subcomplex `L ⊆ K` spanned by a subset of vertices `V : Fin m → Prop`. -/
def fullSubcomplex {m : Nat} (K : SimplicialComplex m) (V : Fin m → Prop) :
    SimplicialComplex m where
  isFace σ := K.isFace σ ∧ ∀ v, σ v → V v
  nonempty_of_face σ h := K.nonempty_of_face σ h.1
  down_closed σ τ hτ hsub hne :=
    ⟨K.down_closed σ τ hτ.1 hsub hne, fun v hv => hτ.2 v (hsub v hv)⟩

/-- Sum of `Fin m → ℝ` coordinates. -/
def sumFinReal : ∀ {m : Nat}, (Fin m → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFinReal (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- The geometric realization `|K| ⊆ Δ^{m-1} ⊆ ℝ^m` of a finite simplicial complex `K`. -/
def Realization {m : Nat} (K : SimplicialComplex m) : Set (Fin m → ℝ) :=
  { x | (∀ i, 0 ≤ x i) ∧ sumFinReal x = 1 ∧ K.isFace (fun i => 0 < x i) }

/-- The Hawaiian-style convergent sequence `{0} ∪ {1/(n+1) : n ∈ ℕ} ⊆ ℝ`. -/
def harmonicClosedSet : Set ℝ :=
  { x | x = 0 ∨ ∃ n : Nat, x = 1 / ((n : ℝ) + 1) }

/-! ### 4. Main Theorem -/

/-- Complete characterization of closed Hurewicz cofibrations, closure under
composition and products, positive geometric/combinatorial subcategories, and
the sharp counterexample in the smooth 1-manifold `ℝ`:
1. For any topological space `X` and subset `A ⊆ X`, `HasHEP tX A ↔ HasCylRetraction tX A`.
2. **Strøm's Theorem**: For any closed subset `A ⊆ X`, `HasHEP tX A ↔ IsNDRPair tX A`.
3. **Closure Properties**: Closed Hurewicz cofibrations are closed under composition
   `A ⊆ B ⊆ X` and under the Steenrod–Strøm pushout-product `(X × Y, A × Y ∪ X × B)`.
4. **Sufficient Conditions & Positive Subcategories**:
   - Every collared closed subset `A ⊆ X` is a closed Hurewicz cofibration.
   - For every `d : ℕ` and any closed convex subsets `A ⊆ X ⊆ ℝ^d`, the closed inclusion
     `A ↪ X` is a closed Hurewicz cofibration.
   - For every `m : ℕ`, finite simplicial complex `K` on `Fin m`, and vertex subset `V`,
     the full subcomplex inclusion `|K|_V ↪ |K|` is a closed Hurewicz cofibration.
5. **Sharp Counterexample in `ℝ`**: `harmonicClosedSet = {0} ∪ {1/(n+1)}` is a closed
   subset of `(ℝ, realTop)`, yet it is neither a Hurewicz cofibration nor an NDR-pair. -/
theorem main :
    (∀ (X : Type) (tX : TopologicalSpace X) (A : Set X),
      @IsClosed X tX A → (HasHEP tX A ↔ HasCylRetraction tX A)) ∧
    (∀ (X : Type) (tX : TopologicalSpace X) (A : Set X),
      @IsClosed X tX A → (HasHEP tX A ↔ IsNDRPair tX A)) ∧
    ((∀ (X : Type) (tX : TopologicalSpace X) (A B : Set X),
        (∀ x, x ∈ A → x ∈ B) →
        IsClosedHurewiczCofibration (subspaceTop tX B) { b : { x : X // x ∈ B } | b.val ∈ A } →
        IsClosedHurewiczCofibration tX B →
        IsClosedHurewiczCofibration tX A) ∧
     (∀ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (A : Set X) (B : Set Y),
        IsClosedHurewiczCofibration tX A →
        IsClosedHurewiczCofibration tY B →
        IsClosedHurewiczCofibration (prodTop tX tY) { p : X × Y | p.1 ∈ A ∨ p.2 ∈ B })) ∧
    ((∀ (X : Type) (tX : TopologicalSpace X) (A : Set X),
        HasCollar tX A → IsClosedHurewiczCofibration tX A) ∧
     (∀ (d : Nat) (X A : Set (Fin d → ℝ)),
        @IsClosed (Fin d → ℝ) (euclidTop d) A →
        IsConvex d X →
        IsConvex d A →
        (∀ x, x ∈ A → x ∈ X) →
        IsClosedHurewiczCofibration (subspaceTop (euclidTop d) X)
          { x : { p : Fin d → ℝ // p ∈ X } | x.val ∈ A }) ∧
     (∀ (m : Nat) (K : SimplicialComplex m) (V : Fin m → Prop),
        IsClosedHurewiczCofibration (subspaceTop (euclidTop m) (Realization K))
          { x : { p : Fin m → ℝ // p ∈ Realization K } |
            x.val ∈ Realization (fullSubcomplex K V) })) ∧
    (@IsClosed ℝ realTop harmonicClosedSet ∧
      ¬ HasHEP realTop harmonicClosedSet ∧
      ¬ IsNDRPair realTop harmonicClosedSet) := by
  sorry

end OMA.S_mo_434070
