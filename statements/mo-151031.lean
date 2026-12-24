import Mathlib

/-!
# About maps inducing bijections on homotopy classes

Source: https://mathoverflow.net/questions/151031

Let `f : X → Y` be a continuous map of connected CW complexes such that for every finite CW
complex `K`, the induced map `f_* : [K, X] → [K, Y]` on free homotopy classes of continuous maps
is a bijection. Must `f` be an "abelian homology equivalence", i.e. for every local coefficient
system `L` on `Y` on which `π₁(Y)` acts through an abelian group and every `k : ℕ`, is the
induced map `f_* : H_k(X; f^* L) → H_k(Y; L)` on twisted singular homology an isomorphism?
-/

open CategoryTheory
open scoped Topology

namespace OMA.S_mo_151031

/-- Setoid of free homotopy on continuous maps `C(K, X)`. -/
def FreeHomotopySetoid (K X : Type) [TopologicalSpace K] [TopologicalSpace X] :
    Setoid C(K, X) where
  r g₁ g₂ := Nonempty (g₁.Homotopy g₂)
  iseqv :=
    ⟨fun g => ⟨ContinuousMap.Homotopy.refl g⟩,
     fun ⟨H⟩ => ⟨H.symm⟩,
     fun ⟨H₁⟩ ⟨H₂⟩ => ⟨H₁.trans H₂⟩⟩

/-- Free homotopy classes `[K, X]` of continuous maps from `K` to `X`. -/
abbrev FreeHomotopyClass (K X : Type) [TopologicalSpace K] [TopologicalSpace X] : Type :=
  Quotient (FreeHomotopySetoid K X)

/-- Post-composition map `f_* : [K, X] → [K, Y]` on free homotopy classes. -/
def mapFreeHomotopy {K X Y : Type} [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : FreeHomotopyClass K X → FreeHomotopyClass K Y :=
  Quotient.map (fun g => f.comp g) fun _ _ ⟨H⟩ =>
    ⟨{ toFun := fun p => f (H p)
       continuous_toFun := f.continuous.comp H.continuous
       map_zero_left := fun x => congrArg f (H.map_zero_left x)
       map_one_left := fun x => congrArg f (H.map_one_left x) }⟩

/-- A system of local coefficients on a topological space `Y`: a covariant functor from the
fundamental groupoid `Π₁(Y)` to `AddCommGrp`. -/
structure LocalSystem (Y : Type) [TopologicalSpace Y] where
  fiber : Y → AddCommGrpCat.{0}
  transport : ∀ {y₁ y₂ : Y}, Path.Homotopic.Quotient y₁ y₂ → (fiber y₁ ⟶ fiber y₂)
  transport_refl : ∀ y, transport (Path.Homotopic.Quotient.refl y) = 𝟙 (fiber y)
  transport_trans : ∀ {y₁ y₂ y₃ : Y} (γ₁ : Path.Homotopic.Quotient y₁ y₂)
      (γ₂ : Path.Homotopic.Quotient y₂ y₃),
      transport (γ₁.trans γ₂) = transport γ₁ ≫ transport γ₂

/-- A local coefficient system `L` on `Y` has abelian monodromy if `π₁(Y, y)` acts on `L_y`
through an abelian group for every basepoint `y : Y`. -/
def HasAbelianMonodromy {Y : Type} [TopologicalSpace Y] (L : LocalSystem Y) : Prop :=
  ∀ (y : Y) (α β : Path.Homotopic.Quotient y y),
    L.transport (α.trans β) = L.transport (β.trans α)

/-- Pullback `f^* L` of a local coefficient system `L` along a continuous map `f : C(X, Y)`. -/
def pullbackLocalSystem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : LocalSystem Y) : LocalSystem X where
  fiber x := L.fiber (f x)
  transport γ := L.transport (γ.map f)
  transport_refl x := L.transport_refl (f x)
  transport_trans γ₁ γ₂ := by
    induction γ₁ using Quotient.ind with
    | _ p₁ =>
      induction γ₂ using Quotient.ind with
      | _ p₂ =>
        change L.transport ⟦(p₁.trans p₂).map f.continuous⟧ = _
        rw [Path.map_trans]
        exact L.transport_trans ⟦p₁.map f.continuous⟧ ⟦p₂.map f.continuous⟧

/-- The standard topological `k`-simplex `Δ^k`. -/
abbrev TopSimplex (k : ℕ) : Type := stdSimplex ℝ (Fin (k + 1))

/-- The `i`-th vertex of `Δ^k`. -/
noncomputable abbrev stdVertex {k : ℕ} (i : Fin (k + 1)) : TopSimplex k :=
  stdSimplex.vertex i

/-- The `i`-th face inclusion `Δ^k → Δ^{k+1}`. -/
noncomputable def simplexFace {k : ℕ} (i : Fin (k + 2)) : C(TopSimplex k, TopSimplex (k + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

/-- The straight-line edge path in `Δ^{k+1}` from vertex `0` to `simplexFace 0 (stdVertex 0)`. -/
noncomputable def simplexEdge (k : ℕ) :
    Path (stdVertex (k := k + 1) 0) (simplexFace (k := k) 0 (stdVertex 0)) where
  toFun t :=
    ⟨fun r => (1 - (t : ℝ)) * (stdVertex (k := k + 1) 0 : Fin (k + 2) → ℝ) r +
        (t : ℝ) * (simplexFace (k := k) 0 (stdVertex 0) : Fin (k + 2) → ℝ) r,
     by
       have h1 : ∀ r, 0 ≤ (1 - (t : ℝ)) * (stdVertex (k := k + 1) 0 : Fin (k + 2) → ℝ) r +
           (t : ℝ) * (simplexFace (k := k) 0 (stdVertex 0) : Fin (k + 2) → ℝ) r := fun r =>
         add_nonneg
           (mul_nonneg (sub_nonneg.mpr t.2.2) (stdSimplex.zero_le _ r))
           (mul_nonneg t.2.1 (stdSimplex.zero_le _ r))
       have h2 : ∑ r : Fin (k + 2),
           ((1 - (t : ℝ)) * (stdVertex (k := k + 1) 0 : Fin (k + 2) → ℝ) r +
             (t : ℝ) * (simplexFace (k := k) 0 (stdVertex 0) : Fin (k + 2) → ℝ) r) = 1 := by
         rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
           stdSimplex.sum_eq_one, stdSimplex.sum_eq_one]
         ring
       exact ⟨h1, h2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun r => ?_) _
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  source' := Subtype.ext (funext fun r => by simp)
  target' := Subtype.ext (funext fun r => by simp; rfl)

/-- Continuous singular `k`-simplices `Δ^k → Y`. -/
abbrev SingSimplex (Y : Type) [TopologicalSpace Y] (k : ℕ) : Type :=
  C(TopSimplex k, Y)

/-- Singular `k`-chains on `Y` with coefficients in the local system `L`. -/
abbrev LocalChain (Y : Type) [TopologicalSpace Y] (L : LocalSystem Y) (k : ℕ) : Type :=
  DFinsupp fun σ : SingSimplex Y k => (L.fiber (σ (stdVertex 0)) : Type)

open Classical in
/-- Twisted boundary operator `∂_{k+1} : C_{k+1}(Y; L) →+ C_k(Y; L)`. -/
noncomputable def localBoundaryStep {Y : Type} [TopologicalSpace Y] (L : LocalSystem Y) (k : ℕ) :
    LocalChain Y L (k + 1) →+ LocalChain Y L k :=
  DFinsupp.sumAddHom fun σ =>
    (DFinsupp.singleAddHom (fun τ : SingSimplex Y k => (L.fiber (τ (stdVertex 0)) : Type))
      (σ.comp (simplexFace 0))).comp (L.transport ⟦(simplexEdge k).map σ.continuous⟧).hom +
    ∑ i : Fin (k + 1),
      ((-1 : ℤ) ^ (i.1 + 1)) •
        (DFinsupp.singleAddHom (fun τ : SingSimplex Y k => (L.fiber (τ (stdVertex 0)) : Type))
          (σ.comp (simplexFace i.succ))).comp
          (eqToHom (congrArg (fun v => L.fiber (σ v))
            (by
              change stdVertex (k := k + 1) 0 = stdSimplex.map i.succ.succAbove (stdVertex 0)
              rw [stdSimplex.map_vertex]
              exact congrArg stdVertex (Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)).symm))).hom

/-- Subgroup of twisted `k`-cycles in `C_k(Y; L)`. -/
noncomputable def localCycle {Y : Type} [TopologicalSpace Y] (L : LocalSystem Y) :
    (k : ℕ) → AddSubgroup (LocalChain Y L k)
  | 0 => ⊤
  | k + 1 => (localBoundaryStep L k).ker

/-- Subgroup of twisted `k`-boundaries inside `localCycle L k`. -/
noncomputable def localBoundarySub {Y : Type} [TopologicalSpace Y] (L : LocalSystem Y) (k : ℕ) :
    AddSubgroup (localCycle L k) :=
  (localBoundaryStep L k).range.comap (localCycle L k).subtype

/-- The `k`-th twisted singular homology group `H_k(Y; L)`. -/
abbrev LocalHomology (Y : Type) [TopologicalSpace Y] (L : LocalSystem Y) (k : ℕ) : Type :=
  localCycle L k ⧸ localBoundarySub L k

open Classical in
/-- Induced chain map `f_# : C_k(X; f^* L) →+ C_k(Y; L)`. -/
noncomputable def mapLocalChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : LocalSystem Y) (k : ℕ) :
    LocalChain X (pullbackLocalSystem f L) k →+ LocalChain Y L k :=
  DFinsupp.sumAddHom fun σ : SingSimplex X k =>
    (DFinsupp.singleAddHom (fun τ : SingSimplex Y k => (L.fiber (τ (stdVertex 0)) : Type))
      (f.comp σ)).comp
      (eqToHom (show (pullbackLocalSystem f L).fiber (σ (stdVertex 0)) =
        L.fiber ((f.comp σ) (stdVertex 0)) from rfl)).hom

open Classical in
/-- Induced homomorphism `f_* : H_k(X; f^* L) →+ H_k(Y; L)` on twisted singular homology. -/
noncomputable def mapLocalHomology {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : LocalSystem Y) (k : ℕ) :
    LocalHomology X (pullbackLocalSystem f L) k →+ LocalHomology Y L k :=
  have hcomm : ∀ m : ℕ,
      (mapLocalChain f L m).comp (localBoundaryStep (pullbackLocalSystem f L) m) =
        (localBoundaryStep L m).comp (mapLocalChain f L (m + 1)) := by
    intro m
    refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
    simp only [AddMonoidHom.comp_apply, mapLocalChain, localBoundaryStep,
      DFinsupp.singleAddHom_apply, DFinsupp.sumAddHom_single, AddMonoidHom.add_apply,
      AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply, map_add, map_sum, map_zsmul]
    rfl
  have hcycle : ∀ z : localCycle (pullbackLocalSystem f L) k,
      mapLocalChain f L k z.1 ∈ localCycle L k := by
    intro z
    cases k with
    | zero => trivial
    | succ m =>
      change localBoundaryStep L m (mapLocalChain f L (m + 1) z.1) = 0
      have h := congrArg (fun g => g z.1) (hcomm m).symm
      simp only [AddMonoidHom.comp_apply] at h
      rw [h, show localBoundaryStep (pullbackLocalSystem f L) m z.1 = 0 from z.2, map_zero]
  let onCycle : localCycle (pullbackLocalSystem f L) k →+ localCycle L k :=
    { toFun := fun z => ⟨mapLocalChain f L k z.1, hcycle z⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun z₁ z₂ => Subtype.ext (map_add _ _ _) }
  QuotientAddGroup.map (localBoundarySub (pullbackLocalSystem f L) k) (localBoundarySub L k)
    onCycle (by
      rintro z ⟨c, hc⟩
      refine ⟨mapLocalChain f L (k + 1) c, ?_⟩
      change localBoundaryStep L k (mapLocalChain f L (k + 1) c) = mapLocalChain f L k z.1
      have h := congrArg (fun g => g c) (hcomm k).symm
      simp only [AddMonoidHom.comp_apply] at h
      rw [h, hc]
      rfl)

/-- If a continuous map `f : X → Y` between connected CW complexes induces a bijection on free
homotopy classes `[K, X] → [K, Y]` for every finite CW complex `K`, then `f` induces an
isomorphism `H_k(X; f^* L) → H_k(Y; L)` for every local coefficient system `L` on `Y` with
abelian monodromy and every `k : ℕ`. -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
      [ConnectedSpace X]
      [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
      [ConnectedSpace Y]
      (f : C(X, Y)),
      (∀ (K : Type) [TopologicalSpace K] [T2Space K] [Topology.CWComplex (Set.univ : Set K)]
        [Topology.RelCWComplex.Finite (Set.univ : Set K)],
        Function.Bijective (mapFreeHomotopy (K := K) f)) →
      ∀ (L : LocalSystem Y), HasAbelianMonodromy L →
        ∀ k : ℕ, Function.Bijective (mapLocalHomology f L k) := by
  sorry

end OMA.S_mo_151031
