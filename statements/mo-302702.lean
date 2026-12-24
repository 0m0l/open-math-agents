import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.AddCircle.Real

namespace OMA.S_mo_302702

/-- The path component of the identity in a topological group `G`, forming a subgroup of `G`. -/
def pathComponentSubgroup (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    Subgroup G where
  carrier := { g : G | Joined (1 : G) g }
  mul_mem' {a b} ha hb := by
    obtain ⟨γ₁⟩ := ha
    obtain ⟨γ₂⟩ := hb
    refine ⟨{
      toFun := fun t => γ₁ t * γ₂ t
      continuous_toFun := γ₁.continuous.mul γ₂.continuous
      source' := by simp [γ₁.source, γ₂.source]
      target' := by simp [γ₁.target, γ₂.target]
    }⟩
  one_mem' := Joined.refl 1
  inv_mem' {a} ha := by
    obtain ⟨γ⟩ := ha
    refine ⟨{
      toFun := fun t => (γ t)⁻¹
      continuous_toFun := γ.continuous.inv
      source' := by simp [γ.source]
      target' := by simp [γ.target]
    }⟩

/-- Left action of `g : G` on a `G`-space `X` as a continuous self-map `X → X`. -/
def leftActionMap {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    [SMul G X] [ContinuousSMul G X] (g : G) : C(X, X) :=
  ⟨fun x => g • x, continuous_const_smul g⟩

/-- The dyadic solenoid `Σ₂ = {(x_n) ∈ (ℝ/ℤ)^ℕ | ∀ n, x_{n+1} + x_{n+1} = x_n}` as a
    topological abelian subgroup of `ℕ → AddCircle (1 : ℝ)`. -/
def dyadicSolenoid : AddSubgroup (ℕ → AddCircle (1 : ℝ)) where
  carrier := { x | ∀ n : ℕ, x (n + 1) + x (n + 1) = x n }
  add_mem' {x y} hx hy n := by
    change x (n + 1) + y (n + 1) + (x (n + 1) + y (n + 1)) = x n + y n
    rw [← hx n, ← hy n]
    abel
  zero_mem' n := by
    change (0 : AddCircle (1 : ℝ)) + 0 = 0
    exact add_zero 0
  neg_mem' {x} hx n := by
    change -x (n + 1) + -x (n + 1) = -x n
    rw [← hx n, neg_add]

/-- Characterization of when the monodromy action of a topological group `G` on the cohomology
    of a `G`-space `X` (the local coefficient system of the Borel fibration `X → X_G → B_G`) is
    simple, together with the dyadic solenoid counterexample showing that compactness and
    connectedness of `G` alone do not force path-connectedness or trivial monodromy. -/
theorem main :
    -- Part 1: Path-component factorization and sufficiency of path-connectedness of `G`:
    -- (a) `pathComponentSubgroup G` is a normal subgroup of `G`;
    -- (b) Elements in the same path component of `G` induce homotopic left-action self-maps of `X`;
    -- (c) Every homotopy-invariant monodromy representation factors through `G / G_path` and is
    --     trivial (simple local coefficient system) whenever `G` is path-connected.
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
      (pathComponentSubgroup G).Normal ∧
      ∀ (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
        (∀ g h : G, Joined g h →
          ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap (X := X) h)) ∧
        (∀ (M : Type) (ρ : C(X, X) → M → M),
          (∀ f₁ f₂ : C(X, X), ContinuousMap.Homotopic f₁ f₂ → ρ f₁ = ρ f₂) →
          (∀ g h : G, g⁻¹ * h ∈ pathComponentSubgroup G →
            ρ (leftActionMap (X := X) g) = ρ (leftActionMap (X := X) h)) ∧
          (PathConnectedSpace G →
            ∀ g : G, ρ (leftActionMap (X := X) g) = ρ (ContinuousMap.id X)))) ∧
    -- Part 2: Compact connected non-Lie counterexample (the dyadic solenoid `Σ₂`):
    -- `Σ₂` is a compact Hausdorff connected abelian topological group, yet it is NOT
    -- path-connected: there exists `a ∈ Σ₂` not joined to `0` by any path, whose translation
    -- map `x ↦ a + x` is not homotopic to `id` and acts nontrivially on singular `H⁰(Σ₂; ℚ)`.
    (CompactSpace dyadicSolenoid ∧
     T2Space dyadicSolenoid ∧
     ConnectedSpace dyadicSolenoid ∧
     ¬ PathConnectedSpace dyadicSolenoid ∧
     ∃ a : dyadicSolenoid,
       ¬ Joined (0 : dyadicSolenoid) a ∧
       ¬ ContinuousMap.Homotopic
           (⟨fun x : dyadicSolenoid => a + x, continuous_const.add continuous_id⟩ :
             C(dyadicSolenoid, dyadicSolenoid))
           (ContinuousMap.id dyadicSolenoid) ∧
       ∃ f : dyadicSolenoid → ℚ,
         (∀ x y : dyadicSolenoid, Joined x y → f x = f y) ∧
         f (a + 0) ≠ f 0) := by
  sorry

end OMA.S_mo_302702
