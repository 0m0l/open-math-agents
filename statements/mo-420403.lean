import Mathlib.Algebra.Group.Defs

/-!
# Spin Maps and Global Tensor-Product Spinor Bundles (`mo-420403`)

A smooth map `f : N -> M` between oriented manifolds is a spin map if `w_2(N) = f^* w_2(M)`
in `H^2(N; Z/2Z)`. On a good open cover `{U_i}_{i ∈ I}` of `N`, the transition functions of
`TN` and `f^* TM` lift locally to `Spin(n)` and `Spin(m)` with central `Z/2Z`-lifting
obstructions `α_{ijk}` and `β_{ijk}` representing `w_2(N)` and `f^* w_2(M)`. Because the
central `-1` in `Spin(n)` and `-1` in `Spin(m)` act as `(-1) ⊗ (-1) = +1` on the local
tensor product `SN ⊗ f^* SM`, the transition maps of `SN ⊗ f^* SM` live in the diagonal
central quotient `(Spin(n) × Spin(m)) / Δ(Z/2Z)`.

This file formalizes:
1. Lifting obstructions in any central extension `1 -> Z -> G̃ -> G -> 1` automatically
   satisfy the Čech 2-cocycle identity `δ α = 0`.
2. Changing local lifts by a 1-cochain `c : I -> I -> Z` shifts the obstruction by the
   Čech 2-coboundary `δ c`, and `δ(δ c) = 0`.
3. Cohomological equivalence (`[α] = [β]` in Čech `H^2`) is an equivalence relation.
4. Main equivalence (`mo-420403`): for an elementary abelian 2-group `Z` (such as `Z/2Z`),
   the local tensor-product spinor transition data `(g̃, h̃)` admit a sign adjustment
   `ε : I -> I -> Z` satisfying the global 1-cocycle condition modulo the diagonal central
   subgroup `Δ(Z)` (yielding a global Dirac bundle `W -> N` locally isometric to
   `SN ⊗ f^* SM`) if and only if `[α] = [β]` (i.e. `w_2(N) = f^* w_2(M)`).
5. Specialization to `β = 0`: `g̃` admits a genuine global spin lift iff `[α] = 0`.
-/

namespace OMA.S_mo_420403

/-- An injective central homomorphism `ι : (Z, +) -> (G̃, *)` (the kernel of a central
extension such as `1 -> Z/2Z -> Spin(n) -> SO(n) -> 1`). -/
def IsCentralKernel {Z G : Type} [AddCommGroup Z] [Group G] (ι : Z → G) : Prop :=
  (∀ x y : Z, ι (x + y) = ι x * ι y) ∧
  (∀ x y : Z, ι x = ι y → x = y) ∧
  (∀ z : Z, ∀ g : G, ι z * g = g * ι z)

/-- A local lift `g̃ : I -> I -> G̃` has central obstruction `α : I -> I -> I -> Z` if
`g̃ i j * g̃ j k = ι (α i j k) * g̃ i k` on all triple overlaps. -/
def HasLiftingObstruction {I Z G : Type} [AddCommGroup Z] [Group G]
    (ι : Z → G) (g : I → I → G) (α : I → I → I → Z) : Prop :=
  ∀ i j k : I, g i j * g j k = ι (α i j k) * g i k

/-- Čech 1-coboundary `(δ c)_{ijk} = c_{jk} - c_{ik} + c_{ij}`. -/
def cechDiff1 {I Z : Type} [AddCommGroup Z] (c : I → I → Z) (i j k : I) : Z :=
  c j k - c i k + c i j

/-- Čech 2-coboundary `(δ α)_{ijkl} = α_{jkl} - α_{ikl} + α_{ijl} - α_{ijk}`. -/
def cechDiff2 {I Z : Type} [AddCommGroup Z] (α : I → I → I → Z) (i j k l : I) : Z :=
  α j k l - α i k l + α i j l - α i j k

/-- Two Čech 2-cochains are cohomologous (`[α] = [β]` in `H^2`) if their difference is a
Čech 2-coboundary `δ c`. -/
def IsCechCohomologous {I Z : Type} [AddCommGroup Z]
    (α β : I → I → I → Z) : Prop :=
  ∃ c : I → I → Z, ∀ i j k : I, α i j k - β i j k = cechDiff1 c i j k

/-- A 1-cochain `ε : I -> I -> Z` glues local lifts `(g̃, h̃)` into a global 1-cocycle in
the diagonal central quotient `(G̃₁ × G̃₂) / Δ(Z)` (modeling `SN ⊗ f^* SM`). -/
def GluesModDiag {I Z G₁ G₂ : Type} [AddCommGroup Z] [Group G₁] [Group G₂]
    (ι₁ : Z → G₁) (ι₂ : Z → G₂) (g : I → I → G₁) (h : I → I → G₂)
    (ε : I → I → Z) : Prop :=
  ∀ i j k : I, ∃ d : Z,
    (ι₁ (ε i j) * g i j) * (ι₁ (ε j k) * g j k) = ι₁ d * (ι₁ (ε i k) * g i k) ∧
    h i j * h j k = ι₂ d * h i k

/-- Main theorem: lifting obstructions are Čech 2-cocycles well-defined up to coboundaries,
and for `2`-torsion central kernels `Z`, the local tensor-product spinor transition maps
glue modulo `Δ(Z)` into a global bundle iff the Stiefel-Whitney classes satisfy
`[α] = [β]` (`w_2(N) = f^* w_2(M)`). -/
theorem main :
    ∀ {I Z G₁ G₂ : Type} [AddCommGroup Z] [Group G₁] [Group G₂]
      (ι₁ : Z → G₁) (ι₂ : Z → G₂)
      (g : I → I → G₁) (h : I → I → G₂)
      (α β : I → I → I → Z),
    IsCentralKernel ι₁ →
    IsCentralKernel ι₂ →
    HasLiftingObstruction ι₁ g α →
    HasLiftingObstruction ι₂ h β →
    -- (1) Lifting obstructions are Čech 2-cocycles and δ² = 0
    ((∀ i j k l : I, cechDiff2 α i j k l = 0) ∧
     (∀ i j k l : I, cechDiff2 β i j k l = 0) ∧
     (∀ c : I → I → Z, ∀ i j k l : I, cechDiff2 (cechDiff1 c) i j k l = 0)) ∧
    -- (2) Changing local lifts by c shifts the obstruction by δ c (cohomology invariance)
    (∀ c : I → I → Z,
      HasLiftingObstruction ι₁ (fun i j => ι₁ (c i j) * g i j)
        (fun i j k => α i j k + cechDiff1 c i j k) ∧
      IsCechCohomologous (fun i j k => α i j k + cechDiff1 c i j k) α) ∧
    -- (3) Čech cohomology equality is an equivalence relation (composability of spin maps)
    (IsCechCohomologous α α ∧
     (IsCechCohomologous α β → IsCechCohomologous β α) ∧
     (∀ γ : I → I → I → Z,
       IsCechCohomologous α β → IsCechCohomologous β γ → IsCechCohomologous α γ)) ∧
    -- (4) Spin-map equivalence (mo-420403): for 2-torsion Z, global gluing of SN ⊗ f^* SM
    --     modulo Δ(Z) holds iff [α] = [β] (w_2(N) = f^* w_2(M))
    ((∀ z : Z, z + z = 0) →
      ((∃ ε : I → I → Z, GluesModDiag ι₁ ι₂ g h ε) ↔ IsCechCohomologous α β)) ∧
    -- (5) Special case β = 0: global spin structure exists iff [α] = 0
    ((∀ z : Z, z + z = 0) →
      ((∃ ε : I → I → Z, ∀ i j k : I,
          (ι₁ (ε i j) * g i j) * (ι₁ (ε j k) * g j k) = ι₁ (ε i k) * g i k) ↔
       IsCechCohomologous α (fun _ _ _ => 0))) := by
  sorry

end OMA.S_mo_420403
