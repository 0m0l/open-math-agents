import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Theorem 5.3 for General TD-Groups (MO-292663)

Formalization of the general td-group theory behind Brian Conrad's Theorem 5.3
(independent of `GL₂`):

For any locally profinite (td-)group `H` with center `Z = Subgroup.center H`,
any characteristic-zero field `k`, and any smooth representation `(π, V)` of `H` over `k`:
1. At every compact open subgroup `K ≤ H`, the smooth `K`-fixed dual `Ṽ^K` is
   linearly isomorphic to the algebraic dual `(V^K)*`.
2. If `π` is irreducible and admissible, its smooth contragredient `π̃` is irreducible.
3. If `π` is irreducible and admissible and has one nonzero matrix coefficient with
   support compact modulo `Z`, then every matrix coefficient of `π` has support
   compact modulo `Z`.
4. Without assuming admissibility: if `π` is irreducible with a central character
   and admits a nonzero vector `v₀` whose matrix coefficients `g ↦ ℓ (π g v₀)`
   all have support compact modulo `Z`, then `π` is admissible and every matrix
   coefficient of `π` has support compact modulo `Z`.
-/

namespace OMA.S_mo_292663

/-- A totally disconnected locally compact (locally profinite / td-) group: every open
neighborhood of the identity contains a compact open subgroup. -/
class IsTDGroup (H : Type*) [Group H] [TopologicalSpace H] : Prop where
  exists_compact_open :
    ∀ U : Set H, IsOpen U → (1 : H) ∈ U →
      ∃ K : Subgroup H, IsCompact (K : Set H) ∧ IsOpen (K : Set H) ∧ (K : Set H) ⊆ U

/-- A smooth representation of a topological group `H` on a `k`-vector space `V`:
every vector is stabilized by some compact open subgroup of `H`. -/
structure SmoothRep (H : Type*) [Group H] [TopologicalSpace H]
    (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] where
  toFun : H →* (V →ₗ[k] V)
  smooth :
    ∀ v : V, ∃ K : Subgroup H,
      IsCompact (K : Set H) ∧ IsOpen (K : Set H) ∧ ∀ g ∈ K, toFun g v = v

/-- The subspace `V^K` of vectors fixed by a subgroup `K ≤ H`. -/
def fixedSubspace {H : Type*} [Group H] [TopologicalSpace H]
    {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H) : Submodule k V where
  carrier := {v : V | ∀ g ∈ K, π.toFun g v = v}
  add_mem' {u v} hu hv g hg := by rw [map_add, hu g hg, hv g hg]
  zero_mem' g _ := map_zero _
  smul_mem' a {v} hv g hg := by rw [map_smul, hv g hg]

/-- A smooth representation is admissible if `V^K` is finite-dimensional for every
compact open subgroup `K ≤ H`. -/
def IsAdmissible {H : Type*} [Group H] [TopologicalSpace H]
    {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) : Prop :=
  ∀ K : Subgroup H, IsCompact (K : Set H) → IsOpen (K : Set H) →
    Module.Finite k (fixedSubspace π K)

/-- A smooth representation is irreducible if `V` is nontrivial and has no proper
nonzero `H`-invariant subspaces. -/
def IsIrreducible {H : Type*} [Group H] [TopologicalSpace H]
    {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule k V, (∀ g : H, ∀ v ∈ W, π.toFun g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The contragredient action `(g • ℓ)(v) = ℓ(π(g⁻¹) v)` on the full algebraic dual `V*`. -/
def contragredientAction {H : Type*} [Group H] [TopologicalSpace H]
    {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (g : H) (ℓ : Module.Dual k V) : Module.Dual k V :=
  ℓ.comp (π.toFun g⁻¹)

/-- The smooth dual (contragredient space) `Ṽ ≤ V*` of functionals stabilized by some
compact open subgroup of `H`. -/
def SmoothDual {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [IsTDGroup H] {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) : Submodule k (Module.Dual k V) where
  carrier :=
    {ℓ : Module.Dual k V |
      ∃ K : Subgroup H, IsCompact (K : Set H) ∧ IsOpen (K : Set H) ∧
        ∀ g ∈ K, contragredientAction π g ℓ = ℓ}
  zero_mem' := by
    rcases IsTDGroup.exists_compact_open (Set.univ : Set H) isOpen_univ trivial with ⟨K, hKc, hKo, _⟩
    exact ⟨K, hKc, hKo, fun _ _ => LinearMap.ext fun _ => rfl⟩
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ := by
    rcases h₁ with ⟨K₁, hK₁c, hK₁o, hK₁⟩
    rcases h₂ with ⟨K₂, hK₂c, hK₂o, hK₂⟩
    refine ⟨K₁ ⊓ K₂, ?_, hK₁o.inter hK₂o, fun g hg => ?_⟩
    · have hK₂cl : IsClosed (K₂ : Set H) := by
        rw [← isOpen_compl_iff]
        have heq : (K₂ : Set H)ᶜ = ⋃ x ∈ (K₂ : Set H)ᶜ, (fun y => x * y) '' (K₂ : Set H) := by
          ext y
          simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
          constructor
          · intro hy
            exact ⟨y, hy, 1, K₂.one_mem, mul_one y⟩
          · rintro ⟨x, hx, z, hz, rfl⟩ hxz
            exact hx (by simpa [mul_inv_cancel_right] using K₂.mul_mem hxz (K₂.inv_mem hz))
        rw [heq]
        exact isOpen_biUnion fun x _ => (Homeomorph.mulLeft x).isOpenMap _ hK₂o
      exact hK₁c.inter_right hK₂cl
    · ext v
      have h1 : ℓ₁ (π.toFun g⁻¹ v) = ℓ₁ v := LinearMap.congr_fun (hK₁ g hg.1) v
      have h2 : ℓ₂ (π.toFun g⁻¹ v) = ℓ₂ v := LinearMap.congr_fun (hK₂ g hg.2) v
      change ℓ₁ (π.toFun g⁻¹ v) + ℓ₂ (π.toFun g⁻¹ v) = ℓ₁ v + ℓ₂ v
      rw [h1, h2]
  smul_mem' a {ℓ} h := by
    rcases h with ⟨K, hKc, hKo, hK⟩
    refine ⟨K, hKc, hKo, fun g hg => ?_⟩
    ext v
    have hv : ℓ (π.toFun g⁻¹ v) = ℓ v := LinearMap.congr_fun (hK g hg) v
    change a * ℓ (π.toFun g⁻¹ v) = a * ℓ v
    rw [hv]

/-- The smooth contragredient linear endomorphism induced by `g : H` on `SmoothDual π`. -/
def smoothDualMap {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [IsTDGroup H] {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (g : H) : SmoothDual π →ₗ[k] SmoothDual π where
  toFun ℓ :=
    ⟨contragredientAction π g ℓ.1, by
      rcases ℓ.2 with ⟨K, hKc, hKo, hK⟩
      let hhomeo : Homeomorph H H :=
        (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
      let Kg : Subgroup H :=
        { carrier := hhomeo '' (K : Set H)
          mul_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            refine ⟨x * y, K.mul_mem hx hy, ?_⟩
            change g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹)
            simp only [mul_assoc, inv_mul_cancel_left]
          one_mem' := ⟨1, K.one_mem, by change g * 1 * g⁻¹ = 1; simp⟩
          inv_mem' := by
            rintro _ ⟨x, hx, rfl⟩
            refine ⟨x⁻¹, K.inv_mem hx, ?_⟩
            change g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹
            simp only [mul_inv_rev, inv_inv, mul_assoc] }
      refine ⟨Kg, hKc.image hhomeo.continuous, hhomeo.isOpenMap _ hKo, fun x hx => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩
      ext v
      change ℓ.1 ((π.toFun g⁻¹ * π.toFun (g * y * g⁻¹)⁻¹) v) = ℓ.1 (π.toFun g⁻¹ v)
      have hinv : g⁻¹ * (g * y * g⁻¹)⁻¹ = y⁻¹ * g⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      rw [← map_mul, hinv, map_mul]
      exact LinearMap.congr_fun (hK y hy) (π.toFun g⁻¹ v)⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- The smooth contragredient representation `π̃` on `SmoothDual π`. -/
def smoothDualRep {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [IsTDGroup H] {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) : SmoothRep H k (SmoothDual π) where
  toFun :=
    { toFun := smoothDualMap π
      map_one' := by
        apply LinearMap.ext; intro ℓ
        rw [Module.End.one_apply]
        apply Subtype.ext; apply LinearMap.ext; intro v
        change ℓ.1 (π.toFun 1⁻¹ v) = ℓ.1 v
        rw [inv_one, map_one, Module.End.one_apply]
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro ℓ
        rw [Module.End.mul_apply]
        apply Subtype.ext; apply LinearMap.ext; intro v
        change ℓ.1 (π.toFun (g₁ * g₂)⁻¹ v) = ℓ.1 (π.toFun g₂⁻¹ (π.toFun g₁⁻¹ v))
        rw [mul_inv_rev, map_mul, Module.End.mul_apply] }
  smooth := fun ℓ => by
    rcases ℓ.2 with ⟨K, hKc, hKo, hK⟩
    exact ⟨K, hKc, hKo, fun g hg => Subtype.ext (hK g hg)⟩

/-- Matrix coefficient `c_{v, ℓ}(g) = ℓ(π(g) v)` for `v ∈ V` and `ℓ ∈ Ṽ`. -/
def matrixCoeff {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [IsTDGroup H] {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (v : V) (ℓ : SmoothDual π) (g : H) : k :=
  ℓ.1 (π.toFun g v)

/-- A function `f : H → k` has compact support modulo the center `Z = Subgroup.center H`
if its support is contained in `Z · C` for some compact subset `C ⊆ H`. -/
def HasCompactSupportModCenter {H : Type*} [Group H] [TopologicalSpace H]
    {k : Type*} [Zero k] (f : H → k) : Prop :=
  ∃ C : Set H, IsCompact C ∧
    ∀ g : H, f g ≠ 0 → ∃ z ∈ Subgroup.center H, ∃ c ∈ C, g = z * c

/-- A smooth representation `π` has central character `ω : Z → kˣ` if every central
element `z ∈ Z` acts as the scalar `ω(z)`. -/
def HasCentralCharacter {H : Type*} [Group H] [TopologicalSpace H]
    {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (ω : Subgroup.center H →* kˣ) : Prop :=
  ∀ (z : Subgroup.center H) (v : V), π.toFun z.1 v = (ω z : k) • v

/-- Main theorem (MO-292663 / general td-group Theorem 5.3 without `GL₂` restriction):
1. Level-`K` smooth duality `Ṽ^K ≃ (V^K)*` for every compact open subgroup `K ≤ H`.
2. Irreducibility of the smooth contragredient `π̃` for irreducible admissible `π`.
3. Propagation of compact-modulo-center support from one nonzero matrix coefficient
   to all matrix coefficients for irreducible admissible `π` of any td-group `H`.
4. Admissibility (and full compact-modulo-center propagation) for any irreducible smooth
   representation `π` of any td-group `H` with central character having a nonzero vector
   whose smooth matrix coefficients are compactly supported modulo the center. -/
theorem main :
    ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsTDGroup H]
      {k : Type} [Field k] [CharZero k]
      {V : Type} [AddCommGroup V] [Module k V]
      (π : SmoothRep H k V),
    (∀ K : Subgroup H, IsCompact (K : Set H) → IsOpen (K : Set H) →
      Nonempty (fixedSubspace (smoothDualRep π) K ≃ₗ[k] Module.Dual k (fixedSubspace π K))) ∧
    (IsIrreducible π → IsAdmissible π → IsIrreducible (smoothDualRep π)) ∧
    (IsIrreducible π → IsAdmissible π →
      (∃ (v₀ : V) (ℓ₀ : SmoothDual π),
        (∃ g : H, matrixCoeff π v₀ ℓ₀ g ≠ 0) ∧
        HasCompactSupportModCenter (matrixCoeff π v₀ ℓ₀)) →
      ∀ (v : V) (ℓ : SmoothDual π), HasCompactSupportModCenter (matrixCoeff π v ℓ)) ∧
    (IsIrreducible π →
      (∃ ω : Subgroup.center H →* kˣ, HasCentralCharacter π ω) →
      (∃ v₀ : V, v₀ ≠ 0 ∧ ∀ ℓ : SmoothDual π, HasCompactSupportModCenter (matrixCoeff π v₀ ℓ)) →
      IsAdmissible π ∧
        ∀ (v : V) (ℓ : SmoothDual π), HasCompactSupportModCenter (matrixCoeff π v ℓ)) := by
  sorry

end OMA.S_mo_292663
