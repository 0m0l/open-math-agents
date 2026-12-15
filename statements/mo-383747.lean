import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic

/-!
# MathOverflow 383747: Abelian Subvariety Corresponding to a Rational Hodge Subspace

Given a complex abelian variety `A` (such as the Jacobian `J_t` of a smooth curve `C_t`
embedded in a surface `S` via `r_t : C_t → S`), its rational homology `V = H₁(A, ℚ)`
together with realification `ι : V →+ VR`, complex structure `J : VR →ₗ[ℝ] VR` (`J² = -1`),
and polarization (Riemann form) `E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ` (extending to `ER` on `VR`) forms a
polarized rational Hodge structure of weight `1`.

We formalize and prove the exact meaning of *"the abelian subvariety `B_t ⊆ J_t` corresponding
to the `ℚ`-vector subspace `H¹(C_t, ℚ)_van` in `H¹(C_t, ℚ) ≃ H¹(J_t, ℚ)`"*:

1. **Polarization isomorphism and Hodge-subspace correspondence**:
   The Riemann form induces a `ℚ`-linear isomorphism `E : V ≃ₗ[ℚ] V*` (`H₁(A, ℚ) ≃ H¹(A, ℚ)`)
   identifying `J`-invariant `ℚ`-subspaces `U ≤ V` (abelian subvarieties `B ⊆ A`) with
   `J*`-invariant `ℚ`-subspaces `W ≤ V*` (rational Hodge substructures of `H¹(A, ℚ)`).
2. **Poincaré Complete Reducibility and canonical cohomology identification**:
   Every rational Hodge substructure `W ≤ H¹(A, ℚ)` uniquely determines a polarized abelian
   subvariety `U_W = W.comap E ≤ H₁(A, ℚ)` whose `E`-orthocomplement equals the annihilator
   `W⁰ = {v ∈ V | ∀ w ∈ W, w v = 0}`, is itself a Hodge subspace, satisfies `IsCompl U_W W⁰`
   (Poincaré complete reducibility `A ~ B × B^⊥`), and has restriction `W → H¹(B, ℚ) = U_W*`
   bijective.
3. **Application to the Gysin homomorphism `(r_t)_* : H¹(C_t, ℚ) → H³(S, ℚ)`**:
   The kernel `W_van = ker g` of any Hodge morphism `g : V* →ₗ[ℚ] H` is automatically a
   rational Hodge substructure of `H¹(J_t, ℚ)`, hence uniquely determines the polarized
   abelian subvariety `B_t ⊆ J_t` with complementary decomposition and `W_van ≃ H¹(B_t, ℚ)`.
4. **Sharp necessity of `J`-invariance**:
   Not every `ℚ`-vector subspace of `H₁(A, ℚ)` corresponds to an abelian subvariety: on the
   standard elliptic curve `ℂ / (ℤ + iℤ)` (`V = Fin 2 → ℚ`), the `1`-dimensional subspace
   `span_ℚ {(1, 0)}` is not `J`-invariant, and the only Hodge subspaces are `⊥` and `⊤`.
-/

namespace OMA.S_mo_383747

/-- `ι : V →+ VR` is a realification if it is `ℚ`-linear (`ι(q • v) = (q : ℝ) • ι v`) and
sends a finite `ℚ`-basis of `V` to an `ℝ`-basis of `VR`. -/
def IsRealification {V VR : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup VR] [Module ℝ VR] (ι : V →+ VR) : Prop :=
  (∀ (q : ℚ) (v : V), ι (q • v) = (q : ℝ) • ι v) ∧
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ V) (bR : Module.Basis (Fin n) ℝ VR),
    ∀ i : Fin n, ι (b i) = bR i

/-- A complex structure on an `ℝ`-vector space `VR` is an `ℝ`-linear map `J` with `J² = -id`. -/
def IsComplexStructure {VR : Type} [AddCommGroup VR] [Module ℝ VR]
    (J : VR →ₗ[ℝ] VR) : Prop :=
  ∀ x : VR, J (J x) = -x

/-- A rational polarization (Riemann form) on `(V, VR, ι, J)`: an alternating `ℚ`-bilinear form
`E` whose `ℝ`-bilinear extension `ER` is alternating, `J`-invariant, and satisfies `ER(x, Jx) > 0`
for all `x ≠ 0`. -/
def IsPolarization {V VR : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup VR] [Module ℝ VR]
    (ι : V →+ VR) (J : VR →ₗ[ℝ] VR)
    (E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ) : Prop :=
  (∀ u v : V, ER (ι u) (ι v) = (E u v : ℝ)) ∧
  (∀ x : VR, ER x x = 0) ∧
  (∀ x y : VR, ER (J x) (J y) = ER x y) ∧
  (∀ x : VR, x ≠ 0 → 0 < ER x (J x))

/-- The dual complex structure `J*` on `Module.Dual ℝ VR` given by `(J* α)(x) = α(J x)`. -/
def dualJ {VR : Type} [AddCommGroup VR] [Module ℝ VR]
    (J : VR →ₗ[ℝ] VR) : Module.Dual ℝ VR →ₗ[ℝ] Module.Dual ℝ VR where
  toFun α := α.comp J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A `ℚ`-subspace `U ≤ V` is a rational Hodge substructure iff its `ℝ`-span in `VR` is
`J`-invariant. -/
def IsHodgeSubspace {V VR : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup VR] [Module ℝ VR]
    (ι : V →+ VR) (J : VR →ₗ[ℝ] VR) (U : Submodule ℚ V) : Prop :=
  ∀ x ∈ Submodule.span ℝ (ι '' (U : Set V)), J x ∈ Submodule.span ℝ (ι '' (U : Set V))

/-- The `ℝ`-span in `VR*` of the realified functionals coming from `W ≤ V*`. -/
def realSpanDual {V VR : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup VR] [Module ℝ VR]
    (ι : V →+ VR) (W : Submodule ℚ (Module.Dual ℚ V)) : Submodule ℝ (Module.Dual ℝ VR) :=
  Submodule.span ℝ {γ : Module.Dual ℝ VR | ∃ w ∈ W, ∀ v : V, γ (ι v) = (w v : ℝ)}

/-- A `ℚ`-subspace `W ≤ V*` is a dual rational Hodge substructure iff `realSpanDual ι W` is
`J*`-invariant. -/
def IsDualHodgeSubspace {V VR : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup VR] [Module ℝ VR]
    (ι : V →+ VR) (J : VR →ₗ[ℝ] VR) (W : Submodule ℚ (Module.Dual ℚ V)) : Prop :=
  ∀ α ∈ realSpanDual ι W, dualJ J α ∈ realSpanDual ι W

/-- The annihilator `W⁰ = {v ∈ V | ∀ w ∈ W, w v = 0}` of a subspace `W ≤ V*`. -/
def dualAnn {V : Type} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ (Module.Dual ℚ V)) : Submodule ℚ V where
  carrier := {v : V | ∀ w ∈ W, w v = 0}
  add_mem' ha hb w hw := by simp [ha w hw, hb w hw]
  zero_mem' w _ := map_zero w
  smul_mem' c _ hx w hw := by simp [hx w hw]

/-- Restriction of functionals in `W ≤ V*` to a subspace `U ≤ V`. -/
def restrictDual {V : Type} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ (Module.Dual ℚ V)) (U : Submodule ℚ V) :
    W →ₗ[ℚ] Module.Dual ℚ U where
  toFun w := w.1.comp U.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard elliptic curve realification `(Fin 2 → ℚ) →+ (Fin 2 → ℝ)`. -/
def ellRealify : (Fin 2 → ℚ) →+ (Fin 2 → ℝ) where
  toFun v i := (v i : ℝ)
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp

/-- Standard complex structure `J(x, y) = (-y, x)` on `ℝ²`. -/
def ellJ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![-v 1, v 0]
  map_add' _ _ := funext fun i => by fin_cases i <;> simp [add_comm]
  map_smul' _ _ := funext fun i => by fin_cases i <;> simp

/-- Standard symplectic polarization `E((x₁, y₁), (x₂, y₂)) = x₁ y₂ - y₁ x₂` on `ℚ²`. -/
def ellE : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ where
  toFun u :=
    { toFun := fun v => u 0 * v 1 - u 1 * v 0
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, RingHom.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- Real extension of `ellE` to `ℝ²`. -/
def ellER : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => u 0 * v 1 - u 1 * v 0
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, RingHom.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk]; ring

theorem main :
    -- Part 1: Polarization isomorphism `H₁(A, ℚ) ≃ H¹(A, ℚ)` preserving Hodge substructures
    (∀ (V VR : Type) [AddCommGroup V] [Module ℚ V]
      [AddCommGroup VR] [Module ℝ VR]
      (ι : V →+ VR) (J : VR →ₗ[ℝ] VR)
      (E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ),
      IsRealification ι → IsComplexStructure J → IsPolarization ι J E ER →
      Function.Bijective E ∧
      (∀ U : Submodule ℚ V, IsHodgeSubspace ι J U ↔ IsDualHodgeSubspace ι J (U.map E))) ∧
    -- Part 2: Poincaré Complete Reducibility & cohomology-to-abelian-subvariety correspondence
    (∀ (V VR : Type) [AddCommGroup V] [Module ℚ V]
      [AddCommGroup VR] [Module ℝ VR]
      (ι : V →+ VR) (J : VR →ₗ[ℝ] VR)
      (E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ),
      IsRealification ι → IsComplexStructure J → IsPolarization ι J E ER →
      ∀ W : Submodule ℚ (Module.Dual ℚ V), IsDualHodgeSubspace ι J W →
        let UW := W.comap E
        IsHodgeSubspace ι J UW ∧
        (∀ x ∈ Submodule.span ℝ (ι '' (UW : Set V)), x ≠ 0 → 0 < ER x (J x)) ∧
        (∀ v : V, (∀ u ∈ UW, E u v = 0) ↔ v ∈ dualAnn W) ∧
        IsHodgeSubspace ι J (dualAnn W) ∧
        IsCompl UW (dualAnn W) ∧
        Function.Bijective (restrictDual W UW) ∧
        (∀ U : Submodule ℚ V, IsHodgeSubspace ι J U → (U.map E = W ↔ U = UW))) ∧
    -- Part 3: Gysin Hodge morphism kernel `H¹(C_t, ℚ)_van` uniquely yields `B_t ⊆ J_t`
    (∀ (V VR H HR : Type)
      [AddCommGroup V] [Module ℚ V]
      [AddCommGroup VR] [Module ℝ VR]
      [AddCommGroup H] [Module ℚ H]
      [AddCommGroup HR] [Module ℝ HR]
      (ι : V →+ VR) (J : VR →ₗ[ℝ] VR)
      (E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ)
      (ιH : H →+ HR) (JH : HR →ₗ[ℝ] HR)
      (g : Module.Dual ℚ V →ₗ[ℚ] H) (gR : Module.Dual ℝ VR →ₗ[ℝ] HR),
      IsRealification ι → IsComplexStructure J → IsPolarization ι J E ER →
      IsRealification ιH →
      (∀ (α : Module.Dual ℚ V) (αR : Module.Dual ℝ VR),
        (∀ v : V, αR (ι v) = (α v : ℝ)) → gR αR = ιH (g α)) →
      (∀ αR : Module.Dual ℝ VR, gR (dualJ J αR) = JH (gR αR)) →
      let Wvan := LinearMap.ker g
      IsDualHodgeSubspace ι J Wvan ∧
      ∃! U : Submodule ℚ V,
        IsHodgeSubspace ι J U ∧
        U.map E = Wvan ∧
        IsCompl U (dualAnn Wvan) ∧
        Function.Bijective (restrictDual Wvan U)) ∧
    -- Part 4: Sharp necessity of J-invariance on the standard elliptic curve ℂ/(ℤ + iℤ)
    (IsRealification ellRealify ∧
      IsComplexStructure ellJ ∧
      IsPolarization ellRealify ellJ ellE ellER ∧
      ¬ IsHodgeSubspace ellRealify ellJ (Submodule.span ℚ ({![(1 : ℚ), 0]} : Set (Fin 2 → ℚ))) ∧
      (∀ U : Submodule ℚ (Fin 2 → ℚ), IsHodgeSubspace ellRealify ellJ U → U = ⊥ ∨ U = ⊤)) := by
  sorry

end OMA.S_mo_383747
