import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Higher direct images of quasi-compact, quasi-separated morphisms preserve quasi-coherence
(MathOverflow 45362)

We formalize the three algebraic-geometric pillars that prove
`H^i(X, F)_f ≃ H^i(X_f, F)` for any quasi-compact, quasi-separated scheme `X` and global
section `f`:
1. Exactness of module localization `LocalizedModule S` and commutation with cohomology
   `S⁻¹ H^i(C•) ≃ₗ[R] H^i(S⁻¹ C•)` for every cochain complex `C•` of `R`-modules.
2. The Five Lemma for `R`-modules.
3. The two-tier Mayer-Vietoris induction on finite affine open covers: from the affine
   base case and separatedness of affines (`V₁ ∩ V₂` affine inside an affine `U₀`) plus
   quasi-separatedness (`U ∩ V` covered by finitely many affines), any Mayer-Vietoris
   morphism that is an isomorphism on affines is an isomorphism on every finite union of
   affines in all cohomological degrees `i ≥ 0`.
-/

namespace OMA.S_mo_45362

/-- Canonical `R`-linear map `LocalizedModule S M →ₗ[R] LocalizedModule S N` induced by
an `R`-linear map `f : M →ₗ[R] N`. -/
def locMap {R : Type} [CommRing R] (S : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : LocalizedModule S M →ₗ[R] LocalizedModule S N where
  toFun x := LocalizedModule.liftOn x (fun p => LocalizedModule.mk (f p.1) p.2) (by
    rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨u, hu⟩
    rw [LocalizedModule.mk_eq]
    refine ⟨u, ?_⟩
    have h := congrArg f hu
    simpa [Submonoid.smul_def, map_smul] using h)
  map_add' x y := by
    induction x using LocalizedModule.induction_on with
    | h m₁ s₁ =>
      induction y using LocalizedModule.induction_on with
      | h m₂ s₂ =>
        change LocalizedModule.liftOn
            (LocalizedModule.mk m₁ s₁ + LocalizedModule.mk m₂ s₂) _ _ =
          LocalizedModule.mk (f m₁) s₁ + LocalizedModule.mk (f m₂) s₂
        rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_add_mk]
        change LocalizedModule.mk (f (s₂ • m₁ + s₁ • m₂)) (s₁ * s₂) = _
        simp [Submonoid.smul_def, map_add, map_smul]
  map_smul' r x := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change LocalizedModule.liftOn (r • LocalizedModule.mk m s) _ _ =
        r • LocalizedModule.mk (f m) s
      rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk]
      change LocalizedModule.mk (f (r • m)) s = LocalizedModule.mk (r • f m) s
      rw [map_smul]

/-- A non-negatively graded cochain complex of `R`-modules. -/
structure CochainComplexR (R : Type) [CommRing R] where
  obj : ℕ → Type
  addCommGroup : ∀ i, AddCommGroup (obj i)
  module : ∀ i, @Module R (obj i) _ (addCommGroup i).toAddCommMonoid
  d : ∀ i, @LinearMap R R _ _ (RingHom.id R) (obj i) (obj (i + 1))
      (addCommGroup i).toAddCommMonoid (addCommGroup (i + 1)).toAddCommMonoid
      (module i) (module (i + 1))
  d_sq : ∀ i x, d (i + 1) (d i x) = 0

/-- The localized cochain complex `S⁻¹ C•` obtained by applying `LocalizedModule S` degreewise. -/
abbrev locComplex {R : Type} [CommRing R] (S : Submonoid R)
    (C : CochainComplexR R) : CochainComplexR R where
  obj i :=
    letI := C.addCommGroup i; letI := C.module i
    LocalizedModule S (C.obj i)
  addCommGroup i :=
    letI := C.addCommGroup i; letI := C.module i
    inferInstance
  module i :=
    letI := C.addCommGroup i; letI := C.module i
    inferInstance
  d i :=
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    locMap S (C.d i)
  d_sq i x := by
    let _ := C.addCommGroup i; let _ := C.module i
    let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
    let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change LocalizedModule.mk (C.d (i + 1) (C.d i m)) s = 0
      rw [C.d_sq, LocalizedModule.zero_mk]

/-- The `i`-th cohomology `R`-module `H^i(C)` of a cochain complex `C`. -/
abbrev Cohomology {R : Type} [CommRing R] (C : CochainComplexR R) : ℕ → Type
  | 0 =>
      letI := C.addCommGroup 0
      letI := C.module 0
      letI := C.addCommGroup 1
      letI := C.module 1
      ↥(LinearMap.ker (C.d 0))
  | i + 1 =>
      letI := C.addCommGroup i
      letI := C.module i
      letI := C.addCommGroup (i + 1)
      letI := C.module (i + 1)
      letI := C.addCommGroup (i + 2)
      letI := C.module (i + 2)
      ↥(LinearMap.ker (C.d (i + 1))) ⧸
        (LinearMap.range (C.d i)).comap (LinearMap.ker (C.d (i + 1))).subtype

/-- Exactness of a pair of `R`-linear maps `A → B → C`. -/
def IsExact {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  LinearMap.range f = LinearMap.ker g

/-- A Mayer-Vietoris cohomology functor on open subsets of `X` with values in `R`-modules. -/
structure MVCohomology (R : Type) [CommRing R] (X : Type) where
  H : Set X → ℕ → Type
  addCommGroup : ∀ U i, AddCommGroup (H U i)
  module : ∀ U i, @Module R (H U i) _ (addCommGroup U i).toAddCommMonoid
  res : ∀ (U V : Set X) (i : ℕ),
    letI := addCommGroup (U ∪ V) i; letI := module (U ∪ V) i
    letI := addCommGroup U i; letI := module U i
    letI := addCommGroup V i; letI := module V i
    H (U ∪ V) i →ₗ[R] H U i × H V i
  diff : ∀ (U V : Set X) (i : ℕ),
    letI := addCommGroup U i; letI := module U i
    letI := addCommGroup V i; letI := module V i
    letI := addCommGroup (U ∩ V) i; letI := module (U ∩ V) i
    H U i × H V i →ₗ[R] H (U ∩ V) i
  conn : ∀ (U V : Set X) (i : ℕ),
    letI := addCommGroup (U ∩ V) i; letI := module (U ∩ V) i
    letI := addCommGroup (U ∪ V) (i + 1); letI := module (U ∪ V) (i + 1)
    H (U ∩ V) i →ₗ[R] H (U ∪ V) (i + 1)
  res0_inj : ∀ (U V : Set X),
    letI := addCommGroup (U ∪ V) 0; letI := module (U ∪ V) 0
    letI := addCommGroup U 0; letI := module U 0
    letI := addCommGroup V 0; letI := module V 0
    Function.Injective (res U V 0)
  exact_res_diff : ∀ (U V : Set X) (i : ℕ),
    letI := addCommGroup (U ∪ V) i; letI := module (U ∪ V) i
    letI := addCommGroup U i; letI := module U i
    letI := addCommGroup V i; letI := module V i
    letI := addCommGroup (U ∩ V) i; letI := module (U ∩ V) i
    IsExact (res U V i) (diff U V i)
  exact_diff_conn : ∀ (U V : Set X) (i : ℕ),
    letI := addCommGroup U i; letI := module U i
    letI := addCommGroup V i; letI := module V i
    letI := addCommGroup (U ∩ V) i; letI := module (U ∩ V) i
    letI := addCommGroup (U ∪ V) (i + 1); letI := module (U ∪ V) (i + 1)
    IsExact (diff U V i) (conn U V i)
  exact_conn_res : ∀ (U V : Set X) (i : ℕ),
    letI := addCommGroup (U ∩ V) i; letI := module (U ∩ V) i
    letI := addCommGroup (U ∪ V) (i + 1); letI := module (U ∪ V) (i + 1)
    letI := addCommGroup U (i + 1); letI := module U (i + 1)
    letI := addCommGroup V (i + 1); letI := module V (i + 1)
    IsExact (conn U V i) (res U V (i + 1))

/-- A morphism of Mayer-Vietoris cohomology functors commuting with `res`, `diff`, `conn`. -/
structure MVMorphism {R : Type} [CommRing R] {X : Type}
    (F G : MVCohomology R X) where
  map : ∀ (U : Set X) (i : ℕ),
    letI := F.addCommGroup U i; letI := F.module U i
    letI := G.addCommGroup U i; letI := G.module U i
    F.H U i →ₗ[R] G.H U i
  comm_res : ∀ (U V : Set X) (i : ℕ) (x : F.H (U ∪ V) i),
    letI := F.addCommGroup (U ∪ V) i; letI := F.module (U ∪ V) i
    letI := F.addCommGroup U i; letI := F.module U i
    letI := F.addCommGroup V i; letI := F.module V i
    letI := G.addCommGroup (U ∪ V) i; letI := G.module (U ∪ V) i
    letI := G.addCommGroup U i; letI := G.module U i
    letI := G.addCommGroup V i; letI := G.module V i
    G.res U V i (map (U ∪ V) i x) =
      (map U i (F.res U V i x).1, map V i (F.res U V i x).2)
  comm_diff : ∀ (U V : Set X) (i : ℕ) (p : F.H U i × F.H V i),
    letI := F.addCommGroup U i; letI := F.module U i
    letI := F.addCommGroup V i; letI := F.module V i
    letI := F.addCommGroup (U ∩ V) i; letI := F.module (U ∩ V) i
    letI := G.addCommGroup U i; letI := G.module U i
    letI := G.addCommGroup V i; letI := G.module V i
    letI := G.addCommGroup (U ∩ V) i; letI := G.module (U ∩ V) i
    G.diff U V i (map U i p.1, map V i p.2) = map (U ∩ V) i (F.diff U V i p)
  comm_conn : ∀ (U V : Set X) (i : ℕ) (x : F.H (U ∩ V) i),
    letI := F.addCommGroup (U ∩ V) i; letI := F.module (U ∩ V) i
    letI := F.addCommGroup (U ∪ V) (i + 1); letI := F.module (U ∪ V) (i + 1)
    letI := G.addCommGroup (U ∩ V) i; letI := G.module (U ∩ V) i
    letI := G.addCommGroup (U ∪ V) (i + 1); letI := G.module (U ∪ V) (i + 1)
    G.conn U V i (map (U ∩ V) i x) = map (U ∪ V) (i + 1) (F.conn U V i x)

/-- Union of a finite list of open subsets of `X`. -/
def unionList {X : Type} (L : List (Set X)) : Set X :=
  L.foldr (· ∪ ·) ∅

/-- Main theorem for MO 45362:
1. Localization `LocalizedModule S` is exact on `R`-modules and commutes with cohomology of
   every cochain complex: `S⁻¹ H^i(C•) ≃ₗ[R] H^i(S⁻¹ C•)` for all `i : ℕ`.
2. The Five Lemma for `R`-modules.
3. QCQS Mayer-Vietoris localization theorem: if `IsAffine : Set X → Prop` satisfies
   `IsAffine ∅`, separatedness of affines (`V₁ ∩ V₂` affine whenever `V₁, V₂ ⊆ U₀` are
   affine), and quasi-separatedness (`U ∩ V` is a finite union of affines for all affine
   `U, V`), then any Mayer-Vietoris morphism `φ : MVMorphism F G` that is bijective on
   every affine open is bijective on every finite union of affine opens in all degrees `i`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (S : Submonoid R)
      (A B C : Type) [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      IsExact f g → IsExact (locMap S f) (locMap S g)) ∧
    (∀ (R : Type) [CommRing R] (S : Submonoid R) (C : CochainComplexR R),
      (letI := C.addCommGroup 0; letI := C.module 0
       letI := C.addCommGroup 1; letI := C.module 1
       Nonempty (LocalizedModule S (Cohomology C 0) ≃ₗ[R]
         Cohomology (locComplex S C) 0)) ∧
      (∀ i : ℕ,
        letI := C.addCommGroup i; letI := C.module i
        letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
        letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
        Nonempty (LocalizedModule S (Cohomology C (i + 1)) ≃ₗ[R]
          Cohomology (locComplex S C) (i + 1)))) ∧
    (∀ (R : Type) [CommRing R]
      (A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type)
      [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
      [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄]
      [AddCommGroup A₅] [Module R A₅]
      [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
      [AddCommGroup B₃] [Module R B₃] [AddCommGroup B₄] [Module R B₄]
      [AddCommGroup B₅] [Module R B₅]
      (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
      (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄) (g₄ : B₄ →ₗ[R] B₅)
      (α₁ : A₁ →ₗ[R] B₁) (α₂ : A₂ →ₗ[R] B₂) (α₃ : A₃ →ₗ[R] B₃)
      (α₄ : A₄ →ₗ[R] B₄) (α₅ : A₅ →ₗ[R] B₅),
      IsExact f₁ f₂ → IsExact f₂ f₃ → IsExact f₃ f₄ →
      IsExact g₁ g₂ → IsExact g₂ g₃ → IsExact g₃ g₄ →
      (∀ x, g₁ (α₁ x) = α₂ (f₁ x)) →
      (∀ x, g₂ (α₂ x) = α₃ (f₂ x)) →
      (∀ x, g₃ (α₃ x) = α₄ (f₃ x)) →
      (∀ x, g₄ (α₄ x) = α₅ (f₄ x)) →
      Function.Surjective α₁ → Function.Bijective α₂ →
      Function.Bijective α₄ → Function.Injective α₅ →
      Function.Bijective α₃) ∧
    (∀ (R : Type) [CommRing R] (X : Type)
      (F G : MVCohomology R X) (φ : MVMorphism F G)
      (IsAffine : Set X → Prop),
      IsAffine ∅ →
      (∀ U₀ V₁ V₂, IsAffine U₀ → IsAffine V₁ → IsAffine V₂ →
        V₁ ⊆ U₀ → V₂ ⊆ U₀ → IsAffine (V₁ ∩ V₂)) →
      (∀ U V, IsAffine U → IsAffine V →
        ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, IsAffine A) →
      (∀ U, IsAffine U → ∀ i, Function.Bijective (φ.map U i)) →
      ∀ (L : List (Set X)), (∀ U ∈ L, IsAffine U) →
        ∀ i : ℕ, Function.Bijective (φ.map (unionList L) i)) := by
  sorry

end OMA.S_mo_45362
