import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.LaurentSeries

/-!
# Monoidal Jantzen filtrations: Associativity Conjecture

Source: https://arxiv.org/abs/2402.13544
Authors: Ryo Fujita, David Hernandez

Let `A` be a bialgebra over a field `k` (Section 2.1, Example 2.1 of Fujita-Hernandez, *Monoidal
Jantzen filtrations*, Adv. Math. 495 (2026), 110963, arXiv:2402.13544v5), let `C` be a monoidal
Serre subcategory of finite-dimensional left `A`-modules, let `({L_j}_{j in J}, <=)` (`J ⊆ ℤ`) be
a PBW-theory of `C` (Definition 2.4), and let `{\tilde{L}_j}_{j in J}` be a consistent generically
commutative deformation of `{L_j}_{j in J}` over `𝒪 = k⟦z⟧` with fraction field `𝒦 = k⸨z⸩` and
renormalized `R`-matrices satisfying the quantum Yang-Baxter relation modulo `𝒪ˣ` (Definitions 2.7
and 2.11). The monoidal Jantzen filtration `F_• M(ε)` (Definition 2.14, equation (2.11)) yields
elements `[M(ε)]_t` in the `ℤ[t^{±1/2}]`-module `K(C)_t = K(C) ⊗_ℤ ℤ[t^{±1/2}]` and, for a
skew-symmetric bilinear map `γ : ℕ^{⊕ J} × ℕ^{⊕ J} → (1/2)ℤ`, a `ℤ[t^{±1/2}]`-bilinear product
`[M(d)]_t * [M(d')]_t = t^{γ(d, d')} [M(d) ⊗ M(d')]_t` on the basis `{[M(d)]_t}`. Conjecture 2.19
(the Associativity Conjecture) asserts that `(K(C)_t, *)` is an associative `ℤ[t^{±1/2}]`-algebra.
-/

namespace OMA.S_arxiv_2402_13544

open scoped TensorProduct PowerSeries LaurentSeries

universe u v w

/-- A left representation of a `k`-bialgebra `A` over a commutative `k`-algebra `R`. -/
structure BialgRep (k : Type*) (A : Type*) (R : Type w)
    [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R] where
  /-- Underlying `R`-module carrier. -/
  V : Type w
  /-- Additive group structure on `V`. -/
  [instAddCommGroup : AddCommGroup V]
  /-- `k`-module structure on `V`. -/
  [instModuleBase : Module k V]
  /-- `R`-module structure on `V`. -/
  [instModule : Module R V]
  /-- Compatibility of the `k`- and `R`-module actions on `V`. -/
  [instIsScalarTower : IsScalarTower k R V]
  /-- `R`-linear left action of `A` on `V`. -/
  act : A →ₐ[k] Module.End R V

instance instBialgRepAddCommGroup {k : Type*} {A : Type*} {R : Type w}
    [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R]
    (M : BialgRep k A R) : AddCommGroup M.V :=
  M.instAddCommGroup

instance instBialgRepModuleBase {k : Type*} {A : Type*} {R : Type w}
    [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R]
    (M : BialgRep k A R) : Module k M.V :=
  M.instModuleBase

instance instBialgRepModule {k : Type*} {A : Type*} {R : Type w}
    [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R]
    (M : BialgRep k A R) : Module R M.V :=
  M.instModule

instance instBialgRepScalarTower {k : Type*} {A : Type*} {R : Type w}
    [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R]
    (M : BialgRep k A R) : IsScalarTower k R M.V :=
  M.instIsScalarTower

namespace BialgRep

section General

variable {k : Type*} {A : Type*} {R : Type w}
  [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R]

/-- The monoidal unit representation on `R` defined via the counit `ε : A →ₐ[k] k`. -/
def unit (k : Type*) (A : Type*) (R : Type w)
    [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R] :
    BialgRep k A R where
  V := R
  act := (Algebra.ofId k (Module.End R R)).comp (Bialgebra.counitAlgHom k A)

/-- The `k`-algebra homomorphism `(End_R U) ⊗_k (End_R W) →ₐ[k] End_R (U ⊗_R W)`. -/
noncomputable def endTensorAlgHom (U W : Type w)
    [AddCommGroup U] [Module k U] [Module R U] [IsScalarTower k R U]
    [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W] :
    (Module.End R U ⊗[k] Module.End R W) →ₐ[k] Module.End R (U ⊗[R] W) :=
  Algebra.TensorProduct.lift
    { toFun := fun f => f.rTensor W
      map_one' := LinearMap.rTensor_id W U
      map_mul' := fun f g => LinearMap.rTensor_comp W f g
      map_zero' := LinearMap.rTensor_zero W
      map_add' := fun f g => LinearMap.rTensor_add W f g
      commutes' := fun c => LinearMap.ext fun z => TensorProduct.induction_on z
        (map_zero _ |>.trans (map_zero _).symm)
        (fun x y => (TensorProduct.smul_tmul' c x y).symm)
        (fun _ _ hx hy => (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
          (map_add _ _ _).symm)) }
    { toFun := fun g => g.lTensor U
      map_one' := LinearMap.lTensor_id U W
      map_mul' := fun f g => LinearMap.lTensor_comp U f g
      map_zero' := LinearMap.lTensor_zero U
      map_add' := fun f g => LinearMap.lTensor_add U f g
      commutes' := fun c => LinearMap.ext fun z => TensorProduct.induction_on z
        (map_zero _ |>.trans (map_zero _).symm)
        (fun x y =>
          (congrArg (x ⊗ₜ[R] ·) (algebraMap_smul R c y).symm).trans
            ((TensorProduct.smul_tmul (algebraMap k R c) x y).symm.trans
              ((TensorProduct.smul_tmul' (algebraMap k R c) x y).symm.trans
                (algebraMap_smul R c (x ⊗ₜ[R] y)))))
        (fun _ _ hx hy => (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
          (map_add _ _ _).symm)) }
    (fun _ _ => LinearMap.ext fun z => TensorProduct.induction_on z
      (map_zero _ |>.trans (map_zero _).symm)
      (fun _ _ => rfl)
      (fun _ _ hx hy => (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm)))

/-- The monoidal tensor product `M ⊗_R N` defined via the coproduct `Δ : A →ₐ[k] A ⊗_k A`. -/
noncomputable def tensor (M N : BialgRep k A R) : BialgRep k A R where
  V := M.V ⊗[R] N.V
  act := (endTensorAlgHom (k := k) (R := R) M.V N.V).comp
    ((Algebra.TensorProduct.map M.act N.act).comp (Bialgebra.comulAlgHom k A))

/-- Iterated tensor product `F(ε₁) ⊗ ⋯ ⊗ F(ε_d)` along a finite sequence `ε`. -/
noncomputable def ofList {J : Type*} (F : J → BialgRep k A R) : List J → BialgRep k A R
  | [] => unit k A R
  | j :: js => (F j).tensor (ofList F js)

/-- An `A`-module homomorphism (`R`-linear intertwiner) between representations. -/
structure Hom (M N : BialgRep k A R) where
  /-- Underlying `R`-linear map. -/
  toLinearMap : M.V →ₗ[R] N.V
  /-- Equivariance with respect to `A`. -/
  map_act : ∀ (a : A) (x : M.V), toLinearMap (M.act a x) = N.act a (toLinearMap x)

/-- An `A`-module isomorphism (`R`-linear intertwining equivalence) between representations. -/
structure Iso (M N : BialgRep k A R) where
  /-- Underlying `R`-linear equivalence. -/
  toLinearEquiv : M.V ≃ₗ[R] N.V
  /-- Equivariance with respect to `A`. -/
  map_act : ∀ (a : A) (x : M.V), toLinearEquiv (M.act a x) = N.act a (toLinearEquiv x)

/-- Predicate that an `R`-submodule `W ≤ M.V` is `A`-invariant. -/
def IsSubrep (M : BialgRep k A R) (W : Submodule R M.V) : Prop :=
  ∀ (a : A) {x : M.V}, x ∈ W → M.act a x ∈ W

/-- The subrepresentation on an `A`-invariant submodule `W`. -/
def subrep (M : BialgRep k A R) (W : Submodule R M.V) (hW : M.IsSubrep W) :
    BialgRep k A R where
  V := W
  act :=
    { toFun := fun a => LinearMap.restrict (M.act a) (fun _ hx => hW a hx)
      map_one' := LinearMap.ext fun x =>
        Subtype.ext (LinearMap.congr_fun M.act.map_one x.1)
      map_mul' := fun a b => LinearMap.ext fun x =>
        Subtype.ext (LinearMap.congr_fun (M.act.map_mul a b) x.1)
      map_zero' := LinearMap.ext fun x =>
        Subtype.ext (LinearMap.congr_fun M.act.map_zero x.1)
      map_add' := fun a b => LinearMap.ext fun x =>
        Subtype.ext (LinearMap.congr_fun (M.act.map_add a b) x.1)
      commutes' := fun c => LinearMap.ext fun x =>
        Subtype.ext (LinearMap.congr_fun (M.act.commutes c) x.1) }

/-- The quotient representation `M / W` modulo an `A`-invariant submodule `W`. -/
def quotRep (M : BialgRep k A R) (W : Submodule R M.V) (hW : M.IsSubrep W) :
    BialgRep k A R where
  V := M.V ⧸ W
  act :=
    { toFun := fun a => Submodule.mapQ W W (M.act a) (fun _ hx => hW a hx)
      map_one' := Submodule.linearMap_qext W (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ W) (LinearMap.congr_fun M.act.map_one x))
      map_mul' := fun a b => Submodule.linearMap_qext W (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ W) (LinearMap.congr_fun (M.act.map_mul a b) x))
      map_zero' := Submodule.linearMap_qext W (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ W) (LinearMap.congr_fun M.act.map_zero x))
      map_add' := fun a b => Submodule.linearMap_qext W (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ W) (LinearMap.congr_fun (M.act.map_add a b) x))
      commutes' := fun c => Submodule.linearMap_qext W (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ W) (LinearMap.congr_fun (M.act.commutes c) x)) }

/-- The subquotient representation `W₂ / (W₁ ∩ W₂)` for `A`-invariant submodules `W₁, W₂`. -/
def subquotRep (M : BialgRep k A R) (W₁ W₂ : Submodule R M.V)
    (h₁ : M.IsSubrep W₁) (h₂ : M.IsSubrep W₂) : BialgRep k A R :=
  (M.subrep W₂ h₂).quotRep (W₁.comap W₂.subtype) (fun a x hx => h₁ a (x := x.1) hx)

/-- Simplicity of a representation: nonzero with no proper nonzero `A`-submodules. -/
def IsSimple (M : BialgRep k A R) : Prop :=
  Nontrivial M.V ∧ ∀ W : Submodule R M.V, M.IsSubrep W → W = ⊥ ∨ W = ⊤

/-- Jordan-Holder multiplicity `[M : S]` of a simple representation `S` in `M`. -/
noncomputable def jhMult (M S : BialgRep k A R) : ℕ :=
  sSup {m : ℕ | ∃ (r : ℕ) (W : Fin (r + 1) → Submodule R M.V)
    (hW : ∀ i, M.IsSubrep (W i)),
    StrictMono W ∧
    Set.ncard {i : Fin r | Nonempty (Iso
      (M.subquotRep (W i.castSucc) (W i.succ) (hW i.castSucc) (hW i.succ)) S)} = m}

end General

section Deformation

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The `k`-subspace `z M` of a representation `M` over `𝒪 = k⟦z⟧`. -/
noncomputable def maxIdealSub (M : BialgRep k A k⟦X⟧) : Submodule k M.V :=
  (LinearMap.range (LinearMap.lsmul k⟦X⟧ M.V PowerSeries.X)).restrictScalars k

/-- Specialization `M_0 = M / z M` at `z = 0`, as a `k`-representation of `A`. -/
noncomputable def specializeZero (M : BialgRep k A k⟦X⟧) : BialgRep k A k where
  V := M.V ⧸ M.maxIdealSub
  act :=
    { toFun := fun a => Submodule.mapQ M.maxIdealSub M.maxIdealSub
        ((M.act a).restrictScalars k)
        (fun _ ⟨y, hy⟩ => ⟨M.act a y,
          (map_smul (M.act a) PowerSeries.X y).symm.trans (congrArg (M.act a) hy)⟩)
      map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ M.maxIdealSub) (LinearMap.congr_fun M.act.map_one x))
      map_mul' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ M.maxIdealSub) (LinearMap.congr_fun (M.act.map_mul a b) x))
      map_zero' := Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ M.maxIdealSub) (LinearMap.congr_fun M.act.map_zero x))
      map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ M.maxIdealSub) (LinearMap.congr_fun (M.act.map_add a b) x))
      commutes' := fun c => Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg (Submodule.mkQ M.maxIdealSub)
          (LinearMap.congr_fun (M.act.commutes c) x)) }

/-- The natural evaluation map `ev_{z=0} : M → M_0`. -/
noncomputable def evZero (M : BialgRep k A k⟦X⟧) : M.V →ₗ[k] M.specializeZero.V :=
  Submodule.mkQ M.maxIdealSub

/-- Generic fiber `M_𝒦 = k⸨z⸩ ⊗_{k⟦z⟧} M` over the Laurent series field `𝒦 = k⸨z⸩`. -/
noncomputable def toLaurent (M : BialgRep k A k⟦X⟧) : BialgRep k A k⸨X⸩ :=
  letI mK : Module k (k⸨X⸩ ⊗[k⟦X⟧] M.V) :=
    Module.compHom _ (HahnSeries.C : k →+* k⸨X⸩)
  letI tK : @IsScalarTower k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) HahnSeries.instSMul
      inferInstance mK.toSMul :=
    @IsScalarTower.mk k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) HahnSeries.instSMul
      inferInstance mK.toSMul fun c s z =>
      (congrArg (· • z) (HahnSeries.C_mul_eq_smul (x := s) (r := c)).symm).trans
        (mul_smul (HahnSeries.C c : k⸨X⸩) s z)
  letI tK' : @IsScalarTower k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)
      (inferInstance : Algebra k k⸨X⸩).toSMul inferInstance mK.toSMul :=
    @IsScalarTower.mk k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)
      (inferInstance : Algebra k k⸨X⸩).toSMul inferInstance mK.toSMul fun c s z =>
      (congrArg (· • z) ((Algebra.smul_def c s).trans
        (congrArg (· * s) (PowerSeries.coe_C (r := c))))).trans
        (mul_smul (HahnSeries.C c : k⸨X⸩) s z)
  letI cK : @SMulCommClass k⸨X⸩ k (k⸨X⸩ ⊗[k⟦X⟧] M.V) inferInstance mK.toSMul :=
    @SMulCommClass.mk k⸨X⸩ k (k⸨X⸩ ⊗[k⟦X⟧] M.V) inferInstance mK.toSMul fun s c z =>
      (smul_comm s (HahnSeries.C c : k⸨X⸩) z : s • (HahnSeries.C c : k⸨X⸩) • z =
        (HahnSeries.C c : k⸨X⸩) • s • z)
  { V := k⸨X⸩ ⊗[k⟦X⟧] M.V
    instModuleBase := mK
    instIsScalarTower := tK'
    act := @AlgHom.mk k A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ _ _
      (@Module.End.instAlgebra k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) _ _ _ mK _ cK HahnSeries.instSMul tK)
      (@RingHom.mk A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _
        (@MonoidHom.mk A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _
          (@OneHom.mk A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _
            (fun a => (M.act a).baseChange k⸨X⸩)
            (LinearMap.ext fun z => TensorProduct.induction_on z (map_zero _)
              (fun s x => congrArg (s ⊗ₜ[k⟦X⟧] ·) (LinearMap.congr_fun M.act.map_one x))
              (fun _ _ hx hy => (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy))))
          (fun a b => LinearMap.ext fun z => TensorProduct.induction_on z
            (map_zero _ |>.trans (map_zero _).symm)
            (fun s x => congrArg (s ⊗ₜ[k⟦X⟧] ·) (LinearMap.congr_fun (M.act.map_mul a b) x))
            (fun _ _ hx hy => (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
              (map_add _ _ _).symm))))
        (LinearMap.ext fun z => TensorProduct.induction_on z
          (map_zero _)
          (fun s x => (congrArg (s ⊗ₜ[k⟦X⟧] ·) (LinearMap.congr_fun M.act.map_zero x)).trans
            (TensorProduct.tmul_zero M.V s))
          (fun _ _ hx hy => (map_add _ _ _).trans (hx.symm ▸ hy.symm ▸ add_zero 0)))
        (fun a b => LinearMap.ext fun z => TensorProduct.induction_on z
          (map_zero _ |>.trans (map_zero _).symm)
          (fun s x => (congrArg (s ⊗ₜ[k⟦X⟧] ·) (LinearMap.congr_fun (M.act.map_add a b) x)).trans
            (TensorProduct.tmul_add s _ _))
          (fun _ _ hx hy => (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
            (map_add _ _ _).symm))))
      (fun c => LinearMap.ext fun z => TensorProduct.induction_on z
        (map_zero _ |>.trans (map_zero _).symm)
        (fun s x =>
          (congrArg (s ⊗ₜ[k⟦X⟧] ·) (LinearMap.congr_fun (M.act.commutes c) x)).trans
            ((congrArg (s ⊗ₜ[k⟦X⟧] ·) (algebraMap_smul k⟦X⟧ c x).symm).trans
              ((TensorProduct.smul_tmul (algebraMap k k⟦X⟧ c) s x).symm.trans
                (congrArg (· ⊗ₜ[k⟦X⟧] x)
                  ((Algebra.smul_def (algebraMap k k⟦X⟧ c) s).trans
                    (congrArg (· * s) (PowerSeries.coe_C (r := c))))))))
        (fun _ _ hx hy => (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
          (map_add _ _ _).symm))) }

/-- Canonical `k⟦z⟧`-linear map `M → M_𝒦`, `x ↦ 1 ⊗ x`. -/
noncomputable def latEmbed (M : BialgRep k A k⟦X⟧) :
    M.V →ₗ[k⟦X⟧] k⸨X⸩ ⊗[k⟦X⟧] M.V :=
  TensorProduct.mk k⟦X⟧ k⸨X⸩ M.V 1

/-- The `k⟦z⟧`-lattice of `M_𝒦` spanned by `M`. -/
noncomputable def lattice (M : BialgRep k A k⟦X⟧) :
    Submodule k⟦X⟧ (k⸨X⸩ ⊗[k⟦X⟧] M.V) :=
  LinearMap.range M.latEmbed

/-- Restriction of a `k⸨z⸩`-linear map between generic fibers to a `k⟦z⟧`-linear map. -/
noncomputable def toPSLinearMap {M N : BialgRep k A k⟦X⟧}
    (f : M.toLaurent.V →ₗ[k⸨X⸩] N.toLaurent.V) :
    (k⸨X⸩ ⊗[k⟦X⟧] M.V) →ₗ[k⟦X⟧] (k⸨X⸩ ⊗[k⟦X⟧] N.V) where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun r z =>
    let w : k⸨X⸩ ⊗[k⟦X⟧] N.V := f z
    (congrArg (f : (k⸨X⸩ ⊗[k⟦X⟧] M.V) → (k⸨X⸩ ⊗[k⟦X⟧] N.V))
      (algebraMap_smul k⸨X⸩ r z).symm).trans
      ((f.map_smul (algebraMap k⟦X⟧ k⸨X⸩ r) z).trans (algebraMap_smul k⸨X⸩ r w))

/-- Canonical `k⸨z⸩`-linear isomorphism `(M ⊗_{k⟦z⟧} N)_𝒦 ≃ (M_𝒦) ⊗_{k⸨z⸩} (N_𝒦)`. -/
noncomputable def toLaurentTensorEquiv (M N : BialgRep k A k⟦X⟧) :
    (M.tensor N).toLaurent.V ≃ₗ[k⸨X⸩] M.toLaurent.V ⊗[k⸨X⸩] N.toLaurent.V :=
  ((TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
      k⟦X⟧ k⟦X⟧ k⸨X⸩ k⸨X⸩ k⸨X⸩ M.V k⸨X⸩ N.V).trans
    (TensorProduct.AlgebraTensorModule.congr
      (TensorProduct.lid k⸨X⸩ k⸨X⸩) (LinearEquiv.refl k⟦X⟧ (M.V ⊗[k⟦X⟧] N.V)))).symm

/-- Extend a `k⸨z⸩`-linear equivalence `(M₁ ⊗ N₁)_𝒦 ≃ (M₂ ⊗ N₂)_𝒦` by `id_Q` on the right. -/
noncomputable def swapHead (M₁ N₁ M₂ N₂ Q : BialgRep k A k⟦X⟧)
    (f : (M₁.tensor N₁).toLaurent.V ≃ₗ[k⸨X⸩] (M₂.tensor N₂).toLaurent.V) :
    (M₁.tensor (N₁.tensor Q)).toLaurent.V ≃ₗ[k⸨X⸩] (M₂.tensor (N₂.tensor Q)).toLaurent.V :=
  (((toLaurentTensorEquiv M₁ (N₁.tensor Q)).trans
    (LinearEquiv.lTensor M₁.toLaurent.V (toLaurentTensorEquiv N₁ Q))).trans
    (TensorProduct.assoc k⸨X⸩ M₁.toLaurent.V N₁.toLaurent.V Q.toLaurent.V).symm).trans
    ((((LinearEquiv.rTensor Q.toLaurent.V
      (((toLaurentTensorEquiv M₁ N₁).symm.trans f).trans (toLaurentTensorEquiv M₂ N₂))).trans
      (TensorProduct.assoc k⸨X⸩ M₂.toLaurent.V N₂.toLaurent.V Q.toLaurent.V)).trans
      (LinearEquiv.lTensor M₂.toLaurent.V (toLaurentTensorEquiv N₂ Q).symm)).trans
      (toLaurentTensorEquiv M₂ (N₂.tensor Q)).symm)

/-- Extend a `k⸨z⸩`-linear equivalence `N₁_𝒦 ≃ N₂_𝒦` by `id_P` on the left. -/
noncomputable def swapTail (P N₁ N₂ : BialgRep k A k⟦X⟧)
    (f : N₁.toLaurent.V ≃ₗ[k⸨X⸩] N₂.toLaurent.V) :
    (P.tensor N₁).toLaurent.V ≃ₗ[k⸨X⸩] (P.tensor N₂).toLaurent.V :=
  ((toLaurentTensorEquiv P N₁).trans (LinearEquiv.lTensor P.toLaurent.V f)).trans
    (toLaurentTensorEquiv P N₂).symm

end Deformation

end BialgRep

/-- A monoidal Serre subcategory of finite-dimensional left `A`-modules (Section 2.1). -/
structure IsMonoidalSerreSubcat {k : Type u} {A : Type v}
    [Field k] [Ring A] [Bialgebra k A] (C : BialgRep k A k → Prop) : Prop where
  /-- Every object in `C` is finite-dimensional over `k`. -/
  finite : ∀ M, C M → Module.Finite k M.V
  /-- Closure under `A`-module isomorphisms. -/
  iso_closed : ∀ {M N}, C M → Nonempty (BialgRep.Iso M N) → C N
  /-- Closure under `A`-submodules. -/
  sub_closed : ∀ {M} (W : Submodule k M.V) (hW : M.IsSubrep W), C M → C (M.subrep W hW)
  /-- Closure under `A`-quotients. -/
  quot_closed : ∀ {M} (W : Submodule k M.V) (hW : M.IsSubrep W), C M → C (M.quotRep W hW)
  /-- Closure under extensions in `A-mod_fd`. -/
  ext_closed : ∀ {M} [Module.Finite k M.V] (W : Submodule k M.V) (hW : M.IsSubrep W),
    C (M.subrep W hW) → C (M.quotRep W hW) → C M
  /-- Contains the monoidal unit. -/
  unit_mem : C (BialgRep.unit k A k)
  /-- Closed under tensor product. -/
  tensor_closed : ∀ {M N}, C M → C N → C (M.tensor N)

/-- The standard (weakly decreasing) sequence `ε_s(d)` in `J^d` (Section 2.2). -/
noncomputable def stdSeq {J : Set ℤ} (d : J →₀ ℕ) : List J :=
  (d.support.sort (fun a b : J => (b : ℤ) ≤ (a : ℤ))).flatMap (fun j => List.replicate (d j) j)

/-- The costandard (weakly increasing) sequence `ε_c(d)` in `J^d` (Section 2.2). -/
noncomputable def costdSeq {J : Set ℤ} (d : J →₀ ℕ) : List J :=
  (stdSeq d).reverse

/-- Multiplicity vector `d ∈ ℕ^{⊕ J}` of a sequence `ε ∈ J^d`. -/
noncomputable def seqWeight {J : Set ℤ} (ε : List J) : J →₀ ℕ :=
  ε.foldr (fun j acc => acc + Finsupp.single j 1) 0

/-- A PBW-theory `({L_j}_{j ∈ J}, ≤)` of a monoidal Serre subcategory `C` (Definition 2.4). -/
structure PBWTheory {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    (C : BialgRep k A k → Prop) (J : Set ℤ) where
  /-- Generating simple objects `{L_j}_{j ∈ J}`. -/
  L : J → BialgRep k A k
  /-- Partial order `≤` on `ℕ^{⊕ J}`. -/
  ord : PartialOrder (J →₀ ℕ)
  /-- Simple head `L(d)` of each standard module `M(d)`. -/
  head : (J →₀ ℕ) → BialgRep k A k
  /-- Each `L_j` belongs to `C` and is simple. -/
  gen_in_C : ∀ j, C (L j) ∧ (L j).IsSimple
  /-- Each `L(d)` belongs to `C` and is simple. -/
  head_in_C : ∀ d, C (head d) ∧ (head d).IsSimple
  /-- (1) Each `M(d)` has a simple head isomorphic to `L(d)` (unique maximal `A`-submodule). -/
  std_simple_head : ∀ d, ∃ W : Submodule k (BialgRep.ofList L (stdSeq d)).V,
    ∃ hW : (BialgRep.ofList L (stdSeq d)).IsSubrep W,
      W ≠ ⊤ ∧
      (∀ U : Submodule k (BialgRep.ofList L (stdSeq d)).V,
        (BialgRep.ofList L (stdSeq d)).IsSubrep U → U ≠ ⊤ → U ≤ W) ∧
      Nonempty (BialgRep.Iso ((BialgRep.ofList L (stdSeq d)).quotRep W hW) (head d))
  /-- (2a) Every simple object of `C` is isomorphic to `L(d)` for some `d ∈ ℕ^{⊕ J}`. -/
  head_complete : ∀ S, C S → S.IsSimple → ∃ d, Nonempty (BialgRep.Iso S (head d))
  /-- (2b) Distinct `d ∈ ℕ^{⊕ J}` give non-isomorphic simple objects `L(d)`. -/
  head_injective : ∀ {d₁ d₂}, Nonempty (BialgRep.Iso (head d₁) (head d₂)) → d₁ = d₂
  /-- (3a) Unit diagonal Jordan-Holder multiplicity `[M(d) : L(d)] = 1`. -/
  jh_diag : ∀ d, (BialgRep.ofList L (stdSeq d)).jhMult (head d) = 1
  /-- (3b) Strict triangularity `[M(d) : L(d')] ≠ 0 → d' < d` for `d' ≠ d`. -/
  jh_lt : ∀ {d d'}, d' ≠ d → (BialgRep.ofList L (stdSeq d)).jhMult (head d') ≠ 0 → ord.lt d' d

/-- Multiplication by the Laurent monomial `z^m` on a `k⟦z⟧`-submodule of a `k⸨z⸩`-space. -/
noncomputable def zScale {k : Type u} {W : Type u} [Field k] [AddCommGroup W]
    [Module k⸨X⸩ W] [Module k⟦X⟧ W] [IsScalarTower k⟦X⟧ k⸨X⸩ W]
    (m : ℤ) (S : Submodule k⟦X⟧ W) : Submodule k⟦X⟧ W :=
  S.map ((LinearMap.lsmul k⸨X⸩ W (HahnSeries.single m (1 : k))).restrictScalars k⟦X⟧)

/-- A consistent generically commutative deformation `{\tilde{L}_j}_{j ∈ J}` of a PBW-theory, with
chosen renormalized `R`-matrices satisfying the quantum Yang-Baxter relation modulo `𝒪ˣ`
(Definitions 2.7 and 2.11, equations (2.6) and (2.8)). -/
structure ConsistentGCDeformation {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    {C : BialgRep k A k → Prop} {J : Set ℤ} (P : PBWTheory C J) where
  /-- Deformed modules `{\tilde{L}_j}_{j ∈ J}` over `𝒪 = k⟦z⟧`. -/
  tL : J → BialgRep k A k⟦X⟧
  /-- (D1a) Each `\tilde{L}_j` is finitely generated over `𝒪`. -/
  finite_tL : ∀ j, Module.Finite k⟦X⟧ (tL j).V
  /-- (D1b) Each `\tilde{L}_j` is free over `𝒪`. -/
  free_tL : ∀ j, Module.Free k⟦X⟧ (tL j).V
  /-- (D1c) Specialization isomorphism `(\tilde{L}_j)_0 ≃ L_j`. -/
  specialize_iso : ∀ j, Nonempty (BialgRep.Iso (tL j).specializeZero (P.L j))
  /-- (D2a) Renormalized `R`-matrices `R_{i, j} : (\tilde{L}_i ⊗ \tilde{L}_j)_𝒦 ≃
  (\tilde{L}_j ⊗ \tilde{L}_i)_𝒦`. -/
  rmat : ∀ i j : J,
    BialgRep.Iso ((tL i).tensor (tL j)).toLaurent ((tL j).tensor (tL i)).toLaurent
  /-- (D2b) Scalar endomorphisms `End_{A_𝒦}((\tilde{L}_i ⊗ \tilde{L}_j)_𝒦) = 𝒦 · id`. -/
  end_scalar : ∀ (i j : J)
    (f : BialgRep.Hom ((tL i).tensor (tL j)).toLaurent ((tL i).tensor (tL j)).toLaurent),
    ∃ c : k⸨X⸩, f.toLinearMap = c • LinearMap.id
  /-- Renormalization inclusion `R_{i,j}(\tilde{L}_i ⊗ \tilde{L}_j) ⊆ \tilde{L}_j ⊗ \tilde{L}_i`. -/
  rmat_maps_lattice : ∀ i j : J,
    (((tL i).tensor (tL j)).lattice).map
        (BialgRep.toPSLinearMap (rmat i j).toLinearEquiv.toLinearMap) ≤
      ((tL j).tensor (tL i)).lattice
  /-- Renormalization primitivity
  `R_{i,j}(\tilde{L}_i ⊗ \tilde{L}_j) ⊄ z (\tilde{L}_j ⊗ \tilde{L}_i)`. -/
  rmat_not_in_max : ∀ i j : J,
    ¬ (((tL i).tensor (tL j)).lattice).map
        (BialgRep.toPSLinearMap (rmat i j).toLinearEquiv.toLinearMap) ≤
      zScale 1 (((tL j).tensor (tL i)).lattice)
  /-- Exponents `α(i, j) ∈ ℕ` of equation (2.6). -/
  alpha : J → J → ℕ
  /-- Equation (2.6): `R_{i, j} ∘ R_{j, i} ≡ z^{α(i, j)} id (mod 𝒪ˣ)`. -/
  rmat_comp : ∀ i j : J, ∃ u : k⟦X⟧ˣ,
    ((rmat i j).toLinearEquiv.toLinearMap).comp ((rmat j i).toLinearEquiv.toLinearMap) =
      (algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) * HahnSeries.single (alpha i j : ℤ) (1 : k)) •
        LinearMap.id
  /-- (D3) Quantum Yang-Baxter relation modulo `𝒪ˣ` for `i < j < l` (equation (2.8)). -/
  yang_baxter : ∀ i j l : J, (i : ℤ) < (j : ℤ) → (j : ℤ) < (l : ℤ) → ∃ u : k⟦X⟧ˣ,
    (((BialgRep.swapHead (tL i) (tL j) (tL j) (tL i) (tL l) (rmat i j).toLinearEquiv).trans
      (BialgRep.swapTail (tL j) ((tL i).tensor (tL l)) ((tL l).tensor (tL i))
        (rmat i l).toLinearEquiv)).trans
      (BialgRep.swapHead (tL j) (tL l) (tL l) (tL j) (tL i)
        (rmat j l).toLinearEquiv)).toLinearMap =
    algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) •
      (((BialgRep.swapTail (tL i) ((tL j).tensor (tL l)) ((tL l).tensor (tL j))
        (rmat j l).toLinearEquiv).trans
        (BialgRep.swapHead (tL i) (tL l) (tL l) (tL i) (tL j) (rmat i l).toLinearEquiv)).trans
        (BialgRep.swapTail (tL l) ((tL i).tensor (tL j)) ((tL j).tensor (tL i))
          (rmat i j).toLinearEquiv)).toLinearMap

namespace ConsistentGCDeformation

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
  {C : BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J}
  (D : ConsistentGCDeformation P)

/-- Neutral or positive adjacent swap condition (Definition 2.10). -/
def IsAdmSwap (i j : J) : Prop :=
  D.alpha i j = 0 ∨ (0 < D.alpha i j ∧ (j : ℤ) < (i : ℤ))

/-- Adjacent renormalized `R`-matrix `id_{pre} ⊗ R_{i, j} ⊗ id_{post}`. -/
noncomputable def adjSwap : ∀ (pre : List J) (i j : J) (post : List J),
    (BialgRep.ofList D.tL (pre ++ i :: j :: post)).toLaurent.V ≃ₗ[k⸨X⸩]
      (BialgRep.ofList D.tL (pre ++ j :: i :: post)).toLaurent.V
  | [], i, j, post =>
      BialgRep.swapHead (D.tL i) (D.tL j) (D.tL j) (D.tL i) (BialgRep.ofList D.tL post)
        (D.rmat i j).toLinearEquiv
  | a :: pre, i, j, post =>
      BialgRep.swapTail (D.tL a)
        (BialgRep.ofList D.tL (pre ++ i :: j :: post))
        (BialgRep.ofList D.tL (pre ++ j :: i :: post))
        (adjSwap pre i j post)

/-- Composite intertwiners `R_{ε₂, ε₁} : \tilde{M}(ε₁)_𝒦 ≃ \tilde{M}(ε₂)_𝒦` generated by
neutral and positive renormalized `R`-matrices (Section 2.3, equation (2.9)). -/
inductive Intertwines : ∀ (ε₁ ε₂ : List J),
    ((BialgRep.ofList D.tL ε₁).toLaurent.V ≃ₗ[k⸨X⸩]
      (BialgRep.ofList D.tL ε₂).toLaurent.V) → Prop
  | refl (ε : List J) : Intertwines ε ε (LinearEquiv.refl k⸨X⸩ _)
  | step (pre : List J) (i j : J) (post ε₃ : List J)
      (f : (BialgRep.ofList D.tL (pre ++ j :: i :: post)).toLaurent.V ≃ₗ[k⸨X⸩]
        (BialgRep.ofList D.tL ε₃).toLaurent.V) :
      D.IsAdmSwap i j → Intertwines (pre ++ j :: i :: post) ε₃ f →
      Intertwines (pre ++ i :: j :: post) ε₃ ((D.adjSwap pre i j post).trans f)

/-- The `n`-th step `F_n M(ε)` of the monoidal Jantzen filtration of `M(ε) = \tilde{M}(ε)_0`
(Definition 2.14, equation (2.11)). -/
noncomputable def jantzenFil (ε : List J) (n : ℤ) :
    Submodule k (BialgRep.ofList D.tL ε).specializeZero.V :=
  ⨆ (R₁ : {f // D.Intertwines (stdSeq (seqWeight ε)) ε f})
    (R₂ : {f // D.Intertwines ε (costdSeq (seqWeight ε)) f}),
    (((⨆ m : ℤ,
      zScale m (((BialgRep.ofList D.tL (stdSeq (seqWeight ε))).lattice).map
        (BialgRep.toPSLinearMap R₁.1.toLinearMap)) ⊓
      zScale (n - m) (((BialgRep.ofList D.tL (costdSeq (seqWeight ε))).lattice).comap
        (BialgRep.toPSLinearMap R₂.1.toLinearMap))).comap
      (BialgRep.ofList D.tL ε).latEmbed).restrictScalars k).map
      (BialgRep.ofList D.tL ε).evZero

/-- Jordan-Holder multiplicity `[Gr_n^F M(ε) : L(d')]` of `L(d')` in `F_n M(ε) / F_{n+1} M(ε)`. -/
noncomputable def grMult (ε : List J) (n : ℤ) (d' : J →₀ ℕ) : ℕ :=
  ⨆ (h₁ : (BialgRep.ofList D.tL ε).specializeZero.IsSubrep (D.jantzenFil ε n))
    (h₂ : (BialgRep.ofList D.tL ε).specializeZero.IsSubrep (D.jantzenFil ε (n + 1))),
    ((BialgRep.ofList D.tL ε).specializeZero.subquotRep
      (D.jantzenFil ε (n + 1)) (D.jantzenFil ε n) h₂ h₁).jhMult (P.head d')

/-- Decategorified element `[M(ε)]_t ∈ K(C)_t = ⨁_{d' ∈ ℕ^{⊕ J}} ℤ[t^{±1/2}] [L(d')]`, where
the Laurent variable `T` represents `t^{1/2}` so `t^n = T^{2n}` (Section 2.6, equation (2.14)). -/
noncomputable def qClass (ε : List J) : (J →₀ ℕ) →₀ LaurentPolynomial ℤ :=
  ∑ᶠ n : ℤ, ∑ᶠ d' : J →₀ ℕ,
    Finsupp.single d' ((D.grMult ε n d' : LaurentPolynomial ℤ) * LaurentPolynomial.T (2 * n))

end ConsistentGCDeformation

/-- The `ℤ[t^{±1/2}]`-module `K(C)_t = K(C) ⊗_ℤ ℤ[t^{±1/2}]` with `T = t^{1/2}` (Section 2.6). -/
abbrev DeformedKGroup (J : Set ℤ) : Type :=
  (J →₀ ℕ) →₀ LaurentPolynomial ℤ

theorem main :
    ∀ (k : Type) [Field k] (A : Type) [Ring A] [Bialgebra k A]
      (C : BialgRep k A k → Prop), IsMonoidalSerreSubcat C →
      ∀ (J : Set ℤ) (P : PBWTheory C J) (D : ConsistentGCDeformation P),
        ∃ twoGamma : (J →₀ ℕ) →+ (J →₀ ℕ) →+ ℤ,
          (∀ d₁ d₂ : J →₀ ℕ, twoGamma d₁ d₂ = -twoGamma d₂ d₁) ∧
          ∃ star : DeformedKGroup J →ₗ[LaurentPolynomial ℤ]
              DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J,
            (∀ d₁ d₂ : J →₀ ℕ,
              star (D.qClass (stdSeq d₁)) (D.qClass (stdSeq d₂)) =
                (LaurentPolynomial.T (twoGamma d₁ d₂) : LaurentPolynomial ℤ) •
                  D.qClass (stdSeq d₁ ++ stdSeq d₂)) ∧
            (∀ x y w : DeformedKGroup J, star (star x y) w = star x (star y w)) := by
  sorry

end OMA.S_arxiv_2402_13544
