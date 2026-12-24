import OMAStatements.S_arxiv_2402_13544
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Disproof of the Monoidal Jantzen Associativity Conjectures

Self-contained resolution of Conjectures 2.19, 2.20 (and 4.3), and 2.25 and Remark 3.27
of Ryo Fujita and David Hernandez, *Monoidal Jantzen filtrations*, disproving both
associativity conjectures (and Remark 3.27) and proving the duality conjecture and the
exact three-parameter valuation obstruction for the Yangian of sl_2.
-/

namespace Arxiv240213544

universe u v w
private abbrev zA := @congrArg
private abbrev zB := @congrFun
private abbrev zC := @LinearMap.ext
private abbrev zD := @LinearMap.congr_fun
private abbrev zE := @Matrix.mul_assoc
private abbrev zF := @Matrix.ext
private abbrev zG := @Finsupp.ext
private abbrev zH := @Subtype.ext
private abbrev zI := @Pi.single_apply
private abbrev zJ := @Finsupp.single_apply
private abbrev aB := @le_rfl
private abbrev aJ := @mul_assoc
private abbrev a9 := @smul_eq_mul
private abbrev bJ := @Pi.smul_apply
private abbrev bN := @Pi.add_apply
private abbrev bQ := @Pi.sub_apply
private abbrev bY := @LinearEquiv.apply_symm_apply
private abbrev cD := @TensorProduct.comm
private abbrev cT := @TensorProduct.assoc
private abbrev cY := @TensorProduct.map
private abbrev cZ := @Fin.sum_univ_two
private abbrev c8 := @Fin.ext_iff
private abbrev dL := @LaurentPolynomial.T_add
private abbrev dV := @Finset.sum_add_distrib
private abbrev dY := @Finset.sum_congr
private abbrev dZ := @Finset.sum_eq_single
private abbrev eV := @Finset.sum_eq_zero
private abbrev fE := @PowerSeries.constantCoeff
private abbrev fF := @PowerSeries.coeff_C_mul
private abbrev fG := @PowerSeries.map
private abbrev fK := @Nat.pos_of_ne_zero
private abbrev fL := @Nat.le_add_left
private abbrev fP := @Nat.le_succ
private abbrev fQ := @Submodule.Quotient.eq
private abbrev fT := @LinearMap.range
private abbrev fX := @Algebra.smul_def
private abbrev fZ := @Fintype.card_fin
private abbrev hO := @Int.castRingHom
private abbrev h5 := @List.getElem?_ofFn
private abbrev h6 := @List.cons_append
private abbrev jA := @List.nil_append
private abbrev jG := @Function.Injective
private abbrev jH := @congrArg₂
private abbrev jI := @Matrix.mulVec_injective_of_isUnit
private abbrev jJ := @Matrix.isUnit_iff_isUnit_det
private abbrev jP := @if_neg
private abbrev jW := @if_pos
private abbrev kD := @dif_neg
private abbrev kE := @dif_pos
private abbrev kF := @Fin.ext
private abbrev kG := @add_assoc
private abbrev kH := @add_mul
private abbrev kI := @mul_add
private abbrev kN := @smul_add
private abbrev kS := @smul_smul
private abbrev kV := @PowerSeries.coeff_zero_eq_constantCoeff
private abbrev kY := @finCongr
private abbrev kZ := @Matrix.smul_apply
private abbrev lA := @Matrix.map_apply
private abbrev lH := @Finset.mem_insert
private abbrev lI := @Finset.mem_singleton
private abbrev lM := @Finset.mem_univ
private abbrev lP := @Finset.sum_insert
private abbrev lT := @Finset.sum_comm
private abbrev lU := @Finset.sum_ite_eq'
private abbrev lV := @Fin.sum_univ_succ
private abbrev lW := @LinearMap.comp_apply
private abbrev lX := @TensorProduct.smul_tmul'
private abbrev lY := @TensorProduct.tmul_smul
private abbrev lZ := @Nat.mod_eq_of_lt
private abbrev mL := @mul_left_comm
private abbrev mM := @two_ne_zero
private abbrev mN := @mul_ne_zero
private abbrev mO := @PowerSeries.X_ne_zero
private abbrev mP := @RingHom.map_det
private abbrev mU := @Matrix.det_mul
private abbrev mX := @Matrix.mulVec_smul
private abbrev mY := @finSumFinEquiv
private abbrev mZ := @Option.map_some
private abbrev nA := @List.map_map
private abbrev nB := @List.length_cons
private abbrev nW := @List.getElem?_map
private abbrev n0 := @PowerSeries.coe_substAlgHom
private abbrev pB := @LaurentPolynomial
private abbrev pC := @Algebra.TensorProduct.map
private abbrev pF := @Module.Dual
private abbrev pY := @List.singleton_append
private abbrev pZ := @Fin.zero_eta
private abbrev p0 := @Fin.mk_one
private abbrev p6 := @zero_ne_one
private abbrev p7 := @and_self
private abbrev p9 := @and_false
private abbrev qL := @add_sub_cancel_left
private abbrev qO := @Matrix.mulVecLin_apply
private abbrev qT := @Submodule.linearMap_qext
private abbrev qX := @LinearMap.id_apply
private abbrev qY := @LinearMap.sum_apply
private abbrev q0 := @TensorProduct.tmul_zero
private abbrev rP := @TensorProduct.zero_tmul
private abbrev r1 := @Finsupp.add_apply
private abbrev r2 := @Finset.sum_pair
private abbrev r3 := @Finset.sum_range_succ
private abbrev r5 := @List.getElem?_eq_getElem
private abbrev r6 := @Nat.add_sub_cancel
private abbrev r7 := @Int.mul_ediv_cancel_left
private abbrev zK := @LinearMap.add_apply
private abbrev zL:= @LinearMap.smul_apply
private abbrev zN:= @Option.getD_some
private abbrev zQ:= @List.replicate
private abbrev zR:= @one_ne_zero
private abbrev zS:= @Matrix.mulVec_mulVec
private abbrev zT:= @Subtype.ext_iff
private abbrev zV:= @List.getD_eq_getElem?_getD
open scoped TensorProduct PowerSeries LaurentSeries
/-- Representation of a `k`-bialgebra `A` over a commutative `k`-algebra `R`. -/
structure BialgRep (k : Type*) (A : Type*) (R : Type w) [CommSemiring k] [Semiring A] [Bialgebra k
  A] [CommRing R] [Algebra k R] where
  /-- Carrier type. -/
  V : Type w
  /-- Additive group. -/
  [instAddCommGroup : AddCommGroup V]
  /-- Base module. -/
  [instModuleBase : Module k V]
  /-- Scalar module. -/
  [instModule : Module R V]
  /-- Scalar tower. -/
  [instIsScalarTower : IsScalarTower k R V]
  /-- Algebra action. -/
  act : A →ₐ[k] Module.End R V
private abbrev r8 := @BialgRep
/-- Additive group structure on the carrier of `M`. -/
instance instBialgRepAddCommGroup {k : Type*} {A : Type*} {R : Type w} [CommSemiring k] [Semiring A]
  [Bialgebra k A] [CommRing R] [Algebra k R] (M : BialgRep k A R) : AddCommGroup M.V :=
  M.instAddCommGroup
/-- Base `k`-module structure on the carrier of `M`. -/
instance instBialgRepModuleBase {k : Type*} {A : Type*} {R : Type w} [CommSemiring k] [Semiring A]
  [Bialgebra k A] [CommRing R] [Algebra k R] (M : BialgRep k A R) : Module k M.V :=
  M.instModuleBase
/-- Scalar `R`-module structure on the carrier of `M`. -/
instance instBialgRepModule {k : Type*} {A : Type*} {R : Type w} [CommSemiring k] [Semiring A]
  [Bialgebra k A] [CommRing R] [Algebra k R] (M : BialgRep k A R) : Module R M.V := M.instModule
/-- Compatible `(k, R)`-scalar tower on `M.V`. -/
instance instBialgRepScalarTower {k : Type*} {A : Type*} {R : Type w} [CommSemiring k] [Semiring A]
  [Bialgebra k A] [CommRing R] [Algebra k R] (M : BialgRep k A R) : IsScalarTower k R M.V :=
  M.instIsScalarTower
namespace BialgRep
section General
variable {k : Type*} {A : Type*} {R : Type w}
  [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R]
/-- Monoidal unit representation via the counit of `A`. -/
def unit (k : Type*) (A : Type*) (R : Type w) [CommSemiring k] [Semiring A] [Bialgebra k A]
  [CommRing R] [Algebra k R] : BialgRep k A R where
  V := R
  act := (Algebra.ofId k (Module.End R R)).comp (Bialgebra.counitAlgHom k A)
/-- Endomorphism algebra map on a tensor product of `R`-modules. -/
noncomputable def endTensorAlgHom (U W : Type w) [AddCommGroup U] [Module k U] [Module R U]
  [IsScalarTower k R U] [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W] :
  (Module.End R U ⊗[k] Module.End R W) →ₐ[k] Module.End R (U ⊗[R] W) := Algebra.TensorProduct.lift
  ⟨⟨⟨⟨fun f => f.rTensor W, LinearMap.rTensor_id W U⟩, fun f g => LinearMap.rTensor_comp W f g⟩,
    LinearMap.rTensor_zero W, fun f g => LinearMap.rTensor_add W f g⟩, fun c => TensorProduct.ext'
    fun x y => (TensorProduct.smul_tmul' c x y).symm⟩
  ⟨⟨⟨⟨fun g => g.lTensor U, LinearMap.lTensor_id U W⟩, fun f g => LinearMap.lTensor_comp U f g⟩,
    LinearMap.lTensor_zero U, fun f g => LinearMap.lTensor_add U f g⟩, fun c => TensorProduct.ext'
    fun x y => (congrArg (x ⊗ₜ[R] ·) (algebraMap_smul R c y).symm).trans ((TensorProduct.smul_tmul _
    x y).symm.trans ((TensorProduct.smul_tmul' _ x y).symm.trans (algebraMap_smul R c
    (x ⊗ₜ[R] y))))⟩ (fun _ _ => TensorProduct.ext' fun _ _ => rfl)
/-- Monoidal tensor product via the comultiplication of `A`. -/
noncomputable def tensor (M N : BialgRep k A R) : BialgRep k A R where
  V := M.V ⊗[R] N.V
  act := (endTensorAlgHom (k := k) (R := R) M.V N.V).comp ((Algebra.TensorProduct.map M.act
    N.act).comp (Bialgebra.comulAlgHom k A))
/-- Right-associated ordered tensor product of a list of generators. -/
noncomputable def ofList {J : Type*} (F : J → BialgRep k A R) : List J → BialgRep k A R
  | [] => unit k A R
  | j :: js => (F j).tensor (ofList F js)
/-- Intertwining `R`-linear map of representations. -/
structure Hom (M N : BialgRep k A R) where
  /-- Linear map. -/
  toLinearMap : M.V →ₗ[R] N.V
  /-- Equivariance. -/
  map_act : ∀ (a : A) (x : M.V), toLinearMap (M.act a x) = N.act a (toLinearMap x)
/-- Intertwining `R`-linear isomorphism of representations. -/
structure Iso (M N : BialgRep k A R) where
  /-- Linear equiv. -/
  toLinearEquiv : M.V ≃ₗ[R] N.V
  /-- Equivariance. -/
  map_act : ∀ (a : A) (x : M.V), toLinearEquiv (M.act a x) = N.act a (toLinearEquiv x)
/-- `A`-stable `R`-submodule of a representation. -/
def IsSubrep (M : BialgRep k A R) (W : Submodule R M.V) : Prop := ∀ (a : A) {x : M.V}, x ∈ W → M.act
  a x ∈ W
/-- Restricted representation on an `A`-stable submodule. -/
def subrep (M : BialgRep k A R) (W : Submodule R M.V) (hW : M.IsSubrep W) : BialgRep k A R where
  V := W
  act := ⟨⟨⟨⟨fun a => LinearMap.restrict (M.act a) (fun _ hx => hW a hx), LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun M.act.map_one x.1)⟩, fun a b => LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (M.act.map_mul a b) x.1)⟩, LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun M.act.map_zero x.1), fun a b => LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (M.act.map_add a b) x.1)⟩, fun c => LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (M.act.commutes c) x.1)⟩
/-- Quotient representation modulo an `A`-stable submodule. -/
def quotRep (M : BialgRep k A R) (W : Submodule R M.V) (hW : M.IsSubrep W) : BialgRep k A R where
  V := M.V ⧸ W
  act := ⟨⟨⟨⟨fun a => Submodule.mapQ W W (M.act a) (fun _ hx => hW a hx), W.linearMap_qext <|
    LinearMap.ext fun x => congrArg W.mkQ (LinearMap.congr_fun M.act.map_one x)⟩, fun a b =>
    W.linearMap_qext <| LinearMap.ext fun x => congrArg W.mkQ (LinearMap.congr_fun (M.act.map_mul a
    b) x)⟩, W.linearMap_qext <| LinearMap.ext fun x => congrArg W.mkQ (LinearMap.congr_fun
    M.act.map_zero x), fun a b => W.linearMap_qext <| LinearMap.ext fun x => congrArg W.mkQ
    (LinearMap.congr_fun (M.act.map_add a b) x)⟩, fun c => W.linearMap_qext <| LinearMap.ext fun x
    => congrArg W.mkQ (LinearMap.congr_fun (M.act.commutes c) x)⟩
/-- Subquotient `W_2 / W_1` attached to two `A`-stable submodules. -/
def subquotRep (M : BialgRep k A R) (W₁ W₂ : Submodule R M.V) (h₁ : M.IsSubrep W₁) (h₂ : M.IsSubrep
  W₂) : BialgRep k A R := (M.subrep W₂ h₂).quotRep (W₁.comap W₂.subtype) (fun a x hx => h₁ a (x :=
  x.1) hx)
/-- Simple (irreducible) representation. -/
def IsSimple (M : BialgRep k A R) : Prop := Nontrivial M.V ∧ ∀ W : Submodule R M.V, M.IsSubrep W → W
  = ⊥ ∨ W = ⊤
/-- Jordan-Holder multiplicity `[M : S]`. -/
noncomputable def jhMult (M S : BialgRep k A R) : ℕ := sSup {m : ℕ | ∃ (r : ℕ) (W : Fin (r + 1) →
  Submodule R M.V) (hW : ∀ i, M.IsSubrep (W i)), StrictMono W ∧ Set.ncard {i : Fin r | Nonempty (Iso
  (M.subquotRep (W i.castSucc) (W i.succ) (hW i.castSucc) (hW i.succ)) S)} = m}
end General
section Deformation
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
/-- Maximal-ideal submodule `X  M` over `k[[X]]`. -/
noncomputable def maxIdealSub (M : BialgRep k A k⟦X⟧) : Submodule k M.V := (LinearMap.range
  (LinearMap.lsmul k⟦X⟧ M.V PowerSeries.X)).restrictScalars k
/-- Special fiber `M / X M` at `X = 0`. -/
noncomputable def specializeZero (M : BialgRep k A k⟦X⟧) : BialgRep k A k where
  V := M.V ⧸ M.maxIdealSub
  act := ⟨⟨⟨⟨fun a => Submodule.mapQ M.maxIdealSub M.maxIdealSub ((M.act a).restrictScalars k) (fun
    _ ⟨y, hy⟩ => ⟨M.act a y, (map_smul (M.act a) PowerSeries.X y).symm.trans (congrArg (M.act a)
    hy)⟩), M.maxIdealSub.linearMap_qext <| LinearMap.ext fun x => congrArg M.maxIdealSub.mkQ
    (LinearMap.congr_fun M.act.map_one x)⟩, fun a b => M.maxIdealSub.linearMap_qext <| LinearMap.ext
    fun x => congrArg M.maxIdealSub.mkQ (LinearMap.congr_fun (M.act.map_mul a b) x)⟩,
    M.maxIdealSub.linearMap_qext <| LinearMap.ext fun x => congrArg M.maxIdealSub.mkQ
    (LinearMap.congr_fun M.act.map_zero x), fun a b => M.maxIdealSub.linearMap_qext <| LinearMap.ext
    fun x => congrArg M.maxIdealSub.mkQ (LinearMap.congr_fun (M.act.map_add a b) x)⟩, fun c =>
    M.maxIdealSub.linearMap_qext <| LinearMap.ext fun x => congrArg M.maxIdealSub.mkQ
    (LinearMap.congr_fun (M.act.commutes c) x)⟩
/-- Canonical `k`-linear specialization map `M to M / X M`. -/
noncomputable def evZero (M : BialgRep k A k⟦X⟧) : M.V →ₗ[k] M.specializeZero.V := Submodule.mkQ
  M.maxIdealSub
/-- Generic fiber `k((X)) (x)_{k[[X]]} M` over `k((X))`. -/
noncomputable def toLaurent (M : BialgRep k A k⟦X⟧) : BialgRep k A k⸨X⸩ :=
  let mK : Module k (k⸨X⸩ ⊗[k⟦X⟧] M.V) := Module.compHom _ (HahnSeries.C : k →+* k⸨X⸩)
  let tK : @IsScalarTower k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) HahnSeries.instSMul inferInstance mK.toSMul :=
    @IsScalarTower.mk k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) HahnSeries.instSMul inferInstance mK.toSMul fun c s
    z => (congrArg (· • z) (HahnSeries.C_mul_eq_smul (x := s) (r := c)).symm).trans (mul_smul
    (HahnSeries.C c : k⸨X⸩) s z)
  let tK' : @IsScalarTower k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) (inferInstance : Algebra k k⸨X⸩).toSMul
    inferInstance mK.toSMul := @IsScalarTower.mk k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) (inferInstance : Algebra
    k k⸨X⸩).toSMul inferInstance mK.toSMul fun c s z => (congrArg (· • z) ((Algebra.smul_def c
    s).trans (congrArg (· * s) (PowerSeries.coe_C (r := c))))).trans (mul_smul (HahnSeries.C c :
    k⸨X⸩) s z)
  let cK : @SMulCommClass k⸨X⸩ k (k⸨X⸩ ⊗[k⟦X⟧] M.V) inferInstance mK.toSMul := @SMulCommClass.mk
    k⸨X⸩ k (k⸨X⸩ ⊗[k⟦X⟧] M.V) inferInstance mK.toSMul fun s c z => (smul_comm s (HahnSeries.C c :
    k⸨X⸩) z : s • (HahnSeries.C c : k⸨X⸩) • z = (HahnSeries.C c : k⸨X⸩) • s • z)
  { V := k⸨X⸩ ⊗[k⟦X⟧] M.V
    instModuleBase := mK
    instIsScalarTower := tK'
    act := @AlgHom.mk k A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ _ _ (@Module.End.instAlgebra k
      k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) _ _ _ mK _ cK HahnSeries.instSMul tK) (@RingHom.mk A (Module.End k⸨X⸩
      (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ (@MonoidHom.mk A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ (@OneHom.mk
      A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ (fun a => (M.act a).baseChange k⸨X⸩) ((congrArg
      (LinearMap.baseChange k⸨X⸩) M.act.map_one).trans (LinearMap.baseChange_one k⟦X⟧ M.V))) (fun a
      b => (congrArg (LinearMap.baseChange k⸨X⸩) (M.act.map_mul a b)).trans
      (LinearMap.baseChange_mul _ _))) ((congrArg (LinearMap.baseChange k⸨X⸩) M.act.map_zero).trans
      LinearMap.baseChange_zero) (fun a b => (congrArg (LinearMap.baseChange k⸨X⸩) (M.act.map_add a
      b)).trans (LinearMap.baseChange_add _ _))) (fun c => LinearMap.ext fun z =>
      TensorProduct.induction_on z ((map_zero _).trans (map_zero _).symm) (fun s x => (congrArg
      (s ⊗ₜ[k⟦X⟧] ·) ((LinearMap.congr_fun (M.act.commutes c) x).trans (algebraMap_smul k⟦X⟧ c
      x).symm)).trans ((TensorProduct.smul_tmul (algebraMap k k⟦X⟧ c) s x).symm.trans (congrArg
      (· ⊗ₜ[k⟦X⟧] x) ((Algebra.smul_def (algebraMap k k⟦X⟧ c) s).trans (congrArg (· * s)
      (PowerSeries.coe_C (r := c))))))) fun _ _ p q => (map_add _ _ _).trans ((congrArg₂ (· + ·) p
      q).trans (map_add _ _ _).symm)) }
/-- Integral lattice embedding `v |-> 1 (x) v`. -/
noncomputable def latEmbed (M : BialgRep k A k⟦X⟧) : M.V →ₗ[k⟦X⟧] k⸨X⸩ ⊗[k⟦X⟧] M.V :=
  TensorProduct.mk k⟦X⟧ k⸨X⸩ M.V 1
/-- Integral `k[[X]]`-lattice inside the generic fiber. -/
noncomputable def lattice (M : BialgRep k A k⟦X⟧) : Submodule k⟦X⟧ (k⸨X⸩ ⊗[k⟦X⟧] M.V) :=
  LinearMap.range M.latEmbed
/-- Underlying `k[[X]]`-linear map of a `k((X))`-linear map. -/
noncomputable def toPSLinearMap {M N : BialgRep k A k⟦X⟧} (f : M.toLaurent.V →ₗ[k⸨X⸩] N.toLaurent.V)
  : (k⸨X⸩ ⊗[k⟦X⟧] M.V) →ₗ[k⟦X⟧] (k⸨X⸩ ⊗[k⟦X⟧] N.V) where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun r z =>
    let w : k⸨X⸩ ⊗[k⟦X⟧] N.V := f z
    (congrArg (f : (k⸨X⸩ ⊗[k⟦X⟧] M.V) → (k⸨X⸩ ⊗[k⟦X⟧] N.V)) (algebraMap_smul k⸨X⸩ r z).symm).trans
      ((f.map_smul (algebraMap k⟦X⟧ k⸨X⸩ r) z).trans (algebraMap_smul k⸨X⸩ r w))
/-- Generic-fiber compatibility `(M (x) N)_{k((X))} ~= M_{k((X))} (x) N_{k((X))}`. -/
noncomputable def toLaurentTensorEquiv (M N : BialgRep k A k⟦X⟧) : (M.tensor N).toLaurent.V ≃ₗ[k⸨X⸩]
  M.toLaurent.V ⊗[k⸨X⸩] N.toLaurent.V := ((TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
  k⟦X⟧ k⟦X⟧ k⸨X⸩ k⸨X⸩ k⸨X⸩ M.V k⸨X⸩ N.V).trans (TensorProduct.AlgebraTensorModule.congr
  (TensorProduct.lid k⸨X⸩ k⸨X⸩) (LinearEquiv.refl k⟦X⟧ (M.V ⊗[k⟦X⟧] N.V)))).symm
/-- Generic-fiber `R`-matrix swap on the leading adjacent pair. -/
noncomputable def swapHead (M₁ N₁ M₂ N₂ Q : BialgRep k A k⟦X⟧) (f : (M₁.tensor N₁).toLaurent.V
  ≃ₗ[k⸨X⸩] (M₂.tensor N₂).toLaurent.V) : (M₁.tensor (N₁.tensor Q)).toLaurent.V ≃ₗ[k⸨X⸩] (M₂.tensor
  (N₂.tensor Q)).toLaurent.V := (((toLaurentTensorEquiv M₁ (N₁.tensor Q)).trans (LinearEquiv.lTensor
  M₁.toLaurent.V (toLaurentTensorEquiv N₁ Q))).trans (TensorProduct.assoc k⸨X⸩ M₁.toLaurent.V
  N₁.toLaurent.V Q.toLaurent.V).symm).trans ((((LinearEquiv.rTensor Q.toLaurent.V
  (((toLaurentTensorEquiv M₁ N₁).symm.trans f).trans (toLaurentTensorEquiv M₂ N₂))).trans
  (TensorProduct.assoc k⸨X⸩ M₂.toLaurent.V N₂.toLaurent.V Q.toLaurent.V)).trans (LinearEquiv.lTensor
  M₂.toLaurent.V (toLaurentTensorEquiv N₂ Q).symm)).trans (toLaurentTensorEquiv M₂ (N₂.tensor
  Q)).symm)
/-- Generic-fiber swap extended past a prefix factor. -/
noncomputable def swapTail (P N₁ N₂ : BialgRep k A k⟦X⟧) (f : N₁.toLaurent.V ≃ₗ[k⸨X⸩]
  N₂.toLaurent.V) : (P.tensor N₁).toLaurent.V ≃ₗ[k⸨X⸩] (P.tensor N₂).toLaurent.V :=
  ((toLaurentTensorEquiv P N₁).trans (LinearEquiv.lTensor P.toLaurent.V f)).trans
  (toLaurentTensorEquiv P N₂).symm
/-- Generic-fiber Yang-Baxter relation up to a unit of `k[[X]]` on a generating family. -/
def YangBaxterEq {J : Set ℤ} (tL : J → BialgRep k A k⟦X⟧)
    (rmat : ∀ i j : J, Iso ((tL i).tensor (tL j)).toLaurent ((tL j).tensor (tL i)).toLaurent) :
    Prop := ∀ i j l : J, (i : ℤ) < (j : ℤ) → (j : ℤ) < (l : ℤ) → ∃ u : k⟦X⟧ˣ,
    (((swapHead (tL i) (tL j) (tL j) (tL i) (tL l) (rmat i j).toLinearEquiv).trans
      (swapTail (tL j) ((tL i).tensor (tL l)) ((tL l).tensor (tL i))
        (rmat i l).toLinearEquiv)).trans
      (swapHead (tL j) (tL l) (tL l) (tL j) (tL i) (rmat j l).toLinearEquiv)).toLinearMap =
    algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) •
    (((swapTail (tL i) ((tL j).tensor (tL l)) ((tL l).tensor (tL j))
      (rmat j l).toLinearEquiv).trans
      (swapHead (tL i) (tL l) (tL l) (tL i) (tL j) (rmat i l).toLinearEquiv)).trans
      (swapTail (tL l) ((tL i).tensor (tL j)) ((tL j).tensor (tL i))
        (rmat i j).toLinearEquiv)).toLinearMap
end Deformation
end BialgRep
private noncomputable abbrev sC := @BialgRep.ofList
private abbrev uD := @BialgRep.IsSubrep
private noncomputable abbrev uT := @BialgRep.subquotRep
/-- Finite-dimensional monoidal Serre subcategory of `A`-modules. -/
structure IsMonoidalSerreSubcat {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] (C :
  BialgRep k A k → Prop) : Prop where
  /-- Finite module. -/
  finite : ∀ M, C M → Module.Finite k M.V
  /-- Iso closure. -/
  iso_closed : ∀ {M N}, C M → Nonempty (BialgRep.Iso M N) → C N
  /-- Subrep closure. -/
  sub_closed : ∀ {M} (W : Submodule k M.V) (hW : M.IsSubrep W), C M → C (M.subrep W hW)
  /-- Quotient closure. -/
  quot_closed : ∀ {M} (W : Submodule k M.V) (hW : M.IsSubrep W), C M → C (M.quotRep W hW)
  /-- Extension closure. -/
  ext_closed : ∀ {M} [Module.Finite k M.V] (W : Submodule k M.V) (hW : M.IsSubrep W), C (M.subrep W
    hW) → C (M.quotRep W hW) → C M
  /-- Unit object. -/
  unit_mem : C (BialgRep.unit k A k)
  /-- Tensor closure. -/
  tensor_closed : ∀ {M N}, C M → C N → C (M.tensor N)
/-- Standard nonincreasing sequence of a weight `d : J to_0 N`. -/
noncomputable def stdSeq {J : Set ℤ} (d : J →₀ ℕ) : List J := (d.support.sort (fun a b : J => (b :
  ℤ) ≤ (a : ℤ))).flatMap (fun j => List.replicate (d j) j)
/-- Costandard nondecreasing sequence of a weight `d : J to_0 N`. -/
noncomputable def costdSeq {J : Set ℤ} (d : J →₀ ℕ) : List J := (stdSeq d).reverse
/-- Weight of a sequence in `J`. -/
noncomputable def seqWeight {J : Set ℤ} (ε : List J) : J →₀ ℕ := ε.foldr (fun j acc => acc +
  Finsupp.single j 1) 0
/-- Finite-length PBW theory on a monoidal Serre subcategory. -/
structure PBWTheory {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] (C : BialgRep k A k
  → Prop) (J : Set ℤ) where
  /-- Simple generators. -/
  L : J → BialgRep k A k
  /-- Partial order. -/
  ord : PartialOrder (J →₀ ℕ)
  /-- Simple head. -/
  head : (J →₀ ℕ) → BialgRep k A k
  /-- Generator simplicity. -/
  gen_in_C : ∀ j, C (L j) ∧ (L j).IsSimple
  /-- Head simplicity. -/
  head_in_C : ∀ d, C (head d) ∧ (head d).IsSimple
  /-- Unique quotient. -/
  std_simple_head : ∀ d, ∃ W : Submodule k (BialgRep.ofList L (stdSeq d)).V, ∃ hW : (BialgRep.ofList
    L (stdSeq d)).IsSubrep W, W ≠ ⊤ ∧ (∀ U : Submodule k (BialgRep.ofList L (stdSeq d)).V,
    (BialgRep.ofList L (stdSeq d)).IsSubrep U → U ≠ ⊤ → U ≤ W) ∧ Nonempty (BialgRep.Iso
    ((BialgRep.ofList L (stdSeq d)).quotRep W hW) (head d))
  /-- Simple exhaustion. -/
  head_complete : ∀ S, C S → S.IsSimple → ∃ d, Nonempty (BialgRep.Iso S (head d))
  /-- Head uniqueness. -/
  head_injective : ∀ {d₁ d₂}, Nonempty (BialgRep.Iso (head d₁) (head d₂)) → d₁ = d₂
  /-- Unit diagonal. -/
  jh_diag : ∀ d, (BialgRep.ofList L (stdSeq d)).jhMult (head d) = 1
  /-- Triangularity. -/
  jh_lt : ∀ {d d'}, d' ≠ d → (BialgRep.ofList L (stdSeq d)).jhMult (head d') ≠ 0 → ord.lt d' d
/-- Scaled lattice `X^m L` inside a `k((X))`-module. -/
noncomputable def zScale {k : Type u} {W : Type u} [Field k] [AddCommGroup W] [Module k⸨X⸩ W]
  [Module k⟦X⟧ W] [IsScalarTower k⟦X⟧ k⸨X⸩ W] (m : ℤ) (S : Submodule k⟦X⟧ W) : Submodule k⟦X⟧ W :=
  S.map ((LinearMap.lsmul k⸨X⸩ W (HahnSeries.single m (1 : k))).restrictScalars k⟦X⟧)
/-- Consistent GC `k[[X]]`-deformation. -/
structure ConsistentGCDeformation {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} (P : PBWTheory C J) where
  /-- Deformed modules. -/
  tL : J → BialgRep k A k⟦X⟧
  /-- Finite module. -/
  finite_tL : ∀ j, Module.Finite k⟦X⟧ (tL j).V
  /-- Free module. -/
  free_tL : ∀ j, Module.Free k⟦X⟧ (tL j).V
  /-- Special fiber. -/
  specialize_iso : ∀ j, Nonempty (BialgRep.Iso (tL j).specializeZero (P.L j))
  /-- R-matrix iso. -/
  rmat : ∀ i j : J, BialgRep.Iso ((tL i).tensor (tL j)).toLaurent ((tL j).tensor (tL i)).toLaurent
  /-- Scalar endomorphisms. -/
  end_scalar : ∀ (i j : J) (f : BialgRep.Hom ((tL i).tensor (tL j)).toLaurent ((tL i).tensor (tL
    j)).toLaurent), ∃ c : k⸨X⸩, f.toLinearMap = c • LinearMap.id
  /-- Lattice bound. -/
  rmat_maps_lattice : ∀ i j : J, (((tL i).tensor (tL j)).lattice).map (BialgRep.toPSLinearMap (rmat
    i j).toLinearEquiv.toLinearMap) ≤ ((tL j).tensor (tL i)).lattice
  /-- Primitivity. -/
  rmat_not_in_max : ∀ i j : J, ¬ (((tL i).tensor (tL j)).lattice).map (BialgRep.toPSLinearMap (rmat
    i j).toLinearEquiv.toLinearMap) ≤ zScale 1 (((tL j).tensor (tL i)).lattice)
  /-- Order exponent. -/
  alpha : J → J → ℕ
  /-- Unitarity law. -/
  rmat_comp : ∀ i j : J, ∃ u : k⟦X⟧ˣ, ((rmat i j).toLinearEquiv.toLinearMap).comp ((rmat j
    i).toLinearEquiv.toLinearMap) = (algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) * HahnSeries.single (alpha i j
    : ℤ) (1 : k)) • LinearMap.id
  /-- Yang-Baxter law. -/
  yang_baxter : BialgRep.YangBaxterEq tL rmat
namespace ConsistentGCDeformation
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C : BialgRep k A k → Prop} {J
  : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P)
/-- Admissible adjacent swap in the braid-intertwiner graph. -/
def IsAdmSwap (i j : J) : Prop := D.alpha i j = 0 ∨ (0 < D.alpha i j ∧ (j : ℤ) < (i : ℤ))
/-- Generic-fiber `R`-matrix swap on an adjacent pair in a list. -/
noncomputable def adjSwap : ∀ (pre : List J) (i j : J) (post : List J), (BialgRep.ofList D.tL (pre
  ++ i :: j :: post)).toLaurent.V ≃ₗ[k⸨X⸩] (BialgRep.ofList D.tL (pre ++ j :: i ::
  post)).toLaurent.V
  | [], i, j, post => BialgRep.swapHead (D.tL i) (D.tL j) (D.tL j) (D.tL i) (BialgRep.ofList D.tL
    post) (D.rmat i j).toLinearEquiv
  | a :: pre, i, j, post => BialgRep.swapTail (D.tL a) (BialgRep.ofList D.tL (pre ++ i :: j ::
    post)) (BialgRep.ofList D.tL (pre ++ j :: i :: post)) (adjSwap pre i j post)
/-- Composite of admissible adjacent `R`-matrix intertwiners. -/
inductive Intertwines : ∀ (ε₁ ε₂ : List J), ((BialgRep.ofList D.tL ε₁).toLaurent.V ≃ₗ[k⸨X⸩]
  (BialgRep.ofList D.tL ε₂).toLaurent.V) → Prop
  | refl (ε : List J) : Intertwines ε ε (LinearEquiv.refl k⸨X⸩ _)
  | step (pre : List J) (i j : J) (post ε₃ : List J) (f : (BialgRep.ofList D.tL (pre ++ j :: i ::
    post)).toLaurent.V ≃ₗ[k⸨X⸩] (BialgRep.ofList D.tL ε₃).toLaurent.V) : D.IsAdmSwap i j →
    Intertwines (pre ++ j :: i :: post) ε₃ f → Intertwines (pre ++ i :: j :: post) ε₃ ((D.adjSwap
    pre i j post).trans f)
/-- Monoidal Jantzen filtration step `J_n(M(eps))`. -/
noncomputable def jantzenFil (ε : List J) (n : ℤ) : Submodule k (BialgRep.ofList D.tL
  ε).specializeZero.V := ⨆ (R₁ : {f // D.Intertwines (stdSeq (seqWeight ε)) ε f}) (R₂ : {f //
  D.Intertwines ε (costdSeq (seqWeight ε)) f}), (((⨆ m : ℤ, zScale m (((BialgRep.ofList D.tL (stdSeq
  (seqWeight ε))).lattice).map (BialgRep.toPSLinearMap R₁.1.toLinearMap)) ⊓ zScale (n - m)
  (((BialgRep.ofList D.tL (costdSeq (seqWeight ε))).lattice).comap (BialgRep.toPSLinearMap
  R₂.1.toLinearMap))).comap (BialgRep.ofList D.tL ε).latEmbed).restrictScalars k).map
  (BialgRep.ofList D.tL ε).evZero
/-- Graded Jantzen multiplicity `[gr_n^J M(eps) : L(d')]`. -/
noncomputable def grMult (ε : List J) (n : ℤ) (d' : J →₀ ℕ) : ℕ := ⨆ (h₁ : (BialgRep.ofList D.tL
  ε).specializeZero.IsSubrep (D.jantzenFil ε n)) (h₂ : (BialgRep.ofList D.tL
  ε).specializeZero.IsSubrep (D.jantzenFil ε (n + 1))), ((BialgRep.ofList D.tL
  ε).specializeZero.subquotRep (D.jantzenFil ε (n + 1)) (D.jantzenFil ε n) h₂ h₁).jhMult (P.head d')
/-- Deformed Grothendieck class `[M(eps)]_t` (equation). -/
noncomputable def qClass (ε : List J) : (J →₀ ℕ) →₀ LaurentPolynomial ℤ := ∑ᶠ n : ℤ, ∑ᶠ d' : J →₀ ℕ,
  Finsupp.single d' ((D.grMult ε n d' : LaurentPolynomial ℤ) * LaurentPolynomial.T (2 * n))
end ConsistentGCDeformation
/-- Deformed Grothendieck module over `Z[t, t^{-1}]`. -/
abbrev DeformedKGroup (J : Set ℤ) : Type := (J →₀ ℕ) →₀ LaurentPolynomial ℤ
private abbrev sB := @DeformedKGroup
/-- Bar involution `t |-> t^{-1}` on `DeformedKGroup J`. -/
noncomputable def barInv {J : Set ℤ} : DeformedKGroup J →+ DeformedKGroup J :=
  Finsupp.mapRange.addMonoidHom (LaurentPolynomial.invert (R := ℤ)).toAddMonoidHom
/-- Normality of a deformation with canonical basis `{[L(d)]_t}`. -/
def ConsistentGCDeformation.IsNormal {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C
  : BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) : Prop :=
  ∀ d : J →₀ ℕ, (∀ f, D.Intertwines (stdSeq d) (costdSeq d) f → ((BialgRep.ofList D.tL (stdSeq
  d)).lattice).map (BialgRep.toPSLinearMap f.toLinearMap) ≤ (BialgRep.ofList D.tL (costdSeq
  d)).lattice ∧ ¬ ((BialgRep.ofList D.tL (stdSeq d)).lattice).map (BialgRep.toPSLinearMap
  f.toLinearMap) ≤ zScale 1 ((BialgRep.ofList D.tL (costdSeq d)).lattice)) ∧ D.jantzenFil (stdSeq d)
  0 = ⊤ ∧ ∃ (h₀ : (BialgRep.ofList D.tL (stdSeq d)).specializeZero.IsSubrep (D.jantzenFil (stdSeq d)
  0)) (h₁ : (BialgRep.ofList D.tL (stdSeq d)).specializeZero.IsSubrep (D.jantzenFil (stdSeq d) 1)),
  Nonempty (BialgRep.Iso ((BialgRep.ofList D.tL (stdSeq d)).specializeZero.subquotRep (D.jantzenFil
  (stdSeq d) 1) (D.jantzenFil (stdSeq d) 0) h₁ h₀) (P.head d))
/-- Kazhdan-Lusztig-type multiplicity polynomial `P_{d, d'}(t)`. -/
noncomputable def ConsistentGCDeformation.klPoly {k : Type u} {A : Type v} [Field k] [Ring A]
  [Bialgebra k A] {C : BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D :
  ConsistentGCDeformation P) (d d' : J →₀ ℕ) : LaurentPolynomial ℤ := D.qClass (stdSeq d) d'
/-- Associative `Z[t, t^{-1}]`-bilinear deformed product for `twoGamma`. -/
def IsAssociativeJantzenProduct {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) (twoGamma :
  (J →₀ ℕ) → (J →₀ ℕ) → ℤ) (star : DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J
  →ₗ[LaurentPolynomial ℤ] DeformedKGroup J) : Prop := (∀ d₁ d₂ : J →₀ ℕ, star (D.qClass (stdSeq d₁))
  (D.qClass (stdSeq d₂)) = (LaurentPolynomial.T (twoGamma d₁ d₂) : LaurentPolynomial ℤ) • D.qClass
  (stdSeq d₁ ++ stdSeq d₂)) ∧ (∀ x y w : DeformedKGroup J, star (star x y) w = star x (star y w))
/-- Conjecture 2.19 for `D`. -/
def AssociativityConjecture {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) (twoGamma :
  (J →₀ ℕ) →+ (J →₀ ℕ) →+ ℤ) : Prop := (∀ d₁ d₂ : J →₀ ℕ, twoGamma d₁ d₂ = -twoGamma d₂ d₁) ∧ ∃ star
  : DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup
  J, IsAssociativeJantzenProduct D (fun d₁ d₂ => twoGamma d₁ d₂) star
/-- Ordered pairwise `twoGamma`-sum along a tuple of weights. -/
def pairGammaSum {J : Set ℤ} (twoGamma : (J →₀ ℕ) → (J →₀ ℕ) → ℤ) {n : ℕ} (ds : Fin n → (J →₀ ℕ)) :
  ℤ := ∑ p : Fin n, ∑ q : Fin n, if p < q then twoGamma (ds p) (ds q) else 0
/-- Conjecture 2.20 for `D`. -/
def StrongAssociativityConjecture {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) (twoGamma :
  (J →₀ ℕ) → (J →₀ ℕ) → ℤ) : Prop := ∃ mOp : ∀ n : ℕ, MultilinearMap (LaurentPolynomial ℤ) (fun _ :
  Fin n => DeformedKGroup J) (DeformedKGroup J), (∀ x : Fin 1 → DeformedKGroup J, mOp 1 x = x 0) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ ds : Fin n → (J →₀ ℕ), mOp n (fun p => D.qClass (stdSeq (ds p))) =
  (LaurentPolynomial.T (pairGammaSum twoGamma ds) : LaurentPolynomial ℤ) • D.qClass ((List.finRange
  n).flatMap fun p => stdSeq (ds p))) ∧ (∀ (n r : ℕ) (hrn : r < n), 0 < r → 3 ≤ n → ∀ xs : Fin n →
  DeformedKGroup J, mOp n xs = mOp 2 (Fin.cases (mOp r (fun p => xs ⟨p.1, Nat.lt_trans p.2 hrn⟩))
  (fun _ => mOp (n - r) (fun q => xs ⟨r + q.1, Nat.add_lt_of_lt_sub' q.2⟩))))
/-- Conjecture 2.25 for `D`. -/
def DualityConjecture {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C : BialgRep k A
  k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) : Prop := ∀ ε : List J,
  barInv (D.qClass ε) = D.qClass ε.reverse
/-- Conjecture 2.20 implies Conjecture 2.19 for the same `twoGamma`. -/
theorem strong_assoc_implies_assoc {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} {D : ConsistentGCDeformation P} {twoGamma :
  (J →₀ ℕ) → (J →₀ ℕ) → ℤ} (hS : StrongAssociativityConjecture D twoGamma) : ∃ star : DeformedKGroup
  J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J,
  IsAssociativeJantzenProduct D twoGamma star := by
 rcases hS with⟨m,h1,h2,hs⟩
 have f {a b} {f:Fin 2→_} (p:f 0=a) (q:f 1=b):m 2 f=m 2 ![a,b]:=
  zA (m 2) (funext (Fin.forall_fin_two.mpr ⟨p,q⟩))
 have p y a:m 2 (Function.update ![0,y] 0 a)=_:=f rfl rfl
 have q x a:m 2 (Function.update ![x,0] 1 a)=_:=f rfl rfl
 exact⟨.mk₂ _ (m 2 ![·,·]) (fun a b y=>by simpa[p] using(m 2).map_update_add ![0,y] 0 a b)
   (fun c a y=>by simpa[p] using(m 2).map_update_smul ![0,y] 0 c a)
   (fun x a b=>by simpa[q] using(m 2).map_update_add ![x,0] 1 a b)
   (fun c x a=>by simpa[q] using(m 2).map_update_smul ![x,0] 1 c a),fun a b=>
   by simpa[pairGammaSum,Fin.sum_univ_two,show List.finRange 2=[0,1] from rfl,
       f (f:=(D.qClass<|stdSeq<| ![a,b] ·)) rfl rfl] using h2 2 aB ![a,b],
   fun x y w=>((hs 3 2 (by omega) (by omega) aB ![x,y,w]).trans (f (f (a:=x) (b:=y)
     rfl rfl) (h1 _))).symm.trans ((hs 3 1 (by omega) (by omega) aB ![x,y,w]).trans
     (f (a:=x) (h1 _) (f (a:=y) (b:=w) rfl rfl)))⟩
section JordanHolder
open Submodule Finset
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
private def BialgRep.Iso.refl {R : Type w} [CommRing R] [Algebra k R] (M : r8 k A R) :
 M.Iso M:=⟨.refl R M.V,fun _ _=>rfl⟩
private def BialgRep.Iso.symm {R : Type w} [CommRing R] [Algebra k R] {M N : r8 k A R} (e :
 M.Iso N) : N.Iso M :=
  ⟨e.toLinearEquiv.symm,fun _ _=>e.toLinearEquiv.injective (by simp[e.map_act])⟩
private def BialgRep.Iso.trans {R : Type w} [CommRing R] [Algebra k R] {M N Q : r8 k A R} (e₁
 : M.Iso N) (e₂ : N.Iso Q) : M.Iso Q :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv,fun _ _=>by simp[e₁.map_act,e₂.map_act]⟩
private noncomputable def BialgRep.Iso.tensor {R : Type w} [CommRing R] [Algebra k R] {M₁ M₂ N₁ N₂ :
 r8 k A R} (e₁ : M₁.Iso M₂) (e₂ : N₁.Iso N₂) : (M₁.tensor N₁).Iso (M₂.tensor N₂) :=
  let g:=TensorProduct.congr e₁.1 e₂.1
  let F (P Q:r8 k A R) c:=endTensorAlgHom _ _ (pC P.act Q.act c)
  ⟨g,fun a (z:M₁.V ⊗[R] N₁.V)=>TensorProduct.induction_on
    (motive:=fun c=>g (F M₁ N₁ c z)=F M₂ N₂ c (g z)) (Bialgebra.comulAlgHom k A a)
    (by simp[F]) (fun p q=>TensorProduct.induction_on z (by simp)
      (fun v w=>jH (· ⊗ₜ[R] ·) (e₁.2 p v) (e₂.2 q w)) fun _ _ u v=>by simp[u,v])
    fun _ _ u v=>by simp only[F,map_add,zK] at u v ⊢;rw[u,v]⟩
private noncomputable def pL {M N : r8 k A k} {W₁ W₂ U₁ U₂} {h₁ : uD M W₁} {h₂ : uD M W₂} {u₁ : uD N
 U₁} {u₂ : uD N U₂} (f : M.V →ₗ[k] N.V) (a : ∀ c x, f (M.act c x) = N.act c (f x)) (m : ∀ x ∈ W₂, f
 x ∈ U₂) (s : ∀ y ∈ U₂, ∃ x ∈ W₂, f x - y ∈ U₁) (o : ∀ x ∈ W₂, f x ∈ U₁ ↔ x ∈ W₁) : (uT M W₁ W₂ h₁
 h₂).Iso (uT N U₁ U₂ u₁ u₂) :=
  ⟨.ofBijective (mapQ _ _ (f.restrict m) fun x=>(o _ x.2).mpr) ⟨fun p q=>
    Quotient.inductionOn₂' p q fun x y h=>(fQ _).mpr<|(o _ (sub_mem x.2
      y.2)).mp (show f.restrict m (x-y)∈U₁.comap U₂.subtype by
      rwa[map_sub,←fQ]),fun z=>Quotient.inductionOn' z fun y=>
    let⟨x,l,h⟩:=s _ y.2;⟨mkQ _ ⟨x,l⟩,(fQ _).mpr h⟩⟩,
    fun c z=>Quotient.inductionOn' z fun x=>zA (mkQ _) (zH (a c x.1))⟩
private noncomputable def tW {M N : r8 k A k} {U V u v} {f : M.V →ₗ[k] N.V} (p : jG f) (a : ∀ c x, f
 (M.act c x) = N.act c (f x)) {x y} : (uT M U V u v).Iso (uT N (U.map f) (V.map f) x y) :=
  pL f a (fun _=>mem_map_of_mem) (fun _ ⟨z,l,e⟩=>⟨z,l,by simp[e]⟩) fun _ _=>
    ⟨fun⟨_,l,e⟩=>p e▸l,mem_map_of_mem⟩
private def nR (M S : r8 k A k) : Set ℕ :=
 {m | ∃ (r:_) (W:Fin (r+1)→Submodule k M.V) (h:∀ i,uD M (W i)),StrictMono W∧
 {i:Fin r | Nonempty ((uT M (W i.castSucc) (W i.succ) (h _) (h _)).Iso S)}.ncard=m}
private lemma rN (M S : r8 k A k) [Module.Finite k M.V] : BddAbove (nR M S) :=
  ⟨Module.finrank k M.V,fun _ ⟨r,W,_,m,h⟩=>h▸((Set.ncard_le_ncard
    (Set.subset_univ _)).trans (by simp)).trans ((Fin.induction
    (motive:=fun n=>n.1≤Module.finrank k (W n)) (Nat.zero_le _) (fun i l=>
      l.trans_lt (finrank_lt_finrank_of_lt (m i.castSucc_lt_succ))) (.last r)).trans
    (finrank_le _))⟩
private lemma nS (M S : r8 k A k) : (nR M S).Nonempty:=⟨0,0,fun _=>⊥,
  fun _ _ _=>by simp_all,Fin.strictMono_iff_lt_succ.mpr Fin.elim0,
  by simp[Set.eq_empty_of_isEmpty]⟩
private lemma bT {M N S T : r8 k A k} (eMN : M.Iso N) (eST : S.Iso T) : M.jhMult S = N.jhMult T :=
  have f {P Q U V:r8 k A k} (p:P.Iso Q) (q:U.Iso V):nR P U⊆nR Q V:=
    fun _ ⟨r,W,h,m,e⟩=>e▸⟨r,(map p.1.toLinearMap<|W ·),
      fun i a _ ⟨x,l,r⟩=>r▸⟨_,h i a l,p.2 a x⟩,fun _ _ l=>
      map_strictMono_of_injective p.1.injective (m l),zA Set.ncard<|Set.ext fun i=>
      let g:=tW (f:=p.1.toLinearMap) (u:=h i.castSucc) (v:=h i.succ) p.1.injective p.2
      ⟨fun⟨s⟩=>⟨g.trans (s.trans q.symm)⟩,fun⟨s⟩=>⟨g.symm.trans (s.trans q)⟩⟩⟩
  zA sSup<|Set.Subset.antisymm (f eMN eST) (f eMN.symm eST.symm)
private lemma bI (M S : r8 k A k) [Subsingleton M.V] : M.jhMult S = 0 :=
  Nat.eq_zero_of_le_zero<|csSup_le (nS M S) fun _ ⟨r,_,_,hm,e⟩=>e▸by
    cases r<;>[simp[Set.eq_empty_of_isEmpty];
      exact((hm Fin.zero_lt_one).ne (Subsingleton.elim ..)).elim]
private def nT {M S : r8 k A k} {A₁ A₂ B₁ B₂ u₁ u₂ v₁ v₂} (p : A₁ = B₁) (q : A₂ = B₂) :
 (uT M A₁ A₂ u₁ u₂).Iso S → (uT M B₁ B₂ v₁ v₂).Iso S:=by subst p q;exact id
private lemma iO {M : r8 k A k} (S : r8 k A k) {r} {W : Fin (r + 1) → _} (h : ∀ i, uD M (W i)) : {i
 : Fin r | Nonempty ((uT M (W i.castSucc) (W i.succ) (h _) (h _)).Iso S)}.ncard = ∑ i : Fin r, @ite
 _ (Nonempty ((uT M (W i.castSucc) (W i.succ) (h _) (h _)).Iso S)) (Classical.propDecidable _) 1 0
 := by
 classical rw[Set.ncard_eq_toFinset_card',Set.toFinset_ofPred,card_filter]
private lemma cE {M S : r8 k A k} (hM : M.IsSimple) : M.jhMult S = @ite _
 (Nonempty (M.Iso S)) (Classical.propDecidable _) 1 0 := by
 classical
 have:=hM.1;let t:(uT M ⊥ ⊤ (fun _ _=>by simp_all) fun _ _ _=>trivial).Iso M:=
   ⟨(quotEquivOfEqBot ((⊥ : Submodule k M.V).comap (⊤ : Submodule k M.V).subtype)<|eq_bot_iff.mpr
     fun _ (h:_∈(⊥ : Submodule k M.V))=>zH ((mem_bot k).mp h)).trans topEquiv,
     fun _ z=>Quotient.inductionOn' z fun _=>rfl⟩
 have c {U V u v} (p:U=⊥) (q:V=⊤):Nonempty ((uT M U V u v).Iso S)↔
  Nonempty (M.Iso S):=⟨fun⟨e⟩=>⟨t.symm.trans (nT p q e)⟩,fun⟨e⟩=>⟨nT p.symm q.symm (t.trans e)⟩⟩
 have b m (l:m∈nR M S):m ≤ if Nonempty (M.Iso S) then 1 else 0:=by
  rcases l with⟨_ | _ | r,W,h,s,rfl⟩;· simp[Set.eq_empty_of_isEmpty]
  · simp only[iO S h,Fin.sum_univ_one,Fin.castSucc_zero,Fin.succ_zero_eq_one,c ((hM.2 _
     (h 0)).resolve_right fun e=>not_top_lt (e▸s Fin.zero_lt_one))
      ((hM.2 _ (h 1)).resolve_left fun e=>not_lt_bot (e▸s Fin.zero_lt_one))]
    split_ifs<;>rfl
  · exact((hM.2 _ (h 1)).elim (fun e=>not_lt_bot (e▸s Fin.zero_lt_one)) fun e=>not_top_lt
     (e▸s (a:=⟨1,by omega⟩) (b:=⟨2,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).elim
 refine(csSup_le (nS M S) b).antisymm ?_;split_ifs with h<;>[skip;simp]
 have u:∀ i,uD M (![⊥,⊤] i):=Fin.forall_fin_two.mpr ⟨fun _ _=>by simp_all,fun _ _ _=>trivial⟩
 exact le_csSup ⟨1,fun m l=>by simpa[h] using b m l⟩ ⟨1,![⊥,⊤],u,
   Fin.strictMono_iff_lt_succ.mpr fun i=>by fin_cases i;exact bot_lt_top,
   by simp only[iO S u,Fin.sum_univ_one,Fin.castSucc_zero,Fin.succ_zero_eq_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,c rfl rfl,jW h]⟩
private lemma pM {M S : r8 k A k} [Module.Finite k M.V] (hS : S.IsSimple) : ∀ {r} {W : Fin (r + 1) →
 _} (h : ∀ i, uD M (W i)), Monotone W → {i : Fin r | Nonempty ((uT M (W i.castSucc) (W i.succ) (h _)
 (h _)).Iso S)}.ncard ≤ M.jhMult S
  | 0, _, _, _ => by simp[Set.eq_empty_of_isEmpty]
  | r + 1, W, h, m => by
   classical
   by_cases s:StrictMono W;· exact le_csSup (rN M S) ⟨_,W,h,s,rfl⟩
   have ⟨p,q⟩ : ∃ p:Fin (r+1),W p.castSucc=W p.succ:=by
    by_contra g;push Not at g
    exact s<|Fin.strictMono_iff_lt_succ.mpr fun i=>(m i.castSucc_le_succ).lt_of_ne (g i)
   have d (a b:Fin (r+2)) (g:a.1=b.1∨a.1=p.1∧b.1=p.1+1):W b=W a:=
    g.elim (fun o=>zA W (kF o.symm)) fun o=>(zA W (kF (b:=p.succ)
      o.2)).trans<|q.symm.trans<|zA W (kF (b:=p.castSucc) o.1).symm
   refine le_trans ?_ (pM hS (W:=(W<|p.succ.succAbove ·)) (fun _=>h _)
     (m.comp p.succ.strictMono_succAbove.monotone))
   rw[iO S h,iO S (fun _=>h _),Fin.sum_univ_succAbove _ p,jP fun⟨e⟩=>
    @not_subsingleton _ hS.1 (e.1.toEquiv.subsingleton_congr.mp<|
      Submodule.Quotient.subsingleton_iff.mpr<|eq_top_iff.mpr fun x _=>q.symm▸x.2),
    zero_add]
   refine sum_le_sum fun j _=>?_;split_ifs with u v<;>first | omega | skip
   have:=p.2;have:=j.2
   exact(v ⟨nT (d _ _ (by simp[Fin.succAbove,apply_ite Fin.val,Fin.lt_def];split_ifs<;>
     omega)) (d _ _ (by simp[Fin.succAbove,apply_ite Fin.val,Fin.lt_def];split_ifs<;>omega))
     u.some⟩).elim
private theorem aS (M S : r8 k A k) [Module.Finite k M.V] (K : Submodule k M.V) (hK : uD M K) (hS :
 S.IsSimple) : M.jhMult S = (M.subrep K hK).jhMult S + (M.quotRep K hK).jhMult S := by
 classical
 let P:=M.subrep K hK;let Q:=M.quotRep K hK
 let _:Module.Finite k P.V:=inferInstanceAs (Module.Finite k K)
 let _:Module.Finite k Q.V:=inferInstanceAs (Module.Finite k (M.V⧸K))
 have f {U} (u:P.IsSubrep U) : uD M (U.map K.subtype):=by
  rintro a _ ⟨x,l,rfl⟩;exact⟨⟨_,hK a x.2⟩,u a l,rfl⟩
 have g {U} (u:uD M U):Q.IsSubrep (U.map K.mkQ):=by
  rintro a _ ⟨_,l,rfl⟩;exact⟨_,u a l,rfl⟩
 have c {c d:Prop} {p:Decidable c} {q:Decidable d} (f:c→d) : @ite _ c p 1 0≤
  @ite _ d q 1 0:=by split_ifs with a b<;>[rfl;exact(b (f a)).elim;omega;rfl]
 refine(csSup_le (nS M S) ?_).antisymm ?_
 · rintro _ ⟨_,W,h,m,rfl⟩
   refine le_trans ?_ (Nat.add_le_add (pM (M:=P) hS (W:=(comap K.subtype<|W ·))
     (fun i a _ l=>h i a l) fun _ _ l=>comap_mono (m.monotone l))
     (pM (M:=Q) hS (fun i=>g (h i)) fun _ _ l=>map_mono (m.monotone l)))
   rw[iO S h,iO (M:=P) S (W:=(comap K.subtype<|W ·)) (fun i a _ l=>h i a l),
    iO (M:=Q) S (W:=(map K.mkQ<|W ·)) (fun i=>g (h i)),←dV]
   refine sum_le_sum fun i _=>?_
   split_ifs with D E F F<;>first | omega | skip
   rcases D with⟨e⟩;let q:=((W i.castSucc).comap (W i.succ).subtype).mkQ
   let L:=((K.comap (W i.succ).subtype).map q).map e.1.toLinearMap
   rcases hS.2 L (by rintro x _ ⟨_,⟨y,l,rfl⟩,rfl⟩;exact(e.2 x _).symm▸
     ⟨_,⟨⟨_,h _ x y.2⟩,hK x l,rfl⟩,rfl⟩) with z | z
   · exact(F ⟨(pL (M:=M) (N:=Q) (u₁:=g (h i.castSucc)) (u₂:=g (h i.succ)) K.mkQ
      (fun _ _=>rfl)
      (fun _=>mem_map_of_mem) (fun _ ⟨y,l,r⟩=>⟨y,l,by simp[r]⟩) fun x J=>
      ⟨fun⟨y,O,r⟩=>by
       have l:=sub_mem J (m.monotone i.castSucc_le_succ O)
       have o:e.1 (q ⟨x-y,l⟩)=0:=(mem_bot k).mp<|z▸ ⟨_,⟨⟨x-y,l⟩,(fQ K).mp r.symm,rfl⟩,rfl⟩
       have d:x-y∈W i.castSucc:=(Submodule.Quotient.mk_eq_zero ((W i.castSucc).comap
         (W i.succ).subtype)).mp<|e.1.injective (o.trans (map_zero _).symm)
       simpa using add_mem d O,mem_map_of_mem⟩).symm.trans e⟩).elim
   · exact(E ⟨(pL (M:=P) (h₁:=fun _ _ l=>h _ _ l) (h₂:=fun _ _ l=>h _ _ l)
      K.subtype (fun _ _=>rfl) (fun _ l=>l) (fun y O=>by
        have o:e.1 (q ⟨y,O⟩)∈L:=z.symm▸trivial;rcases o with⟨_,⟨w,l,u⟩,v⟩
        exact⟨⟨w.1,l⟩,w.2,(fQ ((W i.castSucc).comap _)).mp (u.trans (e.1.injective v))⟩)
      fun _ _=> .rfl).trans e⟩).elim
 · obtain⟨I,X,h₁,p,B⟩:=Nat.sSup_mem (nS P S) (rN _ S)
   obtain⟨G,Y,h₂,q,C⟩:=Nat.sSup_mem (nS Q S) (rN _ S)
   let U (i:Fin (I+(G+1)+1)):=if _:i.1≤I then(X ⟨i.1,by omega⟩).map K.subtype
     else(Y ⟨i.1-I-1,by omega⟩).comap K.mkQ
   have u:∀ i,uD M (U i):=fun _=>by
    dsimp[U];split_ifs<;>[exact f (h₁ _);exact fun a _ l=>h₂ _ a l]
   refine le_trans ?_ (pM hS u fun _ _ l=>by
     dsimp[U];split_ifs<;>first | omega | exact map_mono (p.monotone l) |
      exact comap_mono (q.monotone (Fin.mk_le_mk.mpr (by omega))) |
      (rintro _ ⟨z,_,rfl⟩;change K.mkQ z.1∈Y _
       rw[mkQ_apply,(Submodule.Quotient.mk_eq_zero K).mpr z.2];exact zero_mem _))
   rw[show P.jhMult S=_ from B.symm,show Q.jhMult S=_ from C.symm,iO S h₁,iO S h₂,
    iO S u,Fin.sum_univ_add,lV]
   have H (t:Fin _) s (g:s.1=I+1+t.1):(Y t).comap K.mkQ=U s:=
    ((kD (by omega)).trans (zA (comap K.mkQ<|Y ·) (kF (by dsimp;omega)))).symm
   exact Nat.add_le_add (sum_le_sum fun i _=>c fun⟨e⟩=>⟨nT
     (kE (by have:=i.2;dsimp;omega)).symm (kE (by have:=i.2;dsimp;omega)).symm
     ((tW (M:=P) (f:=K.subtype) (x:=f (h₁ i.castSucc)) (y:=f (h₁ i.succ))
       Subtype.val_injective fun _ _=>rfl).symm.trans e)⟩)
     (le_add_of_le_right<|sum_le_sum fun j _=>c fun⟨e⟩=>
     ⟨nT (H j.castSucc _ (by simp[Fin.natAdd];omega))
      (H j.succ _ (by simp[Fin.natAdd];omega)) ((pL (M:=M) (N:=Q)
      (h₁:=fun _ _ l=>h₂ _ _ l) (h₂:=fun _ _ l=>h₂ _ _ l) (u₁:=h₂ j.castSucc)
      (u₂:=h₂ j.succ) K.mkQ (fun _ _=>rfl) (fun _ l=>l) (fun y _=>
        let⟨x,r⟩:=K.mkQ_surjective y;⟨x,show K.mkQ x∈_ by rwa[r],Eq.mpr
          (zA (· ∈Y j.castSucc) (sub_eq_zero.mpr r)) (zero_mem _)⟩)
      fun _ _=> .rfl).trans e)⟩)
private lemma eX (M : r8 k A k) [Module.Finite k M.V] [Nontrivial M.V] : ∃
 (W : Submodule k M.V) (hW : uD M W), (M.subrep W hW).IsSimple :=
  let⟨W,⟨h,n⟩,m⟩:=wellFounded_lt.has_min {W:Submodule k M.V | uD M W∧W≠⊥}
    ⟨⊤,fun _ _ _=>trivial,top_ne_bot⟩
  ⟨W,h,nontrivial_iff_ne_bot.mpr n,fun U u=>or_iff_not_imp_left.mpr fun b=>eq_top_iff'.mpr
    fun x=>let⟨_,l,e⟩:x.1∈U.map W.subtype:=((W.map_subtype_le U).eq_of_not_lt (m _
      ⟨by rintro a _ ⟨y,l,rfl⟩;exact⟨⟨_,h a y.2⟩,u a l,rfl⟩,fun e=>b<|eq_bot_iff.mpr
      fun _ l=>zH<|(mem_bot k).mp (e▸mem_map_of_mem l)⟩)).symm▸x.2
    zH e▸l⟩
private lemma iP (M S : r8 k A k) [Module.Finite k M.V] (hS : S.IsSimple) (F : ℤ → Submodule k M.V)
 (hF : ∀ n, uD M (F n)) (hanti : Antitone F) {a : ℤ} (ha : F a = ⊤) : ∀ k₀ : ℕ, F (a + (k₀ : ℤ)) = ⊥
 → M.jhMult S = ∑ j ∈ range k₀, (uT M (F (a + (j : ℤ) + 1)) (F (a + (j : ℤ))) (hF (a + (j : ℤ) + 1))
 (hF (a + (j : ℤ)))).jhMult S := by
 have s (d:ℕ) : ∀ n,F (n+d)=⊥→(M.subrep (F n) (hF n)).jhMult S=
  ∑ j∈range d,(uT M (F (n+j+1)) (F (n+j)) (hF _) (hF _)).jhMult S:=by
  induction d with
  | zero=>
   intro n b;have p:F n=⊥ :=by simpa using b
   have:Subsingleton (M.subrep (F n) (hF n)).V:=
    ⟨fun x y=>zH (((mem_bot k).mp (p▸x.2)).trans ((mem_bot k).mp (p▸y.2)).symm)⟩
   exact bI _ S
  | succ d g=>
   intro n b;let N:=M.subrep (F n) (hF n)
   let _:Module.Finite k N.V:=inferInstanceAs (Module.Finite k (F n))
   let u:uD N ((F (n+1)).comap (F n).subtype):=fun _ _ l=>hF _ _ l
   rw[aS N S _ u hS,bT (M:=N.subrep _ u) (N:=M.subrep (F (n
     +1)) (hF _)) ⟨⟨⟨⟨fun x=>⟨x.1.1,x.2⟩,fun _ _=>rfl⟩,
     fun _ _=>rfl⟩,fun y=>⟨⟨y.1,hanti (by omega) y.2⟩,y.2⟩,fun _=>rfl,fun _=>rfl⟩,
     fun _ _=>rfl⟩ (.refl S),g (n+1) (by push_cast at b ⊢;rwa[kG,add_comm 1]),
     sum_range_succ']
   simp only[Nat.cast_zero,add_zero,Nat.cast_succ];exact zA (· +_)
    (dY rfl fun j _=>by simp only[show n+1+(j:ℤ)=n+(j+1) by omega])
 exact fun m b=>(bT (M:=M.subrep (F a) (hF a)) ⟨(LinearEquiv.ofEq _ _ ha).trans
   topEquiv,fun _ _=>rfl⟩ (.refl S)).symm.trans (s m a b)
end JordanHolder
section DVRLattices
open PowerSeries
variable {k : Type u} [Field k]
private noncomputable abbrev aF (k : Type u) [Field k] : k⟦X⟧ →+* k⸨X⸩:=algebraMap k⟦X⟧ k⸨X⸩
private noncomputable def cC (k : Type u) [Field k] (m : ℤ) : k⸨X⸩:=HahnSeries.single m 1
private lemma fV : cC k 0 = 1:=by simp[cC]
private lemma eY (a b : ℤ) : cC k (a + b) = cC k a * cC k b := by
 simp[cC,HahnSeries.single_mul_single]
private lemma bO (d : ℕ) : cC k d = aF k (X ^ d) := by
 rw[map_pow];change cC k d=((X:k⟦X⟧):k⸨X⸩)^d;simp[HahnSeries.single_pow,cC]
private lemma cF : jG (aF k):=FaithfulSMul.algebraMap_injective k⟦X⟧ k⸨X⸩
private lemma gR (f : k⸨X⸩) : f ∈ Set.range (aF k) ↔ ∀ m < 0, f.coeff m = 0 :=
  ⟨fun⟨g,h⟩ m l=>h▸by change(g:k⸨X⸩).coeff m=0;rw[coeff_coe,jW l],fun h=>
    ⟨mk (f.coeff ·),HahnSeries.ext<|funext fun m=>(lt_or_ge m 0).elim (fun l=>by
     change((mk _:k⟦X⟧):k⸨X⸩).coeff m=_;rw[h m l,coeff_coe,jW l]) fun l=>by
     lift m to ℕ using l;simp[LaurentSeries.coeff_coe_powerSeries (mk (f.coeff ·))]⟩⟩
/-- Formal `X`-adic valuation on `k[[X]]`. -/
noncomputable def psVal (f : k⟦X⟧) : ℕ := (PowerSeries.order f).toNat
private lemma cV {f : k⟦X⟧} (hf : f ≠ 0) : ∃ u : k⟦X⟧ˣ, f = (u : k⟦X⟧) * X ^ psVal f :=
 ⟨(isUnit_iff_constantCoeff.mpr (Ne.isUnit<|mt constantCoeff_divXPowOrder_eq_zero_iff.mp
 hf)).unit,(X_pow_order_mul_divXPowOrder (f:=f)).symm.trans (mul_comm ..)⟩
private lemma iA {f : k⟦X⟧} (hf : f ≠ 0) (n : ℕ) : psVal f = n ↔ ∃ u : k⟦X⟧ˣ, f = (u :
 k⟦X⟧) * X ^ n:=⟨fun h=>h▸cV hf,fun⟨u,h⟩=>by
  rw[h,psVal,order_mul,order_zero_of_unit u.isUnit,zero_add,order_X_pow];rfl⟩
private lemma rO (u : k⟦X⟧ˣ) : psVal (u : k⟦X⟧) = 0 :=
  (iA u.ne_zero 0).mpr ⟨u,by simp⟩
private lemma dF {f : k⟦X⟧} (hf : IsUnit f) : psVal f = 0:=rO hf.unit
private lemma sK : psVal (X : k⟦X⟧) = 1:=(iA mO 1).mpr ⟨1,by simp⟩
private lemma cB (n : ℕ) : psVal ((X : k⟦X⟧) ^ n) = n :=
  (iA (pow_ne_zero n mO) n).mpr ⟨1,by simp⟩
private lemma eK {f g : k⟦X⟧} (hf : f ≠ 0) (hg : g ≠ 0) : psVal (f * g) = psVal f + psVal g := by
 rw[psVal,order_mul,ENat.toNat_add (order_finite_iff_ne_zero.mpr hf).ne
  (order_finite_iff_ne_zero.mpr hg).ne];rfl
private lemma bF {f : k⟦X⟧} (n : ℕ) : X ^ n ∣ f ↔ f = 0 ∨ n ≤ psVal f := by
 rcases eq_or_ne f 0 with rfl | h;· simp
 rw[pow_dvd_iff_le_emultiplicity,←order_eq_emultiplicity_X,←ENat.natCast_toNat
  (order_finite_iff_ne_zero.mpr h).ne,ENat.natCast_le_natCast]
 simp[h,psVal]
end DVRLattices
section SmithAndJantzen
open PowerSeries Matrix Submodule Finset
variable {k : Type u} [Field k]
private lemma aE {W : Type u} [AddCommGroup W] [Module k⸨X⸩ W] [Module k⟦X⟧ W] [IsScalarTower k⟦X⟧
 k⸨X⸩ W] (m : ℤ) (S : Submodule k⟦X⟧ W) (w : W) : w ∈ zScale (k := k) m S ↔ cC k (-m) • w ∈ S :=
  ⟨fun⟨_,l,h⟩=>h▸by simpa[cC,←mul_smul,HahnSeries.single_mul_single] using l,
    fun h=>⟨_,h,by simp[cC,←mul_smul,HahnSeries.single_mul_single]⟩⟩
private lemma iH {W : Type u} [AddCommGroup W] [Module k⸨X⸩ W] [Module k⟦X⟧ W]
 [IsScalarTower k⟦X⟧ k⸨X⸩ W] (S : Submodule k⟦X⟧ W) : zScale (k := k) 0 S = S := by
 ext;simp[aE,fV]
private lemma pN {W : Type u} [AddCommGroup W] [Module k⸨X⸩ W] [Module k⟦X⟧ W] [IsScalarTower
  k⟦X⟧ k⸨X⸩ W] {a b : ℤ} (h : a ≤ b) (S : Submodule k⟦X⟧ W) : zScale (k := k) b S ≤ zScale (k := k)
 a S:=fun _ l=>by
  lift b-a to ℕ using sub_nonneg.mpr h with d hd;rw[aE] at l ⊢
  have q:=S.smul_mem (X^d) l
  rwa[←IsScalarTower.algebraMap_smul k⸨X⸩,←bO,←mul_smul,←eY,show(d:ℤ)+ -b= -a by omega] at q
private noncomputable def bM (k : Type u) [Field k] (ι : Type*) : Submodule k⟦X⟧ (ι → k⸨X⸩) :=
  ⟨⟨⟨{v | ∀ i,v i∈Set.range (aF k)},
    fun a b i=>let⟨x,e⟩:=a i;let⟨y,f⟩:=b i;⟨x+y,by rw[map_add,e,f];rfl⟩⟩,
    fun _=>⟨0,map_zero _⟩⟩,fun r _ a i=>let⟨x,e⟩:=a i;⟨r*x,by rw[map_mul,e];rfl⟩⟩
private noncomputable def aA (k : Type u) [Field k] (ι : Type*) : (ι → k⟦X⟧) →ₗ[k⟦X⟧] (ι →
 k⸨X⸩):=⟨⟨(aF k<| · ·),fun _ _=>funext fun _=>map_add ..⟩,
  fun _ _=>funext fun _=>by simp[Algebra.smul_def]⟩
private noncomputable def aY (k : Type u) [Field k] (ι : Type*) : (ι → k⟦X⟧) →ₗ[k] (ι → k) :=
  ⟨⟨(fE<| · ·),fun _ _=>funext fun _=>map_add ..⟩,fun _ _=>funext fun _=>by simp[Algebra.smul_def]⟩
private lemma vZ (c j : ℤ) (x : k⸨X⸩) : (cC k c * x).coeff j = x.coeff (j - c) := by
 conv_lhs=>rw[cC,show j=j-c+c by omega]
 rw[HahnSeries.coeff_single_mul_add,one_mul]
private lemma rQ (a : ℤ) (f : k⸨X⸩) : (∀ m < a, f.coeff m = 0) ↔
 cC k (-a) * f ∈ Set.range (aF k) := by
 simp_rw[gR,vZ];exact⟨fun h _ _=>h _ (by omega),fun h m _=>by simpa using h (m-a) (by omega)⟩
private noncomputable def jX (k : Type u) [Field k] (a : ℤ) : Submodule k⟦X⟧ k⸨X⸩ :=
  ⟨⟨⟨{f | ∀ m<a,f.coeff m=0},fun p q m l=>by simp[p m l,q m l]⟩,fun _ _=>rfl⟩,
    fun r f h=>let⟨g,e⟩:=(rQ a f).mp h;(rQ a _).mpr ⟨r*g,by
      rw[map_mul,e,fX,mL]⟩⟩
private lemma bE (a : ℤ) (f : k⸨X⸩) : f ∈ jX k a ↔ cC k (-a) * f ∈ Set.range (aF k):=rQ a f
private lemma pO (a : ℤ) (f : k⟦X⟧) : aF k f ∈ jX k a ↔ X ^ a.toNat ∣ f := by
 have c:=LaurentSeries.coeff_coe_powerSeries f;rw[X_pow_dvd_iff]
 exact⟨fun h d _=>(c d).symm.trans (h d (by omega)),fun h m _=>(lt_or_ge m 0).elim
  ((gR _).mp ⟨f,rfl⟩ m) fun l=>by
  lift m to ℕ using l;exact(c m).trans (h m (by omega))⟩
private lemma tX {R : Type*} [CommRing R] [IsDomain R] {r} {A : Matrix (Fin r) (Fin r) R} (h :
 A.det ≠ 0) : jG A.mulVec:=fun _ _ e=>funext fun i=>by
  simpa[zS,adjugate_mul,smul_mulVec,h] using zB (zA A.adjugate.mulVec e) i
private abbrev eN (k : Type u) [Field k] r:=Matrix (Fin r) (Fin r) k⟦X⟧
private def mC {r} (S : (eN k r)ˣ) : (eN k r)ˣ :=
  ⟨S.1ᵀ,S.invᵀ,by rw[←transpose_mul,S.inv_val,transpose_one],
    by rw[←transpose_mul,S.val_inv,transpose_one]⟩
private lemma rR {r} (S : (eN k r)ˣ) : S.1.det ≠ 0 :=((jJ _).mp S.isUnit).ne_zero
private theorem dG : ∀ {r : ℕ} (M : Matrix (Fin r) (Fin r) k⟦X⟧), M.det ≠ 0 → ∃ (P
  Q : (Matrix (Fin r) (Fin r) k⟦X⟧)ˣ) (e : Fin r → ℕ), (P : Matrix (Fin r) (Fin r) k⟦X⟧) * M * (Q :
 Matrix (Fin r) (Fin r) k⟦X⟧) = diagonal (fun i => (X : k⟦X⟧) ^ e i):=fun {r} M hdet=>by
  let b:=Pi.basisFun k⟦X⟧ (Fin r);let f:=LinearEquiv.ofInjective M.mulVecLin (tX hdet)
  obtain⟨c,a,g,s⟩:=(fT M.mulVecLin).exists_smith_normal_form_of_rank_eq b f.symm.finrank_eq
  let U (p q:Module.Basis (Fin r) k⟦X⟧ (Fin r→k⟦X⟧)):(eN k r)ˣ:=
    ⟨p.toMatrix q,q.toMatrix p,p.toMatrix_mul_toMatrix_flip q,q.toMatrix_mul_toMatrix_flip p⟩
  have o:(U c b).1*M*(U b (g.map f.symm)).1=diagonal a:=by
   rw[zE,show M*_=b.toMatrix c*diagonal a from zF fun i j=>by
    rw[mul_diagonal];simpa[U,b,mul_apply,Module.Basis.toMatrix_apply,mul_comm (a j)] using
     (show∑x,M i x*f.symm (g j) x=(f (f.symm (g j))).1 i from rfl).trans<|zB
     ((zA Subtype.val (f.apply_symm_apply _)).trans (s j)) i,←zE,
    c.toMatrix_mul_toMatrix_flip b,Matrix.one_mul]
  have d:∏ i,a i≠0:=by simp[←det_diagonal,←o,det_mul,rR,hdet]
  choose u v using fun i=>cV (prod_ne_zero_iff.mp d i (lM i))
  exact⟨U c b,U b (g.map f.symm)*⟨diagonal (fun x=>(u x).inv),diagonal (fun x=>(u x).1),by
      simp[diagonal_mul_diagonal],by simp[diagonal_mul_diagonal]⟩,(psVal<|a ·),by
    rw[Units.val_mul,←zE,o];change diagonal a*diagonal _=_
    rw[diagonal_mul_diagonal];congr;funext i;conv_lhs=>arg 1;rw[v i]
    rw[mul_right_comm,(u i).val_inv,one_mul]⟩
private lemma dW {α β : Type*} [Semiring α] [Semiring β] {n : ℕ} (f : α →+* β) (A B :
 Matrix (Fin n) (Fin n) α) : (A * B).map f = A.map f * B.map f:=by ext;simp[mul_apply]
private noncomputable def aC {r : ℕ} (A : Matrix (Fin r) (Fin r) k⟦X⟧) : (Fin r → k⸨X⸩)
 →ₗ[k⸨X⸩] (Fin r → k⸨X⸩):=mulVecLin (A.map (aF k))
private noncomputable def dR {r : ℕ} (L₁ L₂ : Submodule k⟦X⟧ (Fin r → k⸨X⸩)) (n : ℤ) :
 Submodule k⟦X⟧ (Fin r → k⸨X⸩):= ⨆ m : ℤ,zScale (k:=k) m L₁⊓zScale (k:=k) (n-m) L₂
private noncomputable def aD {r : ℕ} (A₁ A₂ : Matrix (Fin r) (Fin r) k⟦X⟧) (n : ℤ) : Submodule k
 (Fin r → k):=(((dR ((bM k _).map ((aC A₁).restrictScalars k⟦X⟧))
 ((bM k _).comap ((aC A₂).restrictScalars k⟦X⟧)) n).comap (aA k _)).restrictScalars k).map (aY k _)
private lemma dX {r : ℕ} (A₁ A₂ : Matrix (Fin r) (Fin r) k⟦X⟧) : Antitone (aD A₁ A₂) :=
 fun _ _ h=>map_mono (comap_mono (iSup_mono fun m=>inf_le_inf_left _ (pN (sub_le_sub_right h m) _)))
private noncomputable def aT {r : ℕ} (A₁ A₂ : Matrix (Fin r) (Fin r) k⟦X⟧) (n : ℤ) : ℕ :=
 Module.finrank k (aD A₁ A₂ n)-Module.finrank k (aD A₁ A₂ (n+1))
private lemma gX {r : ℕ} (A : Matrix (Fin r) (Fin r) k⟦X⟧) (n : ℤ) : aD 1 A n = (((zScale (k := k) n
 ((bM k _).comap ((aC A).restrictScalars k⟦X⟧))).comap (aA k _)).restrictScalars k).map (aY k _) :=
 by
 let L:=bM k (Fin r);let R:=L.comap ((aC A).restrictScalars k⟦X⟧)
 unfold aD dR;rw[show L.map _=L by ext;simp[aC,Matrix.map_one]]
 ext;refine⟨fun⟨x,l,e⟩=>e▸ ?_,fun⟨x,l,e⟩=>⟨x,le_iSup (fun m=>zScale m L⊓
   zScale (n-m) R) 0 ⟨by rw[iH];exact(⟨x ·,rfl⟩),by rwa[sub_zero]⟩,e⟩⟩
 obtain⟨y,u,z,v,o⟩:=mem_sup.mp<|iSup_le (fun m=>(le_or_gt 1 m).elim
   (fun h=>inf_le_left.trans<|(pN h _).trans le_sup_left) fun _=>
   inf_le_right.trans<|(pN (a:=n) (by omega) _).trans le_sup_right) l
 choose g u using (aE ..).mp u;refine⟨x-(X*g ·),show aA k _ _∈_ by
  convert v;refine funext fun i=>show aF k (x i-X*g i)=z i by
   rw[map_sub,map_mul,u i,show aF k (x i)=y i+z i from (zB o i).symm]
   simp[cC,←_root_.mul_assoc,HahnSeries.single_mul_single],by ext;simp[aY]⟩
private lemma nU {r} (A : eN k r) (x) : (A.map (aF k)) *ᵥ aA k
 _ x = aA k _ (A *ᵥ x):=by ext;simp[aA,mulVec,dotProduct]
private noncomputable def mD {r} (U : (eN k r)ˣ) : (Fin r → k) ≃ₗ[k] (Fin r
 → k):=let c:=fE (R:=k);⟨mulVecLin (U.1.map c),mulVecLin (U.inv.map c),
  fun _=>by simp[←dW c,Matrix.map_one],
  fun _=>by simp[←dW c,Matrix.map_one]⟩
private lemma rT {r} (A : eN k r) (x) : aY k _ (A *ᵥ x) =
 (A.map fE) *ᵥ aY k _ x:=by ext;simp[aY,mulVec,dotProduct]
private lemma rV {r} (S : (eN k r)ˣ) (y) : y ∈ bM k (Fin r) ↔ aC S.1 y ∈ bM k _ :=
  have f (A:eN k r) {z} (h:z∈bM k _):aC A z∈_:=by
   choose g hg using h;exact fun i=>⟨(A*ᵥg) i,by
    simpa[aC,←funext hg,aA] using(zB (nU A g) i).symm⟩
  ⟨f S.1,fun h=>by
   simpa[aC,zS,←dW,Matrix.map_one] using f S.inv h⟩
private lemma wA {r} {A₁ A₂ : eN k r} {P Q : (eN k r)ˣ} {e : Fin r → ℕ} (hPQ : P.1 * (A₂ * A₁) * Q.1
 = diagonal (X ^ e ·)) (n : ℤ) (p) (hp : ∀ i, X ^ (-((-(n + e i)) / 2)).toNat ∣ ((P.1 * A₂) *ᵥ p) i)
 : aY k _ p ∈ aD A₁ A₂ n := by
 classical
 let B:=(P.1*A₂).map (aF k);let G:=(A₁*Q.1).map (aF k);let v:=(P.1*A₂)*ᵥp
 have O:B*G=diagonal (cC k<|e ·):=by
  rw[←dW,←zE,zE P.1,hPQ]
  exact zF fun i j=>by by_cases h:i=j<;>simp[h,bO]
 have Y i x:B*ᵥ(G*ᵥPi.single i (cC k (-(e i:ℤ))*x))=Pi.single i x:=funext fun j=>
  by rw[zS,O,mulVec_diagonal]
     by_cases h:j=i<;>simp[h,←_root_.mul_assoc,←eY,fV]
 refine⟨p,show aA k _ p∈dR _ _ n from ?_,rfl⟩
 rw[show aA k _ p=∑ i,G*ᵥPi.single i (cC k (-(e i:ℤ))*aF k (v i)) from
  tX (A:=B) (fun h=>(prod_ne_zero_iff.mpr fun i _=>show cC k (e i)≠0 by
    simp[cC]) (by simpa[det_mul,h] using(zA det O).symm))
  (by rw[nU,mulVec_sum];simp_rw[Y];exact funext fun _=>by simp[aA,v])]
 refine sum_mem fun i _=>?_;set d:ℤ:= -((-(n+e i))/2)
 have Z:=(pO d _).mpr (hp i);obtain⟨f,U⟩:=(bE d _).mp Z
 refine le_iSup (fun m=>zScale m _⊓zScale (n-m) _) (d-e i) ⟨(aE ..).mpr
  ⟨aA k _ (Q.1*ᵥPi.single i f),fun _=>⟨_,rfl⟩,by
   change A₁.map _*ᵥ_=_;rw[←nU,zS,←dW,←mX];refine zA _ (funext fun b=>?_);by_cases h:b=i
   · subst h;change aF k ((Pi.single b f:Fin r→k⟦X⟧) b)=_
     simp only[Pi.single_eq_same,bJ,a9,U,←_root_.mul_assoc,←eY,
      show -(d-(e b:ℤ))+ -(e b:ℤ)= -d by omega];rfl
   · simp[aA,h]⟩,(aE ..).mpr ((rV P _).mpr ?_)⟩
 change aC P.1 (aC A₂ _)∈bM k _
 rw[show aC P.1 (aC A₂ _)=cC k (-(n-(d-e i)))•Pi.single i (aF k (v i))
  by simp only[aC,qO,map_smul];rw[zS,←dW,Y]]
 intro j;by_cases h:j=i
 · subst h;rw[bJ,Pi.single_eq_same,a9]
   exact(bE (n-(d-e j)) (aF k (v j))).mp fun _ _=>Z _ (by omega)
 · exact⟨0,by simp[h]⟩
private lemma gA {r : ℕ} {M : Matrix (Fin r) (Fin r) k⟦X⟧} {P Q : (Matrix (Fin r) (Fin r) k⟦X⟧)ˣ} {e
 : Fin r → ℕ} (h : P.1 * M * Q.1 = diagonal fun i => (X : k⟦X⟧) ^ e i) (n : ℤ) : aT 1 M n =
 (univ.filter fun i : Fin r => (e i : ℤ) = n).card := by
 classical
 let E:=mD Q⁻¹;have c (m:ℤ):Module.finrank k (aD 1 M m)=
  (univ.filter (m.toNat≤e ·)).card:=by
  have w v:v∈aD 1 M m↔∀ i,¬ m.toNat≤e i→E v i=0:=by
   rw[gX];refine⟨fun⟨p,l,o⟩ i g=>o▸?_,fun g=>?_⟩
   · have d:=(rV P _).mp (show aC M _∈_ from(aE ..).mp l) i
     simp only[aC,qO,map_smul,zS,nU,bJ,a9,←bE] at d
     rw[show aA k _ _ i=aF k (X^e i*(Q.inv*ᵥp) i) from zA (aF k)
      (by rw[←mulVec_diagonal (X^e ·),←h,zS,zE,Q.val_inv,
        Matrix.mul_one]),pO] at d
     exact(zB (rT Q.inv p) i).symm.trans<|X_dvd_iff.mp<|(mul_dvd_mul_iff_left
       (pow_ne_zero _ mO)).mp (pow_succ (X:k⟦X⟧) (e i)▸ (pow_dvd_pow X (by omega)).trans d)
   · refine⟨Q.1*ᵥ(C<|E v ·),(aE ..).mpr ((rV P _).mpr fun i=>?_),by
      rw[rT,show aY k _ (C<|E v ·)=E v by ext;simp[aY]]
      exact E.symm_apply_apply v⟩
     simp only[aC,LinearMap.restrictScalars_apply,qO,map_smul,zS,nU,←zE,h,bJ,a9]
     change cC k (-m)*aF k ((diagonal (X^e ·)*ᵥ_) i)∈_
     rw[mulVec_diagonal,←bE,pO]
     by_cases l:m.toNat≤e i<;>[exact dvd_mul_of_dvd_left (pow_dvd_pow _ l) _;simp[g i l]]
  exact(LinearEquiv.ofBijective (R:=k) (M:=aD 1 M m) (M₂:={i // m.toNat≤e i}→k)
    ⟨⟨(E ·.1 ·.1),fun _ _=>by ext;simp⟩,fun _ _=>by ext;simp⟩ ⟨fun a b q=>zH<|
    E.injective<|funext fun i=>if l:m.toNat≤e i then zB q ⟨i,l⟩ else by
     rw[(w _).mp a.2 i l,(w _).mp b.2 i l],fun f=>⟨⟨E.symm fun i=>if l:m.toNat≤e i
     then f ⟨i,l⟩ else 0,(w _).mpr fun _ l=>by rw[E.apply_symm_apply,kD l]⟩,
     funext fun i=>by dsimp;rw[E.apply_symm_apply,kE i.2]⟩⟩).finrank_eq.trans
    (by simp[Fintype.card_subtype])
 rw[aT,c n,c (n+1),←card_sdiff_of_subset fun _=>by simp;omega]
 exact zA card (Finset.ext fun _=>by simp;omega)
private lemma gS {r : ℕ} (P Q : (Matrix (Fin r) (Fin r) k⟦X⟧)ˣ) (M : Matrix (Fin
 r) (Fin r) k⟦X⟧) (hdet : M.det ≠ 0) : psVal (P.1 * M * Q.1).det = psVal M.det := by
 simp[det_mul,eK,rR,hdet,fun S:(eN k r)ˣ=>dF ((isUnit_iff_isUnit_det _).mp S.isUnit)]
private theorem pP {M : Matrix (Fin 2) (Fin 2) k⟦X⟧} (hdet : M.det ≠ 0) {e₀ : ℕ} (hdvd : ∀ i j, X ^
 e₀ ∣ M i j) (hsharp : ∃ i j, M i j ≠ 0 ∧ psVal (M i j) = e₀) : 2 * e₀ ≤ psVal M.det ∧ ∀ n : ℤ, aT 1
 M n = (if n = (e₀ : ℤ) then 1 else 0) + (if n = ((psVal M.det - e₀ : ℕ) : ℤ) then 1 else 0) := by
 obtain⟨P,Q,e,q⟩:=dG M hdet
 have s:e 0+e 1=psVal M.det:=by
  simpa[q,Fin.prod_univ_two,←pow_add,cB] using gS P Q M hdet
 have v {d} {A:eN k 2} (U V) (h:∀ i j,X^d∣A i j) i j:X^d∣(U*A*V) i j:=by
  simp only[mul_apply];exact dvd_sum fun _ _=>dvd_mul_of_dvd_left
   (dvd_sum fun _ _=>dvd_mul_of_dvd_right (h _ _) _) _
 have p {d} {f:k⟦X⟧} (o:f≠0) (h:X^d∣f):d≤psVal f:=((bF d).mp h).resolve_left o
 have f i:e₀≤e i:=cB (k:=k) (e i)▸p (pow_ne_zero _ mO) (by simpa[q] using v P.1 Q.1 hdvd i i)
 have:e 0⊓e 1=e₀:=(let⟨i,j,o,c⟩:=hsharp;c▸p o
   (show M=P.inv*diagonal (X^e ·)*Q.inv by rw[←q];simp[zE]▸
     v P.inv Q.inv (fun a b=>by fin_cases a<;>fin_cases b<;>simp[pow_dvd_pow X]) i j)
   ).antisymm (le_inf (f 0) (f 1))
 refine⟨by omega,fun n=>?_⟩;rw[gA q n,card_filter,cZ]
 rcases min_cases (e 0) (e 1) with _ | _
 · simp[show e 0=e₀ by omega,show e 1=psVal M.det-e₀ by omega,eq_comm]
 · rw[add_comm];simp[show e 1=e₀ by omega,show e 0=psVal M.det-e₀ by omega,eq_comm]
private def fH {r : ℕ} (U : Submodule k (Fin r → k)) : Submodule k (Fin r → k) :=
  ⟨⟨⟨{w | ∀ v∈U,v⬝ᵥw=0},fun a b v l=>by simp[dotProduct_add,a v l,b v l]⟩,
    fun _ _=>dotProduct_zero _⟩,fun _ _ h v l=>by simp[dotProduct_smul,h v l]⟩
private theorem eH {r : ℕ} {A₁ A₂ : Matrix (Fin r) (Fin r) k⟦X⟧} (h₁ : A₁.det ≠ 0) (h₂
 : A₂.det ≠ 0) (n : ℤ) : fH (aD A₁ A₂ n) = aD A₂ᵀ A₁ᵀ (1 - n) := by
 classical
 have D {B:eN k r} {a b x y} (u:x∈zScale a ((bM k _).map ((aC B).restrictScalars k⟦X⟧)))
  (v:y∈zScale b ((bM k _).comap ((aC Bᵀ).restrictScalars k⟦X⟧))) :
  x⬝ᵥy∈jX k (a+b):=by
  rcases(aE ..).mp u with⟨_,u,o⟩;choose f u using u
  choose g v using show aC Bᵀ _∈bM k _ from(aE ..).mp v
  refine(bE ..).mpr ⟨f⬝ᵥg,?_⟩
  rw[show cC k (-(a+b))*(x⬝ᵥy)=(B.map (aF k)*ᵥ(aF k<|f ·))⬝ᵥcC k (-b)•
   y by rw[funext u,show B.map _*ᵥ_=_ from o];simp[dotProduct,mul_sum,eY,
     _root_.mul_assoc,mul_left_comm]]
  conv_rhs=>rw[dotProduct_comm,dotProduct_mulVec,←transpose_transpose (B.map _),
   vecMul_transpose,←transpose_map,show Bᵀ.map _*ᵥ_=_ from(funext v).symm,dotProduct_comm]
  simp[dotProduct]
 refine le_antisymm (fun w W=>?_) fun _ ⟨q,L,R⟩ _ ⟨p,M,T⟩=>by
  have F:=iSup_induction _ (motive:=(· ⬝ᵥaA k _ q∈jX k 1)) M (fun a x u=>
    iSup_induction _ (motive:=(x⬝ᵥ · ∈jX k 1)) L (fun b y v t _=>
      (lt_or_ge t (a+(1-n-b))).elim (D u.1 v.2 t) fun _=>dotProduct_comm x y▸
       D (B:=A₂ᵀ) v.1 u.2 t (by omega)) (by simp) fun _ _ s t=>by
      rw[dotProduct_add];exact add_mem s t) (by simp) fun _ _ s t=>by
    rw[add_dotProduct];exact add_mem s t
  have O:=X_dvd_iff.mp (by
    simpa using(pO 1 (p⬝ᵥq)).mp (by simpa[aA,dotProduct] using F))
  simpa[←T,←R,aY,dotProduct] using O
 obtain⟨P,Q,e,I⟩:=dG (A₂*A₁) (by simp[det_mul,h₁,h₂])
 let g (m:ℤ) j:ℤ:= -((-(m+e j))/2);let N:=univ.sup fun i=>((e i:ℤ)-g n i).toNat
 have A i:(e i:ℤ)≤N+g n i:=by
  have:=le_sup (f:=fun j=>((e j:ℤ)-g n j).toNat) (lM i);omega
 let c i:=((N:ℤ)+g n i-e i).toNat;let H:=A₁*Q.1*diagonal (X^c · : _→k⟦X⟧)
 obtain⟨U,V,h,Y⟩:=dG H (by simp[H,det_mul,h₁,rR,prod_ne_zero_iff,X_ne_zero])
 have K {B₁ B₂} {P₁ Q₁ S:(eN k r)ˣ} (s:P₁.1*(B₂*B₁)*Q₁.1=diagonal (X^e ·)) m i
  (b:_→ℕ) (t:∀ j,0<g m j→X^((g m j).toNat+b j) ∣ X^b j*((P₁.1*B₂*S.inv)*ᵥPi.single i 1) j) :
  (mD S).symm (Pi.single i 1)∈aD B₁ B₂ m:=by
  have q:=wA s m (S.inv*ᵥPi.single i 1) fun j=>(le_or_gt (g m j) 0).elim
   (fun z=>by rw[Int.toNat_of_nonpos z,pow_zero];exact one_dvd _) fun z=>
   (mul_dvd_mul_iff_left (pow_ne_zero (b j) mO)).mp (by rw[mul_comm (X^_),←pow_add,zS];exact t j z)
  rwa[rT,show aY k _ (Pi.single i (1:k⟦X⟧))=Pi.single i 1 by
   ext j;by_cases o:j=i<;>simp[aY,o]] at q
 let E:=mD (mC U⁻¹);have J {a b} (o:a≤b):(X:k⟦X⟧)^a∣X^b:=pow_dvd_pow X o
 rw[show w=∑ i,E w i•E.symm (Pi.single i 1) from E.injective (by ext;simp[map_sum,
   Finset.sum_apply,zI])]
 refine sum_mem fun i _=>(lt_or_ge N (h i)).elim (fun l=>smul_mem _ _<|K (P₁:=mC Q)
   (Q₁:=mC P) (by simpa[mC,zE] using zA transpose I) (1-n) i c
   fun j z=>(J (b:=h i) (by have:=A j;dsimp only[c,g] at *;omega)).trans ⟨V.invᵀ j i,
    by simpa[H,mC,zE,mul_comm (X^h i)] using zA (· j i)
        (show Hᵀ*U.1ᵀ=V.invᵀ*diagonal (X^h ·) by
          simpa[←zE,←transpose_mul,V.val_inv] using zA (V.invᵀ* ·) (zA transpose Y))⟩) fun l=>by
   suffices(mD U).symm (Pi.single i 1)∈aD A₁ A₂ n by
    rw[show E w i=(mD U).symm (Pi.single i 1)⬝ᵥw by simp[E,mD,mC,mulVec,
      dotProduct,zI,mul_comm],W _ this,zero_smul];exact zero_mem _
   refine K I n i (fun _=>N) fun j z=>(J (b:=e j+c j) (by
     have:=A j;dsimp only[c,g] at *;omega)).trans ⟨V.1 j i*X^(N-h i),?_⟩
   have o:=zA (fun M=>M j i*X^(N-h i)) (show P.1*A₂*U.inv*
     diagonal (X^h ·)=diagonal (fun a=>X^(e a+c a))*V.1 by
     simp_rw[pow_add,←diagonal_mul_diagonal,←I,←Y];simp[H,zE])
   simp only[mul_diagonal,diagonal_mul,_root_.mul_assoc,←pow_add,Nat.add_sub_of_le l,
    mul_comm _ (X^N)] at o;simpa[zE,_root_.mul_assoc] using o
private theorem iU {r : ℕ} {M Z W : Matrix (Fin r) (Fin r) k⟦X⟧} {e : Fin r → ℕ} (hZ : (Z.map (fE (R
 := k))).det ≠ 0) (hW : (W.map (fE (R := k))).det ≠ 0) (hfac : M * Z = W * diagonal fun j => (X :
 k⟦X⟧) ^ e j) (n : ℤ) : aT 1 M n = (univ.filter fun j : Fin r => (e j : ℤ) = n).card :=
  let u {A:eN k r} (h:(A.map fE).det≠0):=((jJ A).mpr<|
    isUnit_iff_constantCoeff.mpr (constantCoeff.map_det A▸h.isUnit)).unit
  gA (P:=(u hW)⁻¹) (Q:=u hZ) (by change (u hW).inv*M*Z=_;rw[
    zE,hfac,←zE,show (u hW).inv*W=1 from (u hW).inv_val,Matrix.one_mul]) n
private lemma rW {r} (g : pF k (Fin r → k)) (v) : v ⬝ᵥ (g <| Pi.single · 1) = g v := by
 conv_rhs=>rw[show v=∑ i,v i•Pi.single i 1 by ext;simp[zI]]
 simp[dotProduct]
private lemma iI {r : ℕ} (U : Submodule k (Fin r → k)) : fH (fH U) = U :=
  by
  let E:(Fin r→k)≃ₗ[k]pF k (Fin r→k):=
    ⟨⟨⟨fun w=>⟨⟨(dotProduct · w),fun x y=>add_dotProduct x y w⟩,fun c x=>smul_dotProduct c x w⟩,
      fun a b=>zC fun x=>dotProduct_add x a b⟩,fun c w=>zC fun x=>dotProduct_smul c x w⟩,
     (· <|Pi.single · 1),fun _=>funext fun _=>by simp,fun g=>zC (rW g)⟩
  have d (W:Submodule k (Fin r→k)):Module.finrank k W+Module.finrank k (fH W)=r:=
    ((E.ofSubmodules (fH W) W.dualAnnihilator<|Submodule.ext fun f=>⟨fun⟨w,h,e⟩=>
      e▸(mem_dualAnnihilator (E w)).mpr h,fun h=>⟨_,fun x l=>(rW f x).trans
      ((mem_dualAnnihilator f).mp h x l),E.apply_symm_apply f⟩⟩).finrank_eq.symm▸
      Subspace.finrank_add_finrank_dualAnnihilator_eq W).trans (Module.finrank_fin_fun k)
  have:=d U;have:=d (fH U);exact(eq_of_le_of_finrank_eq
    (show U≤fH (fH U) from fun v l w h=>dotProduct_comm w v▸h v l)
    (by omega)).symm
end SmithAndJantzen
section DVRRamification
open PowerSeries Matrix Submodule
variable {k : Type u} [Field k]
private def cG (n : ℤ) (v : ℕ) : ℤ:= -((-n)/v)
private lemma eR {n t : ℤ} {v : ℕ} (hv : 0 < v) : cG n v ≤ t ↔ n ≤ v * t :=
  by rw[cG,_root_.neg_le,Int.le_ediv_iff_mul_le (by positivity),neg_mul,
       _root_.neg_le_neg_iff,mul_comm]
private lemma tZ {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : fE a = 0) (f : R⟦X⟧) :
 fE (subst a f) = fE f := by
 rw[←kV,coeff_subst' (.of_constantCoeff_zero' ha),finsum_eq_single _ 0
  fun d _=>by cases d<;>simp_all[pow_succ,coeff_zero_eq_constantCoeff]]
 simp[coeff_zero_eq_constantCoeff]
private theorem lJ {r : ℕ} {w : k⟦X⟧} (hw : w ≠ 0) (hv : 0 < psVal w) {A₁ A₂ : Matrix (Fin r) (Fin
 r) k⟦X⟧} (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (n : ℤ) : aD (A₁.map (subst w)) (A₂.map (subst w)) n =
 aD A₁ A₂ (cG n (psVal w)) := by
 set v:=psVal w;rcases cV hw with⟨u,Y⟩
 have O:=X_dvd_iff.mp (by simpa using (bF 1).mpr (.inr hv))
 have E:=HasSubst.of_constantCoeff_zero' O
 let φ : k⟦X⟧ →+* k⟦X⟧:=(substAlgHom (R:=k) E).toRingHom
 have J : ⇑φ=subst w:=n0 E;have W : φ X=w:=substAlgHom_X E;have C f:fE (φ f)=fE f:=zB J f▸tZ O f
 have D {f} (h:f≠0) : φ f≠0:=let⟨s,e⟩:=cV h;by
  rw[e,map_mul,map_pow,W];exact mN
   (fun z=>(s.isUnit.map fE).ne_zero (by rw[←C,z,map_zero])) (pow_ne_zero _ hw)
 have I:jG ((aF k).comp φ):=cF.comp<|
  (injective_iff_map_eq_zero' φ).mpr fun _=>⟨fun z=>by_contra (D · z),(· ▸map_zero φ)⟩
 let Φ:=IsFractionRing.lift (K:=k⸨X⸩) I
 have G f : Φ (aF k f)=aF k (φ f):=IsFractionRing.lift_algebraMap I f
 clear_value φ Φ
 have H (d:ℕ):cC k d=aF k X^d:=(bO d).trans (map_pow ..);have Z:∀ t:ℤ,cC k t=aF k X^t
  | (d:ℕ)=>H d
  | .negSucc d=>eq_inv_of_mul_eq_one_left<|show _*aF k X^(d+1)=1 by
   rw[←H (d+1),←eY,show Int.negSucc d+(d+1:ℕ)=0 by omega,fV]
 let U:=Units.map (aF k).toMonoidHom u
 have L (B₁ B₂:eN k r) q:aD B₁ B₂ (cG q v)≤aD (B₁.map φ) (B₂.map φ) q:=by
  have T m (x:Fin r→_) {S:Submodule k⟦X⟧ _} (h:(Φ<|cC k (-m)*x ·)∈S) : (Φ<|x ·)∈zScale (v*m) S:=by
   have e:aF k (u^m).1*Φ (cC k (-m))=cC k (-(v*m)):=by
    rw[Z,map_zpow₀,G X,W,Y,map_mul,map_pow,mul_zpow,←zpow_natCast,←zpow_mul,mul_neg,←Z,
     ←_root_.mul_assoc,show aF k u.1^(-m)=(U^(-m)).1 from(Units.val_zpow_eq_zpow_val U (-m)).symm,
     show aF k (u^m).1=(U^m).1 from zA Units.val ((Units.map (aF k).toMonoidHom).map_zpow u m),
     ←Units.val_mul,←zpow_add,add_neg_cancel,zpow_zero,Units.val_one,one_mul]
   rw[aE];convert S.smul_mem (u^m).1 h using 1;exact funext fun _=>
    show cC k _*Φ _=aF k _*Φ _ by rw[map_mul,←_root_.mul_assoc,e]
  have mp (B:eN k r) y:(Φ<|aC B y ·)=aC (B.map φ) (Φ<|y ·):=
   funext fun _=>by
    simp only[aC,qO,mulVec,dotProduct,map_apply,map_sum,map_mul,G]
  have F {y:Fin r→_} (h:y∈bM k _):(Φ<|y ·)∈bM k _:=fun i=>let⟨f,e⟩:=h i;⟨φ f,by dsimp;rw[←e,G];rfl⟩
  have:=(eR (n:=q) hv).mp aB
  rintro _ ⟨p,N,rfl⟩;refine⟨(φ<|p ·),?_,funext fun _=>C _⟩
  rw[SetLike.mem_coe,restrictScalars_mem,mem_comap] at N ⊢
  rw[show aA k _ (φ<|p ·)=(Φ<|aA k _ p ·) from funext fun _=>(G _).symm]
  exact iSup_induction _ (motive:=fun x=>(Φ<|x ·)∈dR _ _ q) N
   (fun m x ⟨a,b⟩=>mem_iSup_of_mem (v*m) ⟨T m x (by
     rcases(aE ..).mp a with⟨y,l,e⟩
     exact⟨_,F l,(mp B₁ y).symm.trans (funext fun i=>zA Φ (zB e i))⟩),
     pN (by linarith) _<|T (cG q v-m) x (by
       rw[mem_comap,LinearMap.restrictScalars_apply,←mp B₂];exact F ((aE _ (comap _ _) _).mp b))⟩)
   (by convert zero_mem (dR _ _ q) using 1;ext;simp) fun _ _ a b=>by
   convert add_mem a b using 1;ext;simp
 rw[←J];refine le_antisymm ?_ (L A₁ A₂ n);have l:=L A₂ᵀ A₁ᵀ (1-n)
 rw[show cG (1-n) v=1-cG n v from eq_of_forall_ge_iff fun t=>by
  simp[eR hv,show 1-cG n v≤t↔¬ cG n v≤ -t by omega]
  omega,←eH h₁ h₂,transpose_map,transpose_map,←eH (φ.map_det A₁▸D h₁) (φ.map_det A₂▸D h₂)] at l
 rw[←iI (aD A₁ A₂ _)];exact fun u y x z=>(dotProduct_comm x u).trans (l z u y)
end DVRRamification
/-- RTT generator index set `{0, 1} x {0, 1} x N_{>= 1}` for `Y(sl_2)`. -/
abbrev RTTIdx : Type := Fin 2 × Fin 2 × {r : ℕ // 1 ≤ r}
/-- Free `k`-algebra presentation of the RTT bialgebra `Y(sl_2)`. -/
abbrev YangianBialg (k : Type u) [CommSemiring k] : Type u := FreeAlgebra k RTTIdx
private abbrev sV := @YangianBialg
section YangianBialgebra
open Finset TensorProduct
open Algebra.TensorProduct (map assoc lid rid)
variable {k : Type u} [CommRing k]
/-- RTT mode `T_{i, j}^{(r)}`. -/
def tMode (k : Type u) [CommRing k] (i j : Fin 2) : ℕ → YangianBialg k
  | 0 => if i = j then 1 else 0
  | r + 1 => FreeAlgebra.ι k (i, j, ⟨r + 1, Nat.succ_pos r⟩)
/-- RTT comultiplication `Delta(T_{i, j}^{(r)}) = sum_s sum_l T_{i, l}^{(r - s)} (x) T_{l,
j}^{(s)}`. -/
noncomputable def yangianComulAlgHom (k : Type u) [CommRing k] : YangianBialg k →ₐ[k] (YangianBialg
  k ⊗[k] YangianBialg k) := FreeAlgebra.lift k fun idx =>
  ∑ l : Fin 2, ∑ s ∈ Finset.range (idx.2.2.1 + 1),
    tMode k idx.1 l s ⊗ₜ[k] tMode k l idx.2.1 (idx.2.2.1 - s)
private noncomputable abbrev sU := @yangianComulAlgHom
/-- RTT counit `eps(T_{i, j}^{(r)}) = 0` for `r >= 1`. -/
noncomputable def yangianCounitAlgHom (k : Type u) [CommRing k] : YangianBialg k →ₐ[k] k :=
  FreeAlgebra.lift k fun _ => 0
private noncomputable abbrev tT := @yangianCounitAlgHom
private lemma eA (i j : Fin 2) (r : ℕ) : sU k (tMode k i j r) = ∑ l,
 ∑ s ∈ range (r + 1), tMode k i l s ⊗ₜ[k] tMode k l j (r - s) := by
 cases r<;>[fin_cases i<;>fin_cases j;skip]<;>
  simp[tMode,yangianComulAlgHom,Fin.sum_univ_two,Algebra.TensorProduct.one_def]
private lemma bD (i j : Fin 2) (r : ℕ) : tT k (tMode k i j r) = if
 r = 0 ∧ i = j then 1 else 0:=by cases r<;>simp[tMode,yangianCounitAlgHom]
private lemma rX {B : Type u} [Ring B] [Algebra k B] {f g : sV k →ₐ[k] B} (h : ∀ i j
 r, f (tMode k i j (r + 1)) = g (tMode k i j (r + 1))) : f = g :=
  FreeAlgebra.hom_ext<|funext fun⟨i,j,r,l⟩=>by cases r<;>[omega;exact h i j _]
private lemma nO (k : Type u) [CommRing k] : (cT k (sV k) (sV k) (sV k)).toLinearMap ∘ₗ
 LinearMap.rTensor _ (sU k).toLinearMap ∘ₗ (sU k).toLinearMap = LinearMap.lTensor _ (sU
 k).toLinearMap ∘ₗ (sU k).toLinearMap :=
  let Δ:=sU k
  zA AlgHom.toLinearMap<|rX (f:=(assoc k k k _ _ _).toAlgHom.comp ((map Δ (.id k _)).comp Δ))
    (g:=(map (.id k _) Δ).comp Δ) fun _ _ _=>by
    simp only[Δ,AlgHom.comp_apply,eA,map_sum,Algebra.TensorProduct.map_tmul,
     AlgHom.id_apply,sum_tmul,tmul_sum]
    conv_lhs=>arg 2;ext;rw[lT]
    rw[lT];refine dY rfl fun _ _=>?_
    conv_rhs=>rw[lT]
    refine dY rfl fun _ _=>?_;simp_rw[sum_sigma']
    refine sum_nbij' (fun p=>⟨p.2,p.1-p.2⟩) (fun q=>⟨q.1+q.2,q.1⟩) ?_ ?_ ?_ ?_ ?_<;>
      rintro⟨_,_⟩ h<;>
        simp only[mem_sigma,mem_range,Sigma.mk.injEq,heq_eq_eq,and_true,true_and] at h ⊢
    all_goals first | omega | (rw[Nat.sub_sub_sub_cancel_right (by omega)];rfl)
private lemma jB (k : Type u) [CommRing k] : LinearMap.rTensor _
  (tT k).toLinearMap ∘ₗ (sU k).toLinearMap = TensorProduct.mk k k
 (sV k) 1:=zC fun x=>(TensorProduct.lid k _).injective<|(AlgHom.congr_fun (rX
  (f:=(lid k _).toAlgHom.comp ((pC
  (tT k) (.id k _)).comp (sU k))) (g:= .id k _) fun i _ _=>by
  fin_cases i<;>simp[eA,bD,sum_range_succ']) x).trans
  (one_smul k x).symm
private lemma jC (k : Type u) [CommRing k] : LinearMap.lTensor _
  (tT k).toLinearMap ∘ₗ (sU k).toLinearMap = (TensorProduct.mk k
 (sV k) k).flip 1:=zC fun x=>(TensorProduct.rid k _).injective<|(AlgHom.congr_fun (rX
  (f:=(rid k k _).toAlgHom.comp ((map (.id k _)
  (tT k)).comp (sU k))) (g:= .id k _) fun _ j n=>by
  have z (a:ℕ→ sV k) : ∑ x∈range n,(if n+1 - x = 0 then a x else 0) = 0:=
    eV fun _ l=>jP (by have:=mem_range.mp l;omega)
  fin_cases j<;>simp[eA,bD,sum_range_succ,z]) x).trans
  (one_smul k x).symm
/-- Coassociativity and counit laws for the RTT bialgebra `Y(sl_2)`. -/
theorem yangianCoalgebra_laws (k : Type u) [CommRing k] : (TensorProduct.assoc k (YangianBialg k)
  (YangianBialg k) (YangianBialg k)).toLinearMap ∘ₗ LinearMap.rTensor (YangianBialg k)
  (yangianComulAlgHom k).toLinearMap ∘ₗ (yangianComulAlgHom k).toLinearMap = LinearMap.lTensor
  (YangianBialg k) (yangianComulAlgHom k).toLinearMap ∘ₗ (yangianComulAlgHom k).toLinearMap ∧
  LinearMap.rTensor (YangianBialg k) (yangianCounitAlgHom k).toLinearMap ∘ₗ (yangianComulAlgHom
  k).toLinearMap = (TensorProduct.mk k k (YangianBialg k)) 1 ∧ LinearMap.lTensor (YangianBialg k)
  (yangianCounitAlgHom k).toLinearMap ∘ₗ (yangianComulAlgHom k).toLinearMap = (TensorProduct.mk k
  (YangianBialg k) k).flip 1 :=
  ⟨nO k,jB k,jC k⟩
/-- `k`-coalgebra instance on `YangianBialg k`. -/
noncomputable instance instYangianCoalgebra (k : Type u) [CommRing k] : Coalgebra k (YangianBialg k)
  where
  comul := (yangianComulAlgHom k).toLinearMap
  counit := (yangianCounitAlgHom k).toLinearMap
  coassoc := (yangianCoalgebra_laws k).1
  rTensor_counit_comp_comul := (yangianCoalgebra_laws k).2.1
  lTensor_counit_comp_comul := (yangianCoalgebra_laws k).2.2
/-- `k`-bialgebra instance on `YangianBialg k`. -/
noncomputable instance instYangianBialgebra (k : Type u) [CommRing k] : Bialgebra k (YangianBialg k)
  where
  counit_one := (yangianCounitAlgHom k).map_one
  mul_compr₂_counit := LinearMap.ext₂ (yangianCounitAlgHom k).map_mul
  comul_one := (yangianComulAlgHom k).map_one
  mul_compr₂_comul := LinearMap.ext₂ (yangianComulAlgHom k).map_mul
end YangianBialgebra
section NormalizingSeries
open PowerSeries Finset
/-- Rational coefficients of `(1 - X)^{-1/2}`. -/
def normCoeff : ℕ → ℚ
  | 0 => 1
  | m + 1 => (1 / 2 : ℚ) * ((-1 : ℚ) ^ (m + 1) - (∑ j : Fin m, (Nat.choose m j.1 : ℚ) *
    normCoeff (j.1 + 1)) - ∑ p : Fin m, normCoeff (p.1 + 1) * ∑ j : Fin (m - p.1),
    (Nat.choose (m - p.1 - 1) j.1 : ℚ) * normCoeff (j.1 + 1))
termination_by m => m
decreasing_by
  all_goals first | exact Nat.lt_succ_of_lt (Nat.succ_lt_succ j.2) |
    exact Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2) | omega
/-- Rational power series `(1 - X)^{-1/2}` in `Q[[X]]`. -/
def normSeriesQ : ℚ⟦X⟧ := PowerSeries.mk normCoeff
/-- Formal series `-X /` in `R[[X]]`. -/
noncomputable def mobiusMinus (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1
private lemma uA (R : Type*) [CommRing R] : (1 - X) * mobiusMinus R = X := by
 ext (_ | _ | _)<;>simp[mobiusMinus,sub_mul,coeff_X]
private lemma rY (R : Type*) [CommRing R] : HasSubst (mobiusMinus R) :=
  .of_constantCoeff_zero' (by simp[mobiusMinus])
private lemma pQ : ∀ d n, coeff n (mobiusMinus ℚ ^ (d + 1)) = ((n - 1).choose d : ℚ) - if n = 0 ∧ d
 = 0 then 1 else 0
  | 0, 0 | 0, _ + 1 => by simp[mobiusMinus]
  | _ + 1, 0 => by rw[pow_succ];simp[mobiusMinus]
  | d + 1, n + 1 => by
   let w:=mobiusMinus ℚ;rw[show w^(d+2)=X*(w^(d+1)+w^(d+2)) by
    linear_combination w^(d+1)*uA ℚ,coeff_succ_X_mul,map_add,pQ d n,pQ (d+1) n]
   cases n<;>[cases d;skip]<;>simp[Nat.choose_succ_succ,add_comm]
private theorem wB : normSeriesQ * subst (mobiusMinus ℚ) normSeriesQ * (1 + X) = 1 := by
 let S m:=∑ j:Fin m,((m-1).choose j.1:ℚ)*normCoeff (j.1+1)
 have c:normCoeff 0=1:=by rw[normCoeff]
 let N:=normSeriesQ;let G:=subst (mobiusMinus ℚ) N
 have f r:coeff r G = if r=0 then 1 else S r:=by
  rw[coeff_subst' (rY ℚ)];rcases r with _ | m
  · rw[finsum_eq_single _ 0 fun d _=>by cases d<;>simp_all[pow_succ,mobiusMinus]]
    simp[N,normSeriesQ,c]
  · rw[jP m.succ_ne_zero,finsum_eq_sum_of_support_subset _ (s:=range (m+2)) fun d h=>
     mem_range.mpr<|by rcases d with _ | d<;>[omega;(by_contra;simp_all[pQ,
       Nat.choose_eq_zero_of_lt (by omega:m<d)])],sum_range_succ']
    simp[S,N,coeff_one,pQ,normSeriesQ,←Fin.sum_univ_eq_sum_range,mul_comm]
 suffices N*G=mk ((-1) ^ ·) by
  rw[this];ext (_ | _)<;>simp[mul_add,mul_comm _ X,coeff_one,pow_succ]
 ext (_ | m);· simp[coeff_mul,f 0,N,normSeriesQ,c]
 rw[coeff_mk,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (coeff · N*coeff · G),
  r3,sum_range_succ']
 simp only[Nat.sub_self,Nat.sub_zero,f,↓reduceIte,Nat.succ_ne_zero,N,normSeriesQ,coeff_mk,
  c,one_mul,mul_one,←Fin.sum_univ_eq_sum_range]
 rw[show(∑ p:Fin m,_)=∑ p:Fin m,normCoeff (p.1+1)*S (m-p.1) from dY rfl fun
  p _=>by rw[jP (by omega),Nat.succ_sub_succ],
  show S (m+1)=(∑ j:Fin m,(m.choose j.1:ℚ)*normCoeff (j.1+1))+normCoeff (m+1) by
   simp[S,Fin.sum_univ_castSucc]]
 linear_combination (2:ℚ)*(by rw[normCoeff]:normCoeff (m+1)=_)
/-- Formal expansion of `(u - a)^{-1}` in `X = u^{-1}`. -/
def invShiftSeries {R : Type*} [CommRing R] (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun n => match n with | 0 => 0 | m + 1 => a ^ m
private lemma cN {R : Type*} [CommRing R] (a : R) : HasSubst
 (invShiftSeries a):= .of_constantCoeff_zero' (by simp[invShiftSeries])
private lemma eZ {R : Type*} [CommRing R] (a : R) : invShiftSeries a * (1 - C a * X) = X := by
 ext (_ | _ | _)<;>simp[invShiftSeries,mul_sub,mul_left_comm _ (C a),coeff_X,pow_succ']
private lemma cW {R : Type*} [CommRing R] (a b : R) : invShiftSeries a -
 invShiftSeries b = C (a - b) * (invShiftSeries a * invShiftSeries b) :=
  have u (x:R):IsUnit (1-C x*X):=isUnit_iff_constantCoeff.mpr (by simp)
  have e:=eZ (R:=R);((u a).mul (u b)).mul_right_cancel<|by
    linear_combination (1-C b*X)*e a-(1-C a*X)*e b-C (a-b)*(X*e b+ invShiftSeries b*(1-C b*X)*e
     a)-(map_sub C a b:(_:R⟦X⟧)=_)*X^2
/-- Shifted normalizing series `f(X /)`. -/
noncomputable def normShift {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) : R⟦X⟧ :=
  PowerSeries.subst (invShiftSeries a) (PowerSeries.map (algebraMap ℚ R) normSeriesQ)
private theorem fS {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) : normShift a *
 normShift (a + 1) * (1 + invShiftSeries a) = 1 := by
 have s:=cN a;let y:=invShiftSeries a
 have u:subst y (mobiusMinus R)=invShiftSeries (a+1):=(isUnit_iff_constantCoeff.mpr
   (by simp[y,invShiftSeries]):IsUnit (1-y)).mul_left_cancel<|by
   have p:=zA (substAlgHom s) (uA R);have q:=cW (a+1) a
   simp only[map_mul,map_sub,map_one,substAlgHom_X,n0 s,qL] at p q;linear_combination p-q
 let f:=fG (algebraMap ℚ R)
 have v:f (subst (mobiusMinus ℚ) normSeriesQ)=subst (mobiusMinus R) _:=
  (map_subst (h:=algebraMap ℚ R) (rY ℚ) normSeriesQ).trans<|zA (subst · _)<|
   PowerSeries.ext fun _=>by change coeff _ (fG _ _)=_;simp[mobiusMinus]
 simpa only[f,y,map_mul,map_add,map_one,map_X,substAlgHom_X,n0 s,
  v,subst_comp_subst_apply (rY R) s,u,normShift] using
  zA (substAlgHom s<|f ·) wB
/-- Normalizing factor of the spin-`r` evaluation module. -/
noncomputable def spinNormSeries {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (a : R) : R⟦X⟧ :=
  ∏ q ∈ Finset.range r, normShift (a + (q : R))
private lemma fW {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) :
 fE (normShift a) = 1:=(tZ (by simp[invShiftSeries]) _).trans<|by
  rw[←kV,coeff_map,normSeriesQ,coeff_mk,normCoeff,map_one]
private lemma bU {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (a : R) :
 fE (spinNormSeries r a) = 1 := by
 simp[spinNormSeries,map_prod,fW]
end NormalizingSeries
section SpinRepresentations
open PowerSeries TensorProduct Finset
/-- `sl_2` Lax matrix operator on `R^{r + 1}`. -/
def spinLaxEnd (R : Type*) [CommRing R] (r : ℕ) (i j : Fin 2) : Module.End R (Fin (r + 1) → R) :=
  if i = 0 ∧ j = 0 then
    ∑ m : Fin (r + 1), ((r - m.1 : ℕ) : R) • (LinearMap.single R (fun _ => R) m ∘ₗ LinearMap.proj m)
  else if i = 1 ∧ j = 1 then
    ∑ m : Fin (r + 1), (m.1 : R) • (LinearMap.single R (fun _ => R) m ∘ₗ LinearMap.proj m)
  else if i = 0 ∧ j = 1 then ∑ m : Fin (r + 1), if 1 ≤ m.1 then (m.1 : R) • (LinearMap.single R
    (fun _ => R) ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ ∘ₗ LinearMap.proj m) else 0
  else ∑ m : Fin (r + 1), if hm : m.1 + 1 < r + 1 then ((r - m.1 : ℕ) : R) •
    (LinearMap.single R (fun _ => R) ⟨m.1 + 1, hm⟩ ∘ₗ LinearMap.proj m) else 0
/-- Normalized RTT mode operator on the spin-`r` module. -/
noncomputable def spinModeEnd (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (a : R) (i j : Fin 2)
  (n : ℕ) : (Fin (r + 1) → R) →ₗ[R] (Fin (r + 1) → R) :=
  (if i = j then PowerSeries.coeff n (spinNormSeries r a) else 0) • LinearMap.id +
    PowerSeries.coeff n (spinNormSeries r a * invShiftSeries (a + ((r - 1 : ℕ) : R))) •
    spinLaxEnd R r i j
/-- Canonical `Q`-algebra structure on a commutative `k`-algebra. -/
noncomputable abbrev ratAlgOf (k R : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R] :
    Algebra
  ℚ R := RingHom.toAlgebra ((algebraMap k R).comp (algebraMap ℚ k))
private lemma cO {R : Type*} [CommRing R] (r : ℕ) (i j : Fin 2) (m : Fin (r + 1)) : spinLaxEnd R r i
 j (Pi.single m 1) = if i = 0 ∧ j = 0 then ((r - m.1 : ℕ) : R) • Pi.single m 1 else if i = 1 ∧ j = 1
 then (m.1 : R) • Pi.single m 1 else if i = 0 ∧ j = 1 then if hm : 1 ≤ m.1 then (m.1 : R) •
 Pi.single ⟨m.1 - 1, by omega⟩ 1 else 0 else if hm : m.1 + 1 < r + 1 then ((r -
 m.1 : ℕ) : R) • Pi.single ⟨m.1 + 1, hm⟩ 1 else 0 := by
 unfold spinLaxEnd;fin_cases i<;>fin_cases j<;>simp only[pZ,p0,
  Fin.isValue,p7,p6,zR,p9,false_and,↓reduceIte,qY]<;>rw[dZ m (fun _ _ h=>by
    (first | split_ifs | skip)<;>first | rfl | simp[Pi.single_eq_of_ne h])
    (by simp)]<;>(first | split_ifs | skip)<;>
  first | rfl | simp
private lemma pR {R : Type*} [CommRing R] {n} (v : Fin n → R) : v = ∑ m, v m • Pi.single m 1 :=
  by ext;simp[zI]
private lemma bP {R : Type*} [CommRing R] (r : ℕ) (i j : Fin 2) (v : Fin (r + 1) → R) (m : Fin (r +
 1)) : spinLaxEnd R r i j v m = if i = 0 ∧ j = 0 then ((r - m.1 : ℕ) : R) * v m else if i = 1 ∧ j =
 1 then (m.1 : R) * v m else if i = 0 ∧ j = 1 then if hm : m.1 + 1 < r + 1 then ((m.1 + 1 : ℕ) : R)
 * v ⟨m.1 + 1, hm⟩ else 0 else if hm : 1 ≤ m.1 then ((r - (m.1 - 1) : ℕ) : R) * v ⟨m.1 - 1, by
 omega⟩ else 0 := by
 unfold spinLaxEnd;have:=m.2
 fin_cases i<;>fin_cases j<;>simp only[pZ,p0,Fin.isValue,p7,p6,zR,p9,false_and,↓reduceIte,qY,
  Finset.sum_apply]
 · simp[zI]
 · split_ifs with h
   · rw[dZ ⟨m.1+1,h⟩ (fun _ _ g=>by
      split_ifs<;>[(simp[zI,Fin.ext_iff] at g ⊢;omega);rfl]) (by simp)];simp
   · exact eV fun b _=>by
      have:=b.2;split_ifs<;>[(simp[zI,Fin.ext_iff];omega);rfl]
 · split_ifs with h
   · rw[dZ ⟨m.1-1,by omega⟩ (fun _ _ g=>by
      split_ifs<;>[(simp[zI,Fin.ext_iff] at g ⊢;omega);rfl]) (by simp),
      kE (by dsimp;omega)]
     simp[show(⟨m.1-1+1,_⟩:Fin _)=m from Fin.ext (by dsimp;omega)]
   · exact eV fun _ _=>by
      split_ifs<;>[(simp[zI,Fin.ext_iff];omega);rfl]
 · simp[zI]
private lemma pS {R : Type*} [CommRing R] (i j e : Fin 2) : spinLaxEnd R 1 i j (Pi.single e 1) =
 if e = j then Pi.single i 1 else 0 := by
 fin_cases i<;>fin_cases j<;>fin_cases e<;>simp[cO]
private lemma pT {R : Type*} [CommRing R] (r : ℕ) (a b : Fin 2) (v : Fin (r + 1) → R) : (∑ l,
 spinLaxEnd R r l b (spinLaxEnd R r a l v)) = ((r : R) - 1) • spinLaxEnd R r a b v + (if a = b then
 (r : R) else 0) • v := by
 ext m;have:=m.2;have s {x y} (h:y≤x) : ((x-y:ℕ):R)=x-y:=Nat.cast_sub h
 fin_cases a<;>fin_cases b<;>simp only[pZ,p0,cZ,Fin.isValue,↓reduceIte,p6,zR,p7,p9,false_and,bN,
  bJ,a9,zero_mul,add_zero,bP]<;>split_ifs
 all_goals first | omega | push_cast
 all_goals (first | rw[Fin.eta] | skip);repeat rw[s (x:=r) (by omega)]
 all_goals (first | rw[s (x:=m.1) (y:=1) (by omega)] | skip)
 all_goals (first | rw[show (⟨m.1-1+1,_⟩ : Fin _)=m from kF (by dsimp;omega)] | skip)
 all_goals (first | rw[show m.1=0 by omega] | skip)
 all_goals (first | rw[show m.1=r by omega] | skip);push_cast;ring
private lemma wC {R : Type*} [CommRing R] (r : ℕ) (a b c d : Fin 2) (v : Fin (r + 1) → R) :
 spinLaxEnd R r a b (spinLaxEnd R r c d v) + (if d = a then spinLaxEnd R r c b v else 0) =
 spinLaxEnd R r c d (spinLaxEnd R r a b v) + (if c = b then spinLaxEnd R r a d v else 0) := by
 ext m;have:=m.2;have s {x y} (h:y≤x):((x-y:ℕ):R)=x-y:=Nat.cast_sub h
 have p i:=zB (pT r i i v) m;have x:=p 0;have y:=p 1
 have z:m.1≤r:=by omega
 simp only[cZ,Fin.isValue,↓reduceIte,bN,bJ,a9,bP r 0 0,bP r 1 1,p7,zR,s z] at x y
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases d<;>simp only[pZ,
  p0,Fin.isValue,↓reduceIte,p6,zR,bN,Pi.zero_apply,add_zero]
 all_goals first | rfl | (
   simp only[bP r 0 0,bP r 1 1,Fin.isValue,p7,zR,↓reduceIte,s z]
   first | linear_combination y-x | linear_combination x-y) |
   (simp only[bP,Fin.isValue,p7,p6,zR,p9,false_and,↓reduceIte];first | split_ifs | skip)
 all_goals repeat (first | rw[s (x:=r) (by omega)] | rw[s (x:=m.1) (y:=1) (by omega)])
 all_goals (push_cast;ring)
private lemma gN (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (a : R) (i j : Fin 2)
 : spinModeEnd R r a i j 0 = if i = j then .id else 0 := by
 split_ifs with h<;>
  simp[spinModeEnd,h,coeff_zero_eq_constantCoeff,bU,invShiftSeries]
private lemma jY (R : Type*) [CommRing R] [Algebra ℚ R] (a : R) (i j : Fin 2) (n :
 ℕ) : spinModeEnd R 0 a i j n = if n = 0 ∧ i = j then .id else 0 := by
 rw[spinModeEnd,show spinLaxEnd R 0 i j=0 from zC fun _=>funext fun m=>by
  fin_cases m;simp[bP],show spinNormSeries 0 a=1 from rfl]
 split_ifs<;>simp_all[coeff_one]
private lemma cH {R : Type*} [CommRing R] [Algebra ℚ R] (r₁ r₂ : ℕ) (a₁ a₂ :
  R) (i j : Fin 2) (n : ℕ) (v₁ : Fin (r₁ + 1) → R) (v₂ : Fin (r₂ + 1) → R) : (∑ l, ∑ s ∈ range (n +
  1), spinModeEnd R r₁ a₁ i l s v₁ ⊗ₜ[R] spinModeEnd R r₂ a₂ l j (n - s) v₂) =
  let H := spinNormSeries r₁ a₁ * spinNormSeries r₂ a₂
  let y₁ := invShiftSeries (a₁ + ((r₁ - 1 : ℕ) : R))
  let y₂ := invShiftSeries (a₂ + ((r₂ - 1 : ℕ) : R))
  (if i = j then coeff n H else 0) • (v₁ ⊗ₜ[R] v₂) +
    coeff n (H * y₁) • (spinLaxEnd R r₁ i j v₁ ⊗ₜ[R] v₂) +
    coeff n (H * y₂) • (v₁ ⊗ₜ[R] spinLaxEnd R r₂ i j v₂) +
 coeff n (H * (y₁ * y₂)) • ∑ l, spinLaxEnd R r₁ i l v₁ ⊗ₜ[R] spinLaxEnd R r₂ l j v₂ := by
 have c (p q:R⟦X⟧):(∑ s∈range (n+1),coeff (n-s) q*coeff s p)=coeff n (p*q):=by
  simp[coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (coeff · p*coeff · q),mul_comm]
 dsimp only[spinModeEnd];set P:=spinNormSeries r₁ a₁;set Q:=spinNormSeries r₂ a₂;simp only[zK,zL,qX]
 simp only[add_tmul,tmul_add,lY,smul_tmul,kN,kS,ite_smul,zero_smul,
  ite_tmul,tmul_ite,smul_ite,smul_zero]
 simp[sum_ite_irrel,sum_add_distrib,←sum_smul,c,←smul_sum,mul_right_comm P _ Q,← mul_assoc];abel
private def iQ (R : Type*) [CommRing R] (r : ℕ) : Module.End R ((Fin 2 → R) ⊗[R] (Fin (r + 1) →
 R)):= ∑ e,∑ p,cY (.single R (fun _=>R) p ∘ₗ .proj e) (spinLaxEnd R r e p)
private lemma mE {R : Type*} [CommRing R] (r : ℕ) (e : Fin 2) (v) : iQ R r (Pi.single e 1
 ⊗ₜ[R] v) = ∑ p, Pi.single p 1 ⊗ₜ[R] spinLaxEnd R r e p v := by
 fin_cases e<;>simp[iQ,Fin.sum_univ_two]
private noncomputable def cA (R : Type*) [CommRing R] (r : ℕ) (a c : R) : ((Fin (r + 1) → R)
 ⊗[R] (Fin 2 → R)) →ₗ[R] ((Fin 2 → R) ⊗[R] (Fin (r + 1) → R)) :=
 ((1+(a+((r-1:ℕ):R)-c)-r)• .id+iQ R r)∘ₗ (cD R _ _).toLinearMap
private lemma mF {R : Type*} [CommRing R] (r : ℕ) (a c : R) (m : Fin (r + 1)) (e : Fin
  2) : cA R r a c (Pi.single m 1 ⊗ₜ[R] Pi.single e 1) =
  let d : R := a + ((r - 1 : ℕ) : R) - c
  if e = 0 then (1 + d - m.1) • (Pi.single 0 1 ⊗ₜ[R] Pi.single m 1) +
    if hm : 1 ≤ m.1 then (m.1 : R) • (Pi.single 1 1 ⊗ₜ[R] Pi.single ⟨m.1 - 1, by omega⟩ 1) else 0
  else (if hm : m.1 + 1 < r + 1 then
    ((r - m.1 : ℕ) : R) • (Pi.single 0 1 ⊗ₜ[R] Pi.single ⟨m.1 + 1, hm⟩ 1) else 0) +
 (1 + d - r + m.1) • (Pi.single 1 1 ⊗ₜ[R] Pi.single m 1) := by
 fin_cases e<;>simp[cA,mE,Fin.sum_univ_two,cO,Nat.cast_sub
  (Nat.lt_succ_iff.mp m.2)]<;>split_ifs<;>simp[tmul_smul]<;>module
private theorem jQ {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (a c : R) (i j : Fin 2) (n : ℕ) (v
 : Fin (r + 1) → R) (w : Fin 2 → R) : cA R r a c (∑ l, ∑ s ∈ range (n + 1), spinModeEnd R r a i l s
 v ⊗ₜ[R] spinModeEnd R 1 c l j (n - s) w) = ∑ l, ∑ s ∈ range (n + 1), (cY (spinModeEnd R 1 c i l s)
 (spinModeEnd R r a l j (n - s))) (cA R r a c (v ⊗ₜ[R] w)) := by
 let L:=spinLaxEnd R r;let K:=spinLaxEnd R 1;let T:=iQ R r
 let s (p:Fin 2) : Fin 2→R:=Pi.single p 1;set b:R:=a+((r-1:ℕ):R)
 set d:=b-c;set α:=1+d-r;set H:=spinNormSeries r a*spinNormSeries 1 c
 set D:=invShiftSeries b;set G:=invShiftSeries c
 have A : α+((r:R)-1)=d:=by ring
 have J:c+((1-1:ℕ):R)=c:=by simp
 let M (f:Module.End R (Fin 2→R)) (g:Module.End R (Fin (r+1)→R)):=cY f g
 have E:(∑ l,∑ t∈range (n+1),M (spinModeEnd R 1 c i l t) (spinModeEnd R r a l j (n-t)))
  =(if i=j then coeff n H else 0)• .id+coeff n (H*G)•M (K i j) .id+
  coeff n (H*D)•M .id (L i j)+coeff n (H*(D*G))•∑ l,M (K i l) (L l j):=ext' fun x y=>by
   simpa only[M,qY,zK,zL,qX,map_tmul,J,mul_comm (spinNormSeries 1 c),
    mul_comm (invShiftSeries c)] using cH 1 r c a i j n x y
 dsimp only[M] at E;simp_rw[←qY,E,cH,J];rw[pR w];simp only[map_sum,map_smul,tmul_sum,lY,smul_sum]
 conv_lhs=>arg 2;arg 2;rw[lT]
 simp only[←dV,map_sum];refine dY rfl fun e _=>?_
 simp only[smul_comm _ (w e),←smul_sum,←kN,map_smul];refine zA (w e• ·) ?_
 let u:=T (s e⊗ₜv);let o:=M (K i j) .id u;let z:=T (K i j (s e)⊗ₜv)
 let δ:=(if e=j then(r:R) else 0)•(s i⊗ₜ[R]v)
 have B:T (s e⊗ₜL i j v)=M .id (L i j) u+o-z:=eq_sub_of_add_eq<|by
  simpa[-Fin.sum_univ_two,M,o,z,u,T,K,L,s,mE,pS,ite_tmul,tmul_ite,apply_ite
   (iQ R r),tmul_add,sum_add_distrib,sum_ite_irrel,show(j=e)=(e=j) from propext eq_comm] using
   dY (s₁:=univ) rfl fun p _=>zA (s p⊗ₜ[R] ·) (wC r e p i j v)
 have P:(∑ l,(α•(K l j (s e)⊗ₜL i l v)+T (K l j (s e)⊗ₜL i l v)))=d•z+δ:=by
  by_cases h:e=j<;>simp only[δ,z,T,K,L,s,pS,h,↓reduceIte,rP,smul_zero,
   zero_smul,map_zero,add_zero,sum_const_zero,mE,dV,smul_sum]
  rw[lT];simp_rw[←tmul_sum,pT,tmul_add,dV,lY,←kG,← dV,←add_smul,A]
  simp[-Fin.sum_univ_two,sum_add_distrib,ite_smul]
 have Q:(∑ l,M (K i l) (L l j) u)=d•o+δ - α•∑ l,K i l (s e)⊗ₜL l j v:=eq_sub_of_add_eq'<|by
   simp[-Fin.sum_univ_two,M,δ,o,u,T,K,L,s,mE,pS,ite_tmul,tmul_ite,←
    tmul_sum,pT,tmul_add,tmul_smul,←add_assoc,←add_smul,A]
 have F x y:cA R r a c (x⊗ₜy)=α•(y⊗ₜx)+iQ R r (y⊗ₜx):=rfl
 dsimp only[M,δ,s,u,o,z,T,L,K,H,D,G,b] at B P Q ⊢
 simp only[map_add,map_smul,map_sum,zK,zL,qX,qY,F,map_tmul]
 rw[B,P,Q,show coeff n (H*D)=coeff n (H*G)+d*coeff n (H*(D*G)) by
  rw[show H*D=H*G+C d*(H*(D*G)) by
   linear_combination H*cW b c,map_add,fF]];module
end SpinRepresentations
section FusionEquivAndSES
open Finset TensorProduct
private noncomputable def jD (R : Type*) [CommRing R] (r : ℕ) (a c : R) (hu₁ : IsUnit (1 +
 (a + ((r - 1 : ℕ) : R) - c))) (hu₂ : IsUnit ((a + ((r - 1 : ℕ) : R) - c) - r)) : ((Fin 2 → R) ⊗[R]
 (Fin (r + 1) → R)) →ₗ[R] ((Fin (r + 1) → R) ⊗[R] (Fin 2 → R)) :=
 (hu₁.unit.inv*hu₂.unit.inv)•((cD R _ _).toLinearMap∘ₗ ((a+((r-1:ℕ):R)-c)• .id-iQ R r))
private lemma uB {R : Type*} [CommRing R] (r : ℕ) {d : R} (u₁ : IsUnit (1 + d)) (u₂ : IsUnit (d
 - r)) (z) : let s : R:=u₁.unit.inv*u₂.unit.inv;let α:=1+d-r;let T:=iQ R r
  s•(α•(d•z-T z)+(d•T z-T (T z)))=z∧ s•(d•(α•z+T z)-(α•T z+T (T z)))=z:=by
 let T:=iQ R r;have t:T (T z)=((r:R)-1)•T z+(r:R)•z:=
  zD (f:=T∘ₗT) (g:=((r:R)-1)•T+(r:R)• .id) (ext' fun w v=>by
    rw[pR w];simp only[sum_tmul,smul_tmul,lY,map_sum,map_smul,lW,zK,zL,qX,T,
     mE];refine dY rfl fun e _=>zA (w e• ·) ?_;rw[lT]
    simp_rw[←tmul_sum,pT]
    fin_cases e<;>simp[tmul_add,sum_add_distrib,tmul_smul,←smul_sum]) z
 have h:(u₁.unit.inv*u₂.unit.inv)•(d*(1+d-r)-r)•z=z:=by
  rw[kS,show(u₁.unit.inv:R)*u₂.unit.inv*(d*(1+d-r)-r)=u₁.unit.inv*(1+
    d)*(u₂.unit.inv*(d-r)) by ring,show(u₁.unit.inv:R)*(1+d)=1
    from u₁.unit.inv_val,show(u₂.unit.inv:R)*(d-r)=1 from u₂.unit.inv_val,mul_one,one_smul]
 dsimp only[T] at t
 exact⟨(zA _ (by rw[t];module)).trans h,(zA _ (by rw[t];module)).trans h⟩
private noncomputable def qH (R : Type*) [CommRing R] (r : ℕ) (a c : R) (hu₁ : IsUnit (1 + (a + ((r
 - 1 : ℕ) : R) - c))) (hu₂ : IsUnit ((a + ((r - 1 : ℕ) : R) - c) - r)) : ((Fin (r + 1) → R) ⊗[R]
 (Fin 2 → R)) ≃ₗ[R] ((Fin 2 → R) ⊗[R] (Fin (r + 1) → R)) :=
  .ofLinearMap (cA R r a c) (jD R r a c hu₁ hu₂)
    (zC fun z=>by simpa[cA,jD] using (uB r hu₁ hu₂ z).1)
    (zC fun z=>by
     simpa[cA,jD,←map_sub,←map_smul] using zA (cD R _ _) (uB r hu₁ hu₂ (cD R _ _ z)).2)
private noncomputable abbrev eS (R : Type*) [CommRing R] (a b : R) : ((Fin 2 → R) ⊗[R] (Fin 2 →
 R)) →ₗ[R] ((Fin 2 → R) ⊗[R] (Fin 2 → R)):=cA R 1 a b
private lemma eB {R : Type*} [CommRing R] (a b : R) (v w : Fin 2 → R) : eS R a b (v
 ⊗ₜ[R] w) = v ⊗ₜ[R] w + (a - b) • (w ⊗ₜ[R] v) := by
 have c:iQ R 1=(cD R _ _).toLinearMap:=ext' fun x y=>by
  rw[pR x,pR y];simp[Fin.sum_univ_two,add_tmul,tmul_add,smul_tmul,tmul_smul,mE,pS]
 simp[eS,cA,c,add_comm]
private theorem pU {R : Type*} [CommRing R] (a b : R) : (eS R b a).comp (eS R a
 b) = (1 - (a - b) ^ 2) • .id:=ext' fun _ _=>by simp[eB];module
private theorem pV {R : Type*} [CommRing R] (a b c : R) (x y z : Fin 2 → R) :
  let R12 p q := (cT R _ _ _).toLinearMap.comp ((LinearMap.rTensor _
    (eS R p q)).comp (cT R _ _ _).symm.toLinearMap)
  let R23 p q := LinearMap.lTensor _ (eS R p q)
  R12 b c (R23 a c (R12 a b (x ⊗ₜ[R] (y ⊗ₜ[R] z)))) =
 R23 a b (R12 a c (R23 b c (x ⊗ₜ[R] (y ⊗ₜ[R] z)))) := by
 simp[eB,add_tmul,tmul_add,smul_tmul,tmul_smul];module
end FusionEquivAndSES
section YangianCategory
open PowerSeries Finset TensorProduct Submodule Function BialgRep
open Module (Finite finrank Dual End evalEquiv finrank_zero_iff finrank_tensorProduct)
open LinearMap (ker range mem_ker id_apply mk₂ mk₂_apply ext_ring finrank_range_of_inj
  range_eq_top ker_eq_bot)
open Fin (sum_univ_two isValue val_castSucc val_succ succ_last zero_eta mk_one ext_iff)
open Nat (strong_induction_on cast_ne_zero lt_succ_iff succ_lt_succ not_succ_le_zero cast_one
  cast_sub cast_injective add_sub_add_right le_refl le_succ)
open LinearEquiv (ofBijective)
open Finsupp (single mem_support_iff)
open List (length_cons map_nil prod_nil nil_append cons_append mem_append mem_replicate
  mem_cons_self mem_cons_of_mem map_append pairwise_append)
open Int (ofNat_le)
variable {k : Type u} [Field k]
/-- Spin-`r` module. -/
noncomputable def spinRep (k : Type u) (R : Type u) [Field k] [CharZero k]
    [CommRing R] [Algebra k R] (r : ℕ) (a : R) : BialgRep k (YangianBialg k) R :=
  let _ : Algebra ℚ R := ratAlgOf k R
  { V := Fin (r + 1) → R
    act := FreeAlgebra.lift k fun idx => spinModeEnd R r a idx.1 idx.2.1 idx.2.2.1 }
private noncomputable abbrev sM := @spinRep
/-- Fundamental module. -/
noncomputable abbrev fundRep (k : Type u) (R : Type u) [Field k] [CharZero k]
    [CommRing R] [Algebra k R] (a : R) : BialgRep k (YangianBialg k) R :=
  spinRep k R 1 a
private noncomputable abbrev sL := @fundRep
private abbrev nV:=sV
private abbrev gT (k : Type u):=Fin 2→k
private abbrev gU (k : Type u) [Field k]:=r8 k (nV k) k
private noncomputable abbrev dH [CharZero k]:=sM k k
private noncomputable abbrev dI [CharZero k]:=sL k k
private abbrev gB:=tMode k
private noncomputable abbrev eO (a : k) : k⟦X⟧:=invShiftSeries a
private noncomputable abbrev lB [CharZero k] (r : ℕ) (a : k) : k⟦X⟧:=spinNormSeries r a
private abbrev jR:=spinLaxEnd k
private abbrev bC {n : ℕ} (m : Fin n) : Fin n → k:=Pi.single m (1:k)
private abbrev eW:= @Module.Finite
private abbrev qI:= @LinearMap.sub_apply
private abbrev lK:= @LinearMap.sum_apply
private abbrev uC:= @LinearMap.injective_iff_surjective_of_finrank_eq_finrank
private abbrev lL:= @TensorProduct.map
private abbrev qJ:= @TensorProduct.assoc
private abbrev oX:= @TensorProduct.map_surjective
private abbrev nX:= @aS
private abbrev oY:= @cE
private abbrev mQ:= @bT
private abbrev mR:= @Subspace.dual_finrank_eq
private abbrev qK:= @LinearMap.finrank_range_add_finrank_ker
private abbrev jE:= @List.append_assoc
private abbrev oZ:= @List.replicate_succ
private abbrev lN:= @sum_add_distrib
private abbrev qN:= @Classical.byContradiction
private noncomputable abbrev pA:= @Classical.choice
private noncomputable abbrev mS:= @normShift
private abbrev kL:= @Finset.sum_congr
private abbrev kM:= @Function.Surjective
private abbrev nY:= @Module.finrank_pos_iff
private abbrev qQ:= @List.map_cons
private abbrev jS:= @_root_.map_sum
private abbrev mG:= @congrArg₂
private instance uE [CharZero k] (r : ℕ) (a : k) : Finite k (sM k k r a).V :=
 show eW k (Fin (r+1)→k) from inferInstance
private noncomputable instance uF : Finite k (unit k (sV k) k).V :=show eW k k from inferInstance
private noncomputable instance tH (M N : r8 k (sV k) k) [Finite k M.V] [Finite k
 N.V] : Finite k (M.tensor N).V:=show eW k (M.V ⊗[k] N.V) from inferInstance
private noncomputable instance xU (M : gU k) [eW k M.V] (W : Submodule k M.V) (hW) : eW k
 (M.subrep W hW).V:=show eW k W from inferInstance
private noncomputable instance xV (M : gU k) [eW k M.V] (W : Submodule k M.V) (hW) : eW k
 (M.quotRep W hW).V:=show eW k (M.V ⧸ W) from inferInstance
private lemma cP [CharZero k] {R : Type u} [CommRing R] [Algebra k R] (r : ℕ) (a : R)
 (i j : Fin 2) (n : ℕ) :
 let _ : Algebra ℚ R := ratAlgOf k R
 (sM k R r a).act (tMode k i j n) = spinModeEnd R r a i j n := by
 intro _
 cases n with
 | zero=>rw[gN,tMode];split_ifs;exacts[map_one _,map_zero _]
 | succ m=>
  exact @FreeAlgebra.lift_ι_apply k RTTIdx _ (End R (Fin (r+1)→R)) _ _ _ (i,j,⟨m+1,m.succ_pos⟩)
private lemma kT [CharZero k] (r : ℕ) (a : k) (i j : Fin 2) (n : ℕ) : (dH r a).act (gB i j n)
 = spinModeEnd k r a i j n :=
 (cP r a i j n).trans (zA (fun I=>@spinModeEnd k _ I r a i j n) (Subsingleton.elim _ _))
private lemma tI {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → ℕ → ℕ → α) : (∑ s ∈ range (n + 1),
 ∑ a ∈ range (s + 1), f a (s - a) (n - s)) =
 ∑ a ∈ range (n + 1), ∑ b ∈ range (n - a + 1), f a b (n - a - b) := by
 simp_rw[sum_sigma']
 refine sum_bij (fun p _=>⟨p.2,p.1-p.2⟩) (fun⟨_,_⟩ h=>?_) (fun⟨_,_⟩ h ⟨_,_⟩ g e=>?_)
  (fun⟨a,b⟩ h=>⟨⟨a+b,a⟩,?_,?_⟩) fun⟨_,_⟩ h=>zA (f _ _) ?_
 all_goals simp only[mem_sigma,mem_range,Sigma.mk.inj_iff,heq_eq_eq,lt_succ_iff,true_and] at *
 all_goals omega
private lemma pD {R : Type u} [CommRing R] [Algebra k R] (i j : Fin 2) (n : ℕ)
 (h : ¬(n = 0 ∧ i = j)) : (unit k (sV k) R).act (tMode k i j n) = 0 := by
 change Algebra.ofId k (End R R) (tT k (tMode k i j n))=0;rw[bD,jP h,map_zero]
private lemma bW {R : Type u} [CommRing R] [Algebra k R] (M N : r8 k (sV k) R) (i j : Fin 2) (n : ℕ)
 (v : M.V) (w : N.V) : (M.tensor N).act (tMode k i j n) (v ⊗ₜ[R] w) = ∑ l : Fin 2, ∑ s ∈ range (n +
 1), M.act (tMode k i l s) v ⊗ₜ[R] N.act (tMode k l j (n - s)) w := by
 change(BialgRep.endTensorAlgHom M.V N.V (pC M.act N.act (sU k (tMode k i j n)))) (v⊗ₜ[R]w)=_
 rw[eA];simp only[map_sum,Algebra.TensorProduct.map_tmul,BialgRep.endTensorAlgHom,lK];rfl
private lemma bX {R : Type u} [CommRing R] [Algebra k R] {M N : r8 k (sV k) R} (f : M.V →ₗ[R] N.V)
 (h : ∀ (i j : Fin 2) (n : ℕ), 1 ≤ n → ∀ x : M.V, f (M.act (tMode k i j n) x) = N.act (tMode k i j
 n) (f x)) : ∀ (a : sV k) (x : M.V), f (M.act a x) = N.act a (f x) :=
 let S:Subalgebra k (nV k):=⟨⟨⟨⟨{b | ∀ x,f (M.act b x)=N.act b (f x)},
  fun a b x=>by rw[map_mul,map_mul];exact(a _).trans (zA _ (b x))⟩,
  fun _=>by rw[map_one,map_one];rfl⟩,
  fun a b x=>by simp only[map_add,zK,a x,b x],fun _=>by simp⟩,
  fun c x=>by simp only[AlgHom.commutes,Module.algebraMap_end_apply,
   ←IsScalarTower.algebraMap_smul R c,map_smul]⟩
 fun a=>show a∈S from(eq_top_iff.mpr (FreeAlgebra.adjoin_range_ι k RTTIdx▸
  Algebra.adjoin_le_iff (S:=S).mpr (by
   rintro _ ⟨⟨i,j,⟨_ | m,r⟩⟩,rfl⟩;exacts[by omega,h i j (m+1) r]))).symm▸
  Algebra.mem_top
private lemma kU {R : Type u} [CommRing R] [Algebra k R] (M N : r8 k (nV k) R) (f : M.V
 →ₗ[R] N.V) (h : ∀ i j n, 1 ≤ n → f.comp (M.act (tMode k i j n)) = (N.act (tMode k i j n)).comp f) :
 ∀ a x, f (M.act a x) = N.act a (f x):=bX f fun i j n hn=>zD (h i j n hn)
private noncomputable def cX {R : Type u} [CommRing R] [Algebra k R] (M N Q : r8
 k (sV k) R) : Iso ((M.tensor N).tensor Q) (M.tensor (N.tensor Q)) :=
 let e:=(qJ R M.V N.V Q.V).toLinearMap;let t:=tMode k
 ⟨qJ R M.V N.V Q.V,kU ((M.tensor N).tensor Q) (M.tensor (N.tensor Q)) e fun i j n _=>
  ext_threefold fun(m:M.V) (p:N.V) (q:Q.V)=>by
   refine(zA e (bW (M.tensor N) Q i j n (m⊗ₜ[R]p) q)).trans (((jS e _ _).trans
    ((dY rfl fun l _=>(jS e _ _).trans
    ((dY rfl fun s _=>(zA (fun u:M.V ⊗[R] N.V=>e (u⊗ₜ[R]_))
     (bW M N i l s m p)).trans (by simp only[sum_tmul,map_sum];rfl)).trans
     lT)).trans lT)).trans (Eq.trans ?_ (bW M (N.tensor Q) i j n m (p⊗ₜ[R]q)).symm))
   exact dY rfl fun x _=>((dY rfl fun y _=>tI n fun a b c=>M.act (t i x a) m
    ⊗ₜ[R](N.act (t x y b) p⊗ₜ[R]Q.act (t y j c) q)).trans
    lT).trans (dY rfl fun a _=>((zA (fun u:N.V ⊗[R] Q.V=>M.act (t i x a) m
     ⊗ₜ[R]u) (bW N Q x j (n-a) p q)).trans ((tmul_sum _ _ _).trans (dY rfl fun _ _=>
      tmul_sum _ _ _))).symm)⟩
private noncomputable def lO {R : Type u} [CommRing R] [Algebra k R] (M : r8 k
 (sV k) R) : Iso ((unit k (sV k) R).tensor M) M :=
 let e:R ⊗[R] M.V→ₗ[R] M.V:=(TensorProduct.lid R M.V).toLinearMap;let U:=unit k (nV k) R
 ⟨TensorProduct.lid R M.V,kU (U.tensor M) M e fun i j n _=>ext' fun r m=>by
  have z l s (h:¬(s=0∧i=l)):e (U.act (gB i l s) r⊗ₜ[R]M.act (gB l j (n-s)) m)= 0:=by
   rw[pD i l s h];exact(zA e (rP ..)).trans e.map_zero
  refine(zA e (bW U M i j n r m)).trans ((jS e ..).trans ((dZ i (fun l _ _=>(jS e ..).trans
    (eV fun s _=>z l s (by tauto))) (by simp)).trans ((jS e ..).trans
   ((dZ 0 (fun s _ _=>z i s (by tauto)) (by simp)).trans ?_))))
  rw[Nat.sub_zero,show gB i i 0=1 by simp[tMode],map_one];exact((M.act _).map_smul r m).symm⟩
private noncomputable def jF {R : Type u} [CommRing R] [Algebra k R] (M : r8 k
 (sV k) R) : Iso (M.tensor (unit k (sV k) R)) M :=
 let e:M.V ⊗[R] R→ₗ[R] M.V:=(TensorProduct.rid R M.V).toLinearMap;let U:=unit k (nV k) R
 ⟨TensorProduct.rid R M.V,kU (M.tensor U) M e fun i j n _=>ext' fun m r=>by
  have z l s (h:¬(n-s=0∧l= j)):e (M.act (gB i l s) m⊗ₜ[R]U.act (gB l j (n-s)) r)=0:=by
   rw[pD l j _ h];exact(zA e (q0 ..)).trans e.map_zero
  refine(zA e (bW M U i j n m r)).trans ((jS e ..).trans ((dZ j (fun l _ _=>(jS e ..).trans
    (eV fun s _=>z l s (by tauto))) (by simp)).trans ((jS e ..).trans
   ((dZ n (fun s h _=>z j s (by rw[mem_range] at h;omega)) (by simp)).trans ?_))))
  rw[Nat.sub_self,show gB j j 0=1 by simp[tMode],map_one]
  exact(rid_tmul (R:=R) _ r).trans ((M.act _).map_smul (r:R) m).symm⟩
private noncomputable def bV {R : Type u} [CommRing R] [Algebra k R] {J : Type*} (F : J → r8 k
 (sV k) R) : ∀ u v : List J, Iso (sC F (u ++ v)) ((sC F u).tensor (sC F v))
 | [], _ => (lO _).symm
 | a :: u, v => ((Iso.refl (F a)).tensor (bV F u v)).trans (cX (F a) _ _).symm
private noncomputable def jT {M N Q : gU k} (g : N.Hom Q) (f : M.Hom N) : M.Hom Q :=
 ⟨g.1.comp f.1,fun b x=>by simp[f.2,g.2]⟩
private noncomputable def iV {M N : gU k} (e : M.Iso N) : M.Hom N:=⟨e.1.toLinearMap,e.2⟩
private noncomputable def nZ {A B C D : gU k} (f : A.Hom B) (g : C.Hom D) : (A.tensor C).Hom
 (B.tensor D) :=
 ⟨lL f.1 g.1,kU (A.tensor C) (B.tensor D) (lL f.1 g.1) fun i j n _=>ext' fun x y=>by
   change lL f.1 g.1 ((A.tensor C).act _ (x⊗ₜ[k]y))=(B.tensor D).act _ (f.1 x⊗ₜ[k]g.1 y)
   simp only[bW,map_sum,map_tmul,f.2,g.2]⟩
private noncomputable abbrev aM (M : r8 k (sV k) k) : r8 k (sV k) k where
  V:=pF k M.V
  act:=FreeAlgebra.lift k fun q=>
    Module.Dual.transpose (R:=k) (M.act (FreeAlgebra.ι k (q.2.1,q.1,q.2.2)))
private lemma iJ (M : r8 k (sV k) k) (i j : Fin 2) (n : ℕ) (f : Dual
 k M.V) (x : M.V) : ((aM M).act (tMode k i j n) f) x = f (M.act (tMode k j i n) x) := by
 cases n with
 | zero=>by_cases h:i=j<;>simp[tMode,h,eq_comm]
 | succ m=>exact zD (zD (@FreeAlgebra.lift_ι_apply k RTTIdx _
   (End k (Dual k M.V)) _ _ _ ((i,j,⟨m+1,m.succ_pos⟩):RTTIdx)) f) x
private noncomputable def sN {M N : gU k} (f : M.Hom N) : (aM N).Hom (aM M):=⟨Dual.transpose f.1,
 bX (M:=aM N) (N:=aM M) _ fun i j n _ a=>zC fun x=>(iJ N i j n a (f.1
 x)).trans ((zA a (f.2 _ x).symm).trans (iJ M i j n (f.1.dualMap a) x).symm)⟩
private noncomputable abbrev lC {M N : r8 k (sV k) k} (e : Iso M N) : Iso (aM N)
 (aM M):=⟨e.toLinearEquiv.dualMap,fun a φ=>zC fun x=>zD ((sN (iV e)).2 a φ) x⟩
private noncomputable abbrev mH (M N : r8 k (sV k) k) [Finite k M.V] [Finite k N.V]
 : Iso ((aM N).tensor (aM M)) (aM (M.tensor N)) :=
  let eqv:=(dualDistribEquiv k N.V M.V).trans (cD k M.V N.V).dualMap
  ⟨eqv,kU ((aM N).tensor (aM M)) (aM (M.tensor N)) eqv.toLinearMap fun i j n _=>
    ext' fun g f=>ext' fun m p=>by
     let F0:(M.V⊗[k]N.V)→ₗ[k]k:=eqv (g⊗ₜ[k]f)
     refine(zD (zA eqv (bW (aM N) (aM M) i j n g f)) (m⊗ₜ[k]p)).trans ((?_:_=F0 ((M.tensor N).act
      (gB j i n) (m⊗ₜ[k]p))).trans (iJ (M.tensor N) i j n F0 (m⊗ₜ[k]p)).symm)
     rw[bW,jS F0,jS eqv,lK];refine dY rfl fun l _=>?_
     rw[jS F0,jS eqv,lK,←sum_range_reflect]
     exact dY rfl fun s h=>by
      change(aM N).act _ g p*(aM M).act _ f m=g _*f _
      rw[r6,Nat.sub_sub_self (lt_succ_iff.mp (mem_range.mp h)),iJ N,iJ M]⟩
private def jU (K M Q : gU k) : Prop:= ∃ (b:K.Hom M) (a:M.Hom Q),jG b.1∧kM a.1
 ∧a.1.comp b.1=0∧finrank k M.V=finrank k K.V+finrank k Q.V
private lemma oU {M Q : gU k} (π : M.Hom Q) : uD M (ker π.1) :=
 fun a _ b=>by change π.1 _=0;rw[π.2,b,map_zero]
private noncomputable def wD {M Q : gU k} (π : M.Hom Q) (hπ : kM π.1) : (M.quotRep (ker π.1)
 (oU π)).Iso Q:=⟨π.1.quotKerEquivOfSurjective hπ,fun a z=>Quotient.inductionOn' z (π.2 a)⟩
private lemma tJ {K M Q : gU k} [eW k K.V] [eW k M.V] [eW k Q.V] (h : jU K M Q) (S :
 gU k) (g : S.IsSimple) : M.jhMult S = K.jhMult S + Q.jhMult S := by
 rcases h with⟨e,d,c,b,f,l⟩
 have i:=qK d.1;rw[range_eq_top.mpr b,finrank_top] at i
 have j:K.Iso (M.subrep _ (oU d)):=⟨(LinearEquiv.ofInjective e.1 c).trans (.ofEq _ _
  (eq_of_le_of_finrank_eq (by rintro _ ⟨x,rfl⟩;exact zD f x)
   ((finrank_range_of_inj c).trans (by omega)))),fun a x=>zH (e.2 a x)⟩
 rw[nX M S _ (oU d) g,mQ j.symm (.refl S),mQ (wD d b) (.refl S)]
private lemma vK {K M Q : gU k} [eW k K.V] [eW k M.V] [eW k Q.V] (h : jU K M Q) : jU
 (aM Q) (aM M) (aM K) :=
 let⟨g,i,b,a,m,n⟩:=h;let⟨r,l⟩:=g.1.exists_leftInverse_of_injective (ker_eq_bot.mpr b)
 ⟨sN i,sN g,fun _ _ e=>zC fun y=>let⟨x,j⟩:=a y;j▸zD e x,fun d=>⟨d.comp r,
  zC fun c=>zA d (zD l c)⟩,zC fun f=>zC fun c=>(zA f (zD m c)).trans f.map_zero,by
   change finrank k (Dual k M.V)=finrank k (Dual k Q.V)+finrank k (Dual k K.V)
   simp only[mR];omega⟩
private lemma uG {M : gU k} [eW k M.V] (W : Submodule k M.V) (q : uD M W) : jU
 (M.subrep W q) M (M.quotRep W q) :=
 ⟨⟨W.subtype,fun _ _=>rfl⟩,⟨W.mkQ,fun _ _=>rfl⟩,Subtype.val_injective,W.mkQ_surjective,
 zC fun x=>(Quotient.mk_eq_zero W).mpr x.2,
 (add_comm (finrank k (M.V⧸W)) (finrank k W)▸W.finrank_quotient_add_finrank).symm⟩
private lemma vL {M N : gU k} (f : M.Hom N) {U} (hU : uD M U) :
 uD N (U.map f.1):=by rintro b _ ⟨x,a,rfl⟩;exact⟨_,hU b a,f.2 b x⟩
private lemma jZ (M S : r8 k (sV k) k)
 [Finite k M.V] [Finite k S.V] (z : S.IsSimple) : (aM M).jhMult (aM S) = M.jhMult S := by
 have h {T:gU k} [eW k T.V] (g:T.IsSimple):(aM T).IsSimple:=
  ⟨nY.mp (mR (K:=k) (V:=T.V)▸nY.mpr g.1),fun U r=>by
   let a:T.V→ₗ[k]Dual k U:= .mk₂ k (fun x f=>f.1 x) (fun _ _ f=>f.1.map_add ..) (fun _ _
    f=>f.1.map_smul ..) (fun _ _ _=>rfl) fun _ _ _=>rfl
   let S':=(aM T).subrep U r
   refine(g.2 _ (oU (M:=T) (Q:=aM S') ⟨a,kU T (aM S') a fun i j n _=>zC
    fun x=>zC fun f=>(iJ T j i n f.1 x).symm.trans (iJ S' i j n (a x) f).symm⟩)).symm.imp
    (fun(ht:ker a=⊤)=>eq_bot_iff.mpr fun f p=>zC fun x=>zD (ht▸trivial:x∈ker a)
     ⟨f,p⟩) fun q=>eq_of_le_of_finrank_eq le_top ?_
   have s:=qK a;have:=(finrank_le (range a)).trans_eq mR
   have:finrank k U≤finrank k T.V:=(finrank_le U).trans_eq mR
   rw[show ker a=⊥ from q,finrank_bot,add_zero] at s;rw[finrank_top]
   change finrank k U=finrank k (Dual k T.V);rw[mR];omega⟩
 have l (T:gU k) [eW k T.V]:T.Iso (aM (aM T)):=⟨evalEquiv k T.V,bX (M:=T)
  (N:=aM (aM T)) _ fun i j n _ x=>zC fun f=>((iJ (aM T) i j n (evalEquiv
   k T.V x) f).trans (iJ T j i n f x)).symm⟩
 suffices ∀ d (N:gU k) [eW k N.V],finrank k N.V=d→(aM N).jhMult (aM S)=N.jhMult S from this _ M rfl
 intro d;refine strong_induction_on d fun d m N _ b=>?_
 rcases Nat.eq_zero_or_pos d with rfl | o
 · have:=finrank_zero_iff.mp b
   have:Subsingleton (aM N).V:=finrank_zero_iff.mp (mR.trans b)
   simp[bI]
 · have:=nY.mp (b▸o);obtain⟨W,c,hWs⟩:=eX N
   have:0<finrank k W:=(nY (R:=k)).mpr hWs.1;have:=W.finrank_quotient_add_finrank
   rw[tJ (uG W c) S z,tJ (vK (uG W c)) _ (h z),
    m _ (show finrank k (N.V⧸W)<d by omega) (N.quotRep W c) rfl,add_comm,
    oY hWs,oY (h hWs)]
   congr 1;classical exact if_congr ⟨fun⟨e⟩=>⟨(l _).trans ((lC e.symm).trans (l
    S).symm)⟩,fun⟨e⟩=>⟨lC e.symm⟩⟩ rfl rfl
private lemma uH {K M Q q z Q' : gU k} [eW k K.V] [eW k M.V] [eW k Q.V]
 (h : jU K M Q) (a : q.Iso K) (eM : M.Iso z) (eQ : Q.Iso Q') : jU q z Q' := by
 rcases h with⟨e,d,c,b,g,f⟩
 refine⟨jT (iV eM) (jT e (iV a)),jT (iV eQ) (jT d (iV eM.symm)),
  eM.1.injective.comp (c.comp a.1.injective),
  eQ.1.surjective.comp (b.comp eM.1.symm.surjective),zC fun x=>?_,
  by rw[←eM.1.finrank_eq,a.1.finrank_eq,←eQ.1.finrank_eq,f]⟩
 change eQ.1 (d.1 (eM.1.symm (eM.1 (e.1 (a.1 x)))))=0
 rw[eM.1.symm_apply_apply,show d.1 _=0 from zD g _,map_zero]
private lemma vH {K M Q : gU k} [eW k K.V] [eW k M.V] [eW k Q.V] (h : jU K M Q) (P : gU k) [eW k
 P.V] : jU (P.tensor K) (P.tensor M) (P.tensor Q) ∧ jU (K.tensor P) (M.tensor P) (Q.tensor P) := by
 rcases h with⟨d,e,c,a,j,i⟩
 obtain⟨r,g⟩:=d.1.exists_leftInverse_of_injective (ker_eq_bot.mpr c)
 let b:P.Hom P:=⟨.id,fun _ _=>rfl⟩;have f:kM b.1:=fun x=>⟨x,rfl⟩
 exact⟨⟨nZ b d,nZ b e,LeftInverse.injective (zD (ext' fun x y=>zA (x⊗ₜ[k] ·) (zD g
  y):lL .id r∘ₗ_= .id)),oX f a,ext' fun x y=>(zA (x⊗ₜ[k] ·) (zD j y)).trans (q0 _ x),
  show finrank k (P.V⊗[k]M.V)=finrank k (P.V⊗[k]K.V)+finrank k (P.V⊗[k]Q.V) by
   simp[i,mul_add]⟩,
  ⟨nZ d b,nZ e b,LeftInverse.injective (zD (ext' fun x y=>zA (· ⊗ₜ[k]y) (zD g x) :
   lL r .id∘ₗ_= .id)),oX a f,ext' fun x y=>(zA (· ⊗ₜ[k]y) (zD j x)).trans (rP _ y),
   show finrank k (M.V⊗[k]P.V)=finrank k (K.V⊗[k]P.V)+finrank k (Q.V⊗[k]P.V) by
    simp[i,add_mul]⟩⟩
private lemma uI {S T : gU k} (hT : T.IsSimple) (h : T.jhMult S ≠ 0) : Nonempty (S.Iso T) :=
 ⟨(pA (show Nonempty (T.Iso S) from qN fun c=>h (by rw[oY hT,jP c]))).symm⟩
private lemma dJ {M N S : r8 k (sV k) k} [Finite k M.V]
 (f : Hom M N) (hf : Surjective f.toLinearMap) (hS : S.IsSimple) : N.jhMult S ≤ M.jhMult S := by
 rw[nX M S _ (oU f) hS,mQ (wD f hf) (.refl S)];omega
private lemma oB (f g : k⟦X⟧) (n : ℕ) :
 coeff n (f * g) = ∑ s ∈ range (n + 1), coeff s f * coeff (n - s) g := by
 rw[coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ fun a b=>coeff a f*coeff b g]
private noncomputable def mI {V : Type u} [AddCommGroup V] [Module k V] (g : k⟦X⟧) (T : ℕ → End k
 V) (n : ℕ) : End k V:= ∑ s∈range (n+1),coeff s g•T (n-s)
private lemma vM {V : Type u} [AddCommGroup V] [Module k V] (f g : k⟦X⟧)
 (T : ℕ → End k V) (n : ℕ) : mI f (mI g T) n = mI (f * g) T n := by
 simp only[mI,oB,smul_sum,sum_smul,kS];exact(tI n fun a b c=>(coeff a f*coeff b g)•T c).symm
private lemma uJ {V : Type u} [AddCommGroup V] [Module k V] (T : ℕ → End k V) (n : ℕ) :
 mI 1 T n = T n:=by simp[mI,coeff_one]
private lemma vN {U W : Type u} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] (f g :
 k⟦X⟧) (A : ℕ → U) (B : ℕ → W) (n : ℕ) : (∑ s ∈ range (n + 1), coeff s (f * g) • ∑ q ∈ range (n - s
 + 1), A q ⊗ₜ[k] B (n - s - q)) = ∑ m ∈ range (n + 1), (∑ a ∈ range (m + 1), coeff a f • A (m - a))
 ⊗ₜ[k] (∑ b ∈ range (n - m + 1), coeff b g • B (n - m - b)) := by
 let F a q b r:U⊗[k]W:=(coeff a f•A q)⊗ₜ[k](coeff b g•B r)
 simp only[oB,smul_sum,sum_smul,sum_tmul,tmul_sum,lX,show ∀ (c d:k) (u:U) (w :
  W),((c*d)•u)⊗ₜ[k]w=(c•u)⊗ₜ[k](d•w) from fun _ _ _ _=>by rw[mul_comm,mul_smul,smul_tmul]]
 rw[kL rfl fun _ _=>lT,tI n fun a b c=>∑ q∈range (c+1),F a q b (c-q)];symm
 rw[kL rfl fun _ _=>lT,tI n fun a q c=>∑ b∈range (c+1),F a q b (c-b)]
 exact kL rfl fun a _=>((tI (n-a) (F a)).symm.trans (kL rfl fun s _=>(sum_range_reflect
  _ (s+1)).symm.trans (kL rfl fun b h=>mG (F a · · _)
   (by omega) (by rw[mem_range] at h;omega)))).trans (tI (n-a) fun b q r=>F a q b r)
variable [CharZero k]
private noncomputable def jK {R : Type u} [CommRing R] [Algebra k R] (a : R) : Iso (sM k R 0 a)
 (unit k (sV k) R) :=⟨.funUnique (Fin 1) R R,bX (M:=sM k R 0 a) (N:=unit k (nV k) R)
  (LinearEquiv.funUnique (Fin 1) R R).toLinearMap fun i j n _ _=>by
   let _:Algebra ℚ R:=ratAlgOf k R
   rw[cP,jY,pD i j n (by omega),jP (by omega)];rfl⟩
private noncomputable def pE {R : Type u} [CommRing R] [Algebra k R] (r : ℕ) (a c : R) : Hom
 ((sM k R r a).tensor (sL k R c)) ((sL k R c).tensor (sM k R r a)) :=
 ⟨cA R r a c,kU ((sM k R r a).tensor (sL k R c))
  ((sL k R c).tensor (sM k R r a)) (cA R r a c) fun i j n _=>ext' fun v w=>by
   let _:Algebra ℚ R:=ratAlgOf k R
   refine(zA (cA R r a c) ((bW (sM k R r a) (sL k R c) i j n v w).trans
    (by simp_rw[cP];rfl))).trans ((jQ r a c i j n v w).trans ?_)
   simp_rw[←lK];refine zD (ext' fun p q=>?_) _;simp only[lK,map_tmul];symm
   exact(bW (sL k R c) (sM k R r a) i j n p q).trans (by simp_rw[cP];rfl)⟩
private noncomputable def tM {R : Type u} [CommRing R] [Algebra k R] (r : ℕ) (a c : R) (u :
 IsUnit (1 + (a + ((r - 1 : ℕ) : R) - c))) (v : IsUnit ((a + ((r - 1 : ℕ) : R) - c) - (r : R))) :
 Iso ((sM k R r a).tensor (sL k R c)) ((sL k R c).tensor (sM k R r a)) :=
 ⟨qH R r a c u v,(pE r a c).2⟩
private lemma wL {R S : Type u} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →+*
 S) (r : ℕ) (a : R) (i j : Fin 2) (n : ℕ) (v : Fin (r + 1) → R) (m : Fin (r + 1)) :
 φ (spinModeEnd R r a i j n v m) = spinModeEnd S r (φ a) i j n (fun q => φ (v q)) m := by
 have z:∀ c,fG φ (invShiftSeries c)=invShiftSeries (φ c):=fun c=>
  PowerSeries.ext fun | 0=>by simp[invShiftSeries] | _+1=>by simp[invShiftSeries]
 have hn:∀ c,fG φ (normShift c)=normShift (φ c):=fun c=>(map_subst (cN c) (h:=φ) _).trans (by
   change subst (fG φ _) _=_;rw[z];congr 1;ext
   simp[RingHom.map_rat_algebraMap])
 have cf:∀ g:R⟦X⟧,φ (coeff n g)=coeff n (fG φ g):=fun _=>(coeff_map φ n _).symm
 simp only[spinModeEnd,zK,zL,qX,bN,bJ,a9,map_mul,apply_ite φ,map_zero,cf,
  map_mul (PowerSeries.map φ),
  show PowerSeries.map φ (spinNormSeries r a)=spinNormSeries r (φ a) by simp[spinNormSeries,hn],
  z,map_add φ,map_natCast,bP];split_ifs<;>simp
private noncomputable def jV (r : ℕ) (a : k⟦X⟧) :
 Iso (sM k k⟦X⟧ r a).specializeZero (sM k k r (fE a)) := by
 let ev:(sM k k⟦X⟧ r a).V→ₗ[k](Fin (r+1)→k):=aY k (Fin (r+1))
 have hk:LinearMap.ker ev=(sM k k⟦X⟧ r a).maxIdealSub:=Submodule.ext fun v=>⟨fun h=>by
   choose g hg using fun m=>X_dvd_iff.mpr (zB h m)
   exact⟨g,funext fun m=>(hg m).symm⟩,fun⟨w,h⟩=>funext fun m=>X_dvd_iff.mp ⟨w m,(zB h m).symm⟩⟩
 let eqv:=(quotEquivOfEq _ _ hk).symm.trans (ev.quotKerEquivOfSurjective fun u=>
   ⟨fun m=>C (u m),funext fun m=>constantCoeff_C (u m)⟩)
 refine⟨eqv,bX (M:=(sM k k⟦X⟧ r a).specializeZero) (N:=dH r (fE a)) eqv.toLinearMap fun i j n _ z=>
   Quotient.inductionOn' z fun v=>?_⟩
 let _:Algebra ℚ k⟦X⟧:=ratAlgOf k k⟦X⟧
 change ev ((sM k k⟦X⟧ r a).act _ v)=(dH r (fE a)).act _ (ev v)
 rw[cP,kT];exact funext (wL fE r a i j n v)
private noncomputable def fB (r : ℕ) (a : k⟦X⟧) : Iso (sM k k⟦X⟧ r a).toLaurent (sM k k⸨X⸩
 r (aF k a)):=let P:=k⟦X⟧;let L:=k⸨X⸩;let V:=Fin (r+1)→P;let W:=Fin (r+1)→L
  let e (m:Fin (r+1)) : V:=Pi.single m 1
  let g (s:L) : V→ₗ[P] W:= .mk ⟨fun v m=>s*aF k (v m),fun x y=>funext fun m=>
   (zA (s* ·) (map_add _ (x m) (y m))).trans (kI ..)⟩
   fun c v=>funext fun m=>by change s*aF k (c*v m)=aF k c*_;rw[map_mul];ring
  let f:=AlgebraTensorModule.lift (R:=P) (A:=L) (M:=L) (N:=V) (P:=W) (.mk ⟨g,fun _ _=>
   zC fun _=>funext fun _=>kH ..⟩ fun _ _=>zC fun _=>funext fun _=>aJ ..)
  ⟨.ofLinearMap f (.mk ⟨fun w=> ∑ m,w m⊗ₜ[P]e m,fun x y=>(dY rfl fun m _=>add_tmul
   (x m) (y m) _).trans lN⟩
   fun c x=>show (∑ m,(c*x m)⊗ₜ[P]e m:L ⊗[P] V)=c• ∑ m,x m⊗ₜ[P]e m by
    rw[smul_sum];exact dY rfl fun _ _=>rfl)
   (zC fun w:W=>funext fun m=>(zB (jS f (fun q=>w q⊗ₜ[P]e q) univ)
    m).trans ((Finset.sum_apply m univ _).trans (by simp[f,g,e,zI];rfl)))
   (AlgebraTensorModule.curry_injective (R:=P) (A:=L) (M:=L) (N:=V) (P:=L ⊗[P] V) (zC
    fun s=>zC fun v=>show (∑ m,(s*aF k (v m))⊗ₜ[P]e m)=s⊗ₜ[P]v from (dY
     rfl fun m _=>(zA (· ⊗ₜ[P]e m) ((mul_comm s _).trans (fX (v m)
      s).symm)).trans (smul_tmul (v m) s _)).trans
     ((tmul_sum s _ _).symm.trans (zA (s⊗ₜ[P] ·) (funext fun q=>
      (Finset.sum_apply q univ _).trans (by dsimp only[V,e];simp[zI])))))),
  kU _ _ _ fun i j n _=>AlgebraTensorModule.curry_injective (R:=P) (A:=L) (M:=L)
   (N:=V) (P:=W) (zC fun s=>zC fun v=>funext fun m=>by
   let _:=ratAlgOf k P;let _:=ratAlgOf k L
   change s*aF k ((sM k P r a).act (gB i j n) v m)=(sM k L r (aF k a)).act
    (gB i j n) (s•fun q=>aF k (v q)) m
   rw[cP,cP]
   exact(zA (s* ·) (wL (aF k) r a i j n v m)).trans (zB ((spinModeEnd L r
    (aF k a) i j n).map_smul s _) m).symm)⟩
private noncomputable def jL (r : ℕ) (a : k) : Iso (sM k k r a) (aM (sM k k r a)) :=
 let o (m:Fin (r+1)) : k:=(r.choose m.1:k)⁻¹
 let φ:=LinearMap.mk₂ k (fun v w:Fin (r+1)→k=> ∑ m,o m*v m*w m)
  (fun _ _ _=>by simp[mul_add,add_mul,lN]) (fun _ _ _=>by
   simp[mul_sum,mul_assoc,mul_left_comm])
  (fun _ _ _=>by simp[mul_add,lN]) fun _ _ _=>by simp[mul_sum,mul_assoc,mul_left_comm]
 have q:jG φ:=fun _ _ h=>funext fun m=>mul_left_cancel₀ (inv_ne_zero
  (cast_ne_zero.mpr (Nat.choose_pos (lt_succ_iff.mp m.2)).ne'))
  (by simpa[φ,o,zI] using zD h (bC m))
 ⟨ofBijective φ ⟨q,(uC mR.symm).mp q⟩,bX (M:=dH r a) (N:=aM (dH r a)) _
  fun i j n _ (v:Fin (r+1)→k)=>zC fun(w:Fin (r+1)→k)=>by
    have b (x y:Fin (r+1)→k):(∑ m,o m*x m*y m)=∑ m,o m*y m*x m:=kL rfl fun _ _=>mul_right_comm ..
    have h01 (x y):(∑ m,o m*jR r 0 1 x m*y m)=∑ m,o m*x m*jR r 1 0 y m:=by
     simp only[jR,bP,isValue,p6,zR,p9,false_and,p7,↓reduceIte];rw[Fin.sum_univ_castSucc,lV]
     simp only[val_castSucc,Fin.val_last,Fin.val_zero,lt_self_iff_false,nonpos_iff_eq_zero,
      zR,↓reduceDIte,val_succ,fL,r6,mul_zero,zero_mul,add_zero,zero_add]
     refine kL rfl fun p:Fin r=>fun _=>?_
     rw[kE (succ_lt_succ p.2),show x ⟨p.1+1,_⟩=x p.succ from rfl,show y ⟨p.1,_⟩=y
      p.castSucc from rfl]
     have:(r.choose p.1:k)≠0:=cast_ne_zero.mpr (Nat.choose_pos p.2.le).ne'
     have:(r.choose (p.1+1):k)≠0:=cast_ne_zero.mpr (Nat.choose_pos p.2).ne'
     have d:(r.choose (p.1+1):k)*((p.1+1:ℕ):k)=
      r.choose p.1*((r-p.1:ℕ):k):=by exact_mod_cast Nat.choose_succ_right_eq r p
     dsimp only[o,val_castSucc,val_succ];field_simp
     linear_combination x p.succ*y p.castSucc*d
    have e:(∑ m,o m*jR r i j v m*w m)=∑ m,o m*v m*jR r j i w m:=by
     fin_cases i<;>fin_cases j<;>simp only[zero_eta,mk_one]
     exacts[kL rfl fun _ _=>by simp[bP];ring,h01 v w,(b _ w).trans ((h01 w
      v).symm.trans (b _ v)),kL rfl fun _ _=>by simp[bP];ring]
    have z (c) (f g:Fin (r+1)→k):(∑ m,o m*(c*f m)*g m)=
     c*∑ m,o m*f m*g m:=by simp[mul_sum,mul_assoc,mul_left_comm]
    refine Eq.trans ?_ (iJ (dH r a) i j n _ w).symm
    change(∑ m,o m*(dH r a).act _ v m*w m)=∑ m,o m*v m*(dH r a).act _ w m
    rw[kT,kT]
    change(∑ m,o m*(spinModeEnd k r a i j n:(Fin (r+1)→k)→ₗ[k]_) v m*w m)=∑ m,o
     m*v m*(spinModeEnd k r a j i n:(Fin (r+1)→k)→ₗ[k]_) w m
    simp only[spinModeEnd,zK,zL,id_apply,bN,bJ,a9,
     kH,kI,lN,z,show ∀ c (f g:Fin (r+1)→k),(∑ m,o m*f m*(c*g m)) =c*∑ m,o m*f m*g m from fun c f g=>
      (b f _).trans ((z c g f).trans (zA (c* ·) (b g f))),e,eq_comm (a:=j)]⟩
private noncomputable def mT {m n : ℕ} (p : Fin m) (q : Fin n) : ((Fin m → k) ⊗[k] (Fin n → k))
 →ₗ[k] k:=lift (.mk₂ k (fun x y=>x p*y q) (fun _ _ _=>kH ..) (fun _ _ _=>aJ ..) (fun _ _ _=>
 kI ..) fun _ _ _=>mL ..)
private noncomputable def qR (s : ℕ) (x : Fin (s + 2) → k) (y : gT k) (c : Fin (s + 3)) : k :=
 (if h:c.1<s+2 then x ⟨c.1,h⟩*y 0 else 0)+ if h:1≤c.1 then x ⟨c.1-1,by omega⟩*y 1 else 0
omit [CharZero k] in
private lemma wM (s : ℕ) : ∃ a : ((Fin (s + 2) → k) ⊗[k] gT k) →ₗ[k] Fin (s + 3) → k, (∀ x y, a
 (x ⊗ₜ[k] y) = qR s x y) ∧ kM a ∧ (∀ m, a (bC m ⊗ₜ[k] bC 0) = bC m.castSucc) ∧
 ∀ m, a (bC m ⊗ₜ[k] bC 1) = bC m.succ := by
 let a:=lift (by
  refine .mk₂ k (qR (k:=k) s) ?_ ?_ ?_ ?_
  all_goals intro _ _ _;exact funext fun _=>by dsimp[qR];split_ifs<;>ring)
 have d (b:Fin 2) (m:Fin (s+2)):a (bC m⊗ₜ[k]bC b)=
  bC (if b=0 then m.castSucc else m.succ):=funext fun c=>by
  have:=m.2;have:=c.2;fin_cases b<;>
   (simp only[zero_eta,mk_one,a,lift.tmul,mk₂_apply,qR,bC,zI,isValue,zR,
    p6,↓reduceIte,mul_zero,mul_one,dite_eq_ite,ite_self,
    add_zero,zero_add,ext_iff,val_castSucc,val_succ];split_ifs<;>first | rfl | omega)
 exact⟨a,fun _ _=>rfl,fun f=>
  ⟨(∑ m,f m.castSucc•(bC m⊗ₜ[k]bC 0))+f (.last _)•(bC (.last _)⊗ₜ[k]bC 1),by
   simp only[a.map_add,jS a,a.map_smul,d,isValue,↓reduceIte,zR]
   exact funext (Fin.lastCases (by simp[Finset.sum_apply,succ_last,Fin.castSucc_ne_last])
    fun _=>by simp[Finset.sum_apply,zI,succ_last])⟩,d 0,d 1⟩
private lemma uK (s : ℕ) (a : k) : ∃ d : ((dH (s + 1) (a + 1)).tensor (dI a)).Hom (dH (s + 2) a), kM
 d.1 ∧ (∀ m, d.1 (bC m ⊗ₜ[k] bC 0) = bC m.castSucc) ∧ ∀ m, d.1 (bC m ⊗ₜ[k] bC 1) = bC m.succ := by
 rcases wM (k:=k) s with⟨b,v,l,z,w⟩
 refine⟨⟨b,kU ((dH (s+1) (a+1)).tensor (dI a)) (dH (s+2) a) b fun i j n _=>ext'
  fun(x:Fin (s+2)→k) (y:gT k)=>funext fun c=>?_⟩,l,z,w⟩
 set H:=lB (s+2) a;let r:k:=((s+1:ℕ):k)
 have f:lB (s+1) (a+1)*lB 1 a=H:=by
  simp only[H,lB,spinNormSeries,prod_range_one,prod_range_succ' _ (s+1)]
  exact zA (· *_) (prod_congr rfl fun _ _=>zA mS (by push_cast;ring))
 have e:coeff n (H*eO a)=coeff n (H*eO (a+r)) - r*coeff n (H*eO (a+r)*eO a):=by
  have h:=zA (coeff n) (show H*eO (a+r)-H*eO a= C r*(H*eO (a+r)*eO a) by
    rw[←mul_sub,eO,cW (a+r) a,qL];ring)
  rw[map_sub,fF] at h;linear_combination -h
 unfold eO at e;unfold lB at f
 change b (((dH (s+1) (a+1)).tensor (dI a)).act _ _) c=(dH (s+2) a).act _ _ c
 rw[show((dH (s+1) (a+1)).tensor (dI a)).act _ _=_ from bW (dH (s+1) (a+1))
  (dI a) i j n x y,kT];simp_rw[kT]
 refine(zA (b · c) (cH (s+1) 1 (a+1) a i j n x y)).trans ?_
 rw[f,show a+1+((s+1-1:ℕ):k)=a+r by simp[r];ring,show a+((1-1:ℕ):k)=a by simp,sum_univ_two]
 simp only[b.map_add,b.map_smul,kG]
 change _=(if i=j then coeff n H else 0)*b (x⊗ₜ[k]y) c+
  coeff n (H*eO (a+((s+2-1:ℕ):k)))*jR (s+2) i j (b (x⊗ₜ[k]y)) c
 rw[show a+((s+2-1:ℕ):k)=a+r by simp[r],e];have:=c.2
 have g {p q} (t o) (h:p=q):x ⟨p,t⟩=x ⟨q,o⟩:=zA x (kF h)
 simp only[bN,bJ,a9,v,qR,bP,Fin.val_zero,Fin.val_one]
 fin_cases i<;>fin_cases j<;>dsimp only[r]<;>
  simp only[zero_eta,mk_one,isValue,zR,p6,p7,p9,false_and,
   ↓reduceIte,Nat.cast_zero,zero_mul,mul_zero,zero_add]<;>
  split_ifs<;>(first | omega | skip)<;>
  ((first | rw[g (by omega) (by omega) (r6 c.1 1)] | skip)
   repeat rw[g (by omega) (by omega) (c.1.sub_add_cancel (by omega))]
   push_cast;repeat rw[cast_sub (by omega)]
   push_cast;(first | rw[zA (Nat.cast (R:=k)) (by omega:c.1=0)] | skip)
   (first | rw[zA (Nat.cast (R:=k)) (by omega:c.1=s+2)] | skip)
   push_cast;first | ring1 | (simp only[←kG,←aJ];ring1))
private lemma wE (a : k) : ∃ (A : (unit k (nV k) k).Hom ((dI (a + 1)).tensor (dI a))) (r :
 ((dI (a + 1)).tensor (dI a)).Hom (dH 2 a)), jG A.1 ∧ kM r.1 ∧ r.1.comp A.1 = 0 ∧
 finrank k ((dI (a + 1)).tensor (dI a)).V = finrank k (unit k (nV k) k).V + finrank k (dH 2 a).V ∧
 A.1 (1 : k) = bC 1 ⊗ₜ[k] bC 0 - bC 0 ⊗ₜ[k] bC 1 := by
 rcases uK 0 a with⟨r,s,M,y⟩
 let V:=gT k⊗[k]gT k;let g:V:=bC 1⊗ₜ[k]bC 0-bC 0⊗ₜ[k]bC 1
 let f:k→ₗ[k]V:= .toSpanSingleton k _ g;let t:V→ₗ[k]Fin 3→k:=r.1
 have F:f 1=g:=one_smul k g
 have E:t g=0:=(t.map_sub ..).trans (sub_eq_zero.mpr ((M 1).trans (y 0).symm))
 have D (c:k):mT 1 0 (c•g)=c:=by simp[g,mT,map_sub,map_smul]
 have I:jG f:=fun c d h=>(D c).symm.trans ((zA (mT 1 0) h).trans (D d))
 refine⟨⟨f,kU (unit k (nV k) k) ((dI (a+1)).tensor (dI a)) f fun i j n N=>
  ext_ring ?_⟩,r,I,s,ext_ring (F.symm▸E:t (f 1)=0),
  show finrank k V=finrank k k+finrank k (Fin 3→k) by simp[V],F⟩
 have B:=qK r.1;rw[range_eq_top.mpr s,finrank_top] at B
 obtain⟨c,J⟩:((dI (a+1)).tensor (dI a)).act (gB i j n) g∈range f:=(eq_of_le_of_finrank_eq
   (by rintro _ ⟨d,rfl⟩;exact mem_ker.mpr ((t.map_smul d g).trans (by rw[E,smul_zero])))
   ((finrank_range_of_inj I).trans (by
    change finrank k (Fin 3→k)+finrank k (ker t)=finrank k V at B
    simp[V] at B ⊢;omega))).symm▸oU r _ E
 change f ((unit k (nV k) k).act (gB i j n) (1:k))=((dI (a+1)).tensor (dI a)).act (gB i j n) (f 1)
 rw[F,←J,pD i j n (by omega),show((0:End k (unit k (nV k) k).V) (1:k))=(0:k) from rfl,f.map_zero]
 suffices h:mT 1 0 (c•g)=0 by rw[D c] at h;change(0:V)=c•g;rw[h,zero_smul]
 have G (b:k) (p q:Fin 2) (m) (d e:Fin 2):spinModeEnd k 1 b p q m (bC d) e=
  coeff m (mS b*((if p=q∧d=e then 1 else 0)+ if p=q∧p=d∧d=e∨p≠q∧p=e∧d=q then eO b else 0)):=by
  unfold spinModeEnd mS spinNormSeries
  fin_cases p<;>fin_cases q<;>fin_cases d<;>fin_cases e<;>
   simp[bP,bC,mul_add,eO]
 let w:=mS a;let v:=mS (a+1)
 have y:coeff n (w*v*(1+eO a))=0:=(zA (coeff n) (fS a)).trans (by rw[coeff_one,jP (by omega)])
 let z:V→ₗ[k]V:=((dI (a+1)).tensor (dI a)).act (gB i j n)
 let o:((dI (a+1)).V⊗[k](dI a).V)→ₗ[k]k:=mT 1 0
 have O (l L K:Fin 2):∑ x∈range (n+1),o ((dI (a+1)).act (gB i l x) (bC L:(dI
  _).V)⊗ₜ[k](dI a).act (gB l j (n-x)) (bC K:(dI a).V))=_:=
  kL rfl fun x _=>mG (· * ·) ((zB (zD (kT 1 (a+1) i l x) _) 1).trans (G _ i l x L 1))
   ((zB (zD (kT 1 a l j (n-x)) _) 0).trans (G a l j (n-x) K 0))
 rw[show c•g=z _ from J,z.map_sub];refine(o.map_sub _ _).trans ?_
 rw[show z (bC 1⊗ₜ[k]bC 0)=_ from bW (dI (a+1)) (dI a) i j n (bC 1:(dI _).V) (bC 0:(dI a).V),
  show z (bC 0⊗ₜ[k]bC 1)=_ from bW (dI (a+1)) (dI a) i j n (bC 0:(dI _).V) (bC 1:(dI a).V),
  sum_univ_two,o.map_add,jS o,jS o,sum_univ_two,o.map_add,jS o,jS o]
 refine(mG (· - ·) (mG (· + ·) (O 0 1 0) (O 1 1 0)) (mG (· + ·) (O 0 0 1) (O 1 0 1))).trans ?_
 fin_cases i<;>fin_cases j
 exacts[by simpa[←oB] using
  (zA (coeff n) (by ring:v*(w*(1+eO a))=_)).trans y,
  by simp,by simp,by
  have H:=cW (a+1) a;rw[qL,map_one,one_mul] at H
  simpa[←oB] using(map_sub (coeff n) _ _).symm.trans ((zA (coeff n) (by linear_combination w*v*H :
    v*(1+eO (a+1))*w-v*eO (a+1)*(w*eO a)=_)).trans y)]
omit [CharZero k] in
private lemma uL (v : gT k) : v = v 0 • bC 0 + v 1 • bC 1 :=
 funext fun q=>by fin_cases q<;>simp
private lemma wN : jU (dI (2 : k)) ((dH 2 1).tensor (dI 0)) (dH 3 0) := by
 rcases zero_add (1:k)▸wE (0:k) with⟨m,_,_,_,_,_,hi0⟩
 rcases(show(1:k)+1=2 by norm_num)▸uK 0 (1:k) with⟨l,_,w,t⟩
 rcases zero_add (1:k)▸uK 1 (0:k) with⟨j,i,o,n⟩
 let p {M:gU k} : M.Hom M:=⟨.id,fun _ _=>rfl⟩;let V:=gT k;let W:=(Fin 3→k)⊗[k]V
 let y:=jT (nZ l p) (jT (iV (cX _ _ _).symm) (jT (nZ p m) (iV (jF (dI
  2)).symm)))
 let f:V→ₗ[k]W:=y.1;let g:W→ₗ[k]Fin 4→k:=j.1
 have r (q:Fin 2):f (bC q)=bC q.succ⊗ₜ[k]bC 0-bC q.castSucc⊗ₜ[k]bC 1:=by
  let s:(V⊗[k]V)→ₗ[k]Fin 3→k:=l.1;let A:V⊗[k]V:=m.1 (1:k)
  let D:=(qJ k V V V).symm;change lL s (.id:V→ₗ[k]_) (D ((bC q:V)⊗ₜ[k]A))=_
  rw[show A=(bC 1:V)⊗ₜ[k](bC 0:V)-(bC 0:V)⊗ₜ[k](bC 1:V) from hi0,tmul_sub,
   map_sub,map_sub,assoc_symm_tmul,assoc_symm_tmul,map_tmul,map_tmul]
  exact mG _ (zA (· ⊗ₜ[k]_) (t q)) (zA (· ⊗ₜ[k]_) (w q))
 have B (q:Fin 2) (x):mT q.succ 0 (f x)=x q:=by
  conv_lhs=>rw[uL x]
  rw[f.map_add,f.map_smul,f.map_smul,r,r];fin_cases q<;>simp[mT,map_sub]
 exact⟨y,j,fun c d (h:f c=f d)=>funext fun q=>
  (B q c).symm.trans ((zA (mT q.succ 0) h).trans (B q d)),i,zC fun v=>by
  change g (f v)=0;rw[uL v,f.map_add,f.map_smul,f.map_smul,r,r]
  have z (a:Fin 2) (b:Fin 3) (h:a.succ=b) (e:g (bC b⊗ₜ[k]bC 0)=g (bC a.castSucc ⊗ₜ[k]bC 1)) :
   g (bC a.succ⊗ₜ[k]bC 0-bC a.castSucc⊗ₜ[k]bC 1)=0:=(g.map_sub ..).trans (sub_eq_zero.mpr (h▸e))
  rw[g.map_add,g.map_smul,g.map_smul,z 0 1 rfl ((o 1).trans (n 0).symm),z 1 2 rfl ((o 2).trans
   (n 1).symm),smul_zero,smul_zero,add_zero],
  show finrank k W=finrank k V+finrank k (Fin 4→k) by simp[V,W]⟩
/-- KR string list. -/
abbrev KRList (k : Type u) := List ({r : ℕ // 1 ≤ r} × k)
private abbrev s5 := @KRList
/-- KR tensor module. -/
noncomputable def krRep (k : Type u) [Field k] [CharZero k] :
    KRList k → BialgRep k (YangianBialg k) k :=
  BialgRep.ofList (fun p : {r : ℕ // 1 ≤ r} × k => spinRep k k p.1.1 p.2)
private abbrev iR (k : Type u):= {r : ℕ // 1≤r}×k
private noncomputable abbrev aQ (ps : s5 k):=krRep k ps
private def lD {k : Type u} [Field k] (p : iR k) : k:=p.2+((p.1.1-1 : ℕ):k)
private def aZ : s5 k → ℕ | [] => 0 | p :: ps => p.1.1 + aZ ps
private abbrev fA (ps : s5 k):=aZ ps
private noncomputable def nQ : ∀ q : s5 k, (krRep k q).V
  | [] => (1:k) | _::q=>Pi.single 0 (1:k)⊗ₜ[k]nQ q
private noncomputable abbrev cS (ps : s5 k):=nQ ps
private def eT : s5 k → Type | [] => PUnit | p :: ps => Fin (p.1.1 + 1) × eT ps
private instance iW : ∀ q : s5 k, Fintype (eT q)
 | [] => inferInstanceAs (Fintype PUnit)
 | p :: q => let :=iW q;inferInstanceAs (Fintype (Fin (p.1.1+1)×eT q))
private instance dS : ∀ q : s5 k, DecidableEq (eT q)
 | [] => inferInstanceAs (DecidableEq PUnit)
 | p :: q => let :=dS q;inferInstanceAs (DecidableEq (Fin (p.1.1+1)×eT q))
private def kO : ∀ q : s5 k, eT q | [] => .unit | _ :: q => (0, kO q)
private def cI : ∀ {ps : s5 k}, eT ps → ℕ
  | [], _ => 0 | _::_,(m,r)=>m.1+cI r
private noncomputable def eC : ∀ q : s5 k, eT q → (krRep k q).V
  | [], _ => (1:k) | _::q,(m,r)=>Pi.single m (1:k)⊗ₜ[k]eC q r
private noncomputable def qS : ∀ q : s5 k, (aQ q).V →ₗ[k] (eT q → k)
 | [] => (LinearEquiv.funUnique PUnit k k).symm.toLinearMap
 | p :: q => lift (.mk₂ k (fun(v:Fin (p.1.1+1)→k) (w:(aQ q).V) (i:eT (p::q))=>
    v i.1 * qS q w i.2) (fun _ _ _ => funext fun _ => kH ..) (fun _ _ _ => funext fun _ => aJ ..)
    (fun v x y => funext fun (m, r) => (zA (fun f => v m * f r) ((qS q).map_add x y)).trans (kI ..))
    fun c v x => funext fun (m, r) => (zA (fun f => v m * f r) ((qS q).map_smul c x)).trans (mL ..))
private lemma uM : ∀ (z : s5 k) (i : eT z),
 let := dS z; qS z (eC z i) = Pi.single i (1 : k)
 | [], .unit => funext fun .unit=>rfl
 | p :: z, (m, r) => funext fun(q,w)=> by
  let _:=dS (p::z);let _:=dS z
  refine(zA (bC m q* ·) (zB (uM z r) w)).trans ?_
  let i:eT (p::z):=(m,r);let j:eT (p::z):=(q,w)
  change _=Pi.single (M:=fun _=>k) i (1:k) j
  by_cases c:q=m<;>by_cases b:w=r<;>by_cases a:j=i<;>
   simp only[bC,zI,c,b,a,↓reduceIte,mul_one,mul_zero]<;>
   first | rfl | exact(a (Prod.ext c b)).elim |
    exact(c (zA Prod.fst a)).elim | exact(b (zA Prod.snd a)).elim
private noncomputable def iB (z : s5 k) : (krRep k z).V ≃ₗ[k] (eT z → k) := by
 have h (q:s5 k):eW k (aQ q).V∧finrank k (aQ q).V=Fintype.card (eT q):=by
  induction q with
  | nil=>exact⟨show eW k k from inferInstance,Module.finrank_self k⟩
  | cons p q b=>
   let⟨_,e⟩:=b
   exact⟨show eW k ((Fin (p.1.1+1)→k)⊗[k](aQ q).V) from inferInstance,by
    change finrank k ((Fin _→k)⊗[k](aQ q).V)=Fintype.card (Fin _×eT q);simp[e,Fintype.card_prod]⟩
 let _:=(h z).1;let _:=dS z
 have a:kM (qS z):=fun f=>⟨∑ i,f i•eC z i,funext fun _=>by
  simp[uM,zI]⟩
 exact ofBijective _ ⟨(uC ((h z).2.trans (Module.finrank_fintype_fun_eq_card k).symm)).mpr a,a⟩
private lemma eD (z : s5 k) (q : eT z) :
 let := dS z
 iB z (eC z q) = Pi.single q (1 : k):=uM z q
private noncomputable abbrev kP (ps : s5 k):=iB ps
private lemma rZ : ∀ q : s5 k, cS q = eC q (kO q)
 | [] => rfl | _::q=>zA (_ ⊗ₜ[k] ·) (rZ q)
private lemma sO (q : s5 k) (x : (aQ q).V) : x = ∑ i, kP q x i • eC q i :=
 (kP q).injective (funext fun _=>by
  simp[eD,zI])
private lemma wF (q : s5 k) : cS q ≠ 0:=fun h=>zR (α:=k)
 (by simpa[rZ,eD] using zB (zA (kP q) h) (kO q))
private noncomputable instance eE (q : s5 k) : Finite k (krRep k q).V:= .equiv (kP q).symm
private noncomputable def fM (q : s5 k) : End k (krRep k q).V :=
 (krRep k q).act (tMode k 1 1 1)-((aZ q:k)*algebraMap ℚ k (normCoeff 1))•LinearMap.id
private lemma sP {M : Type u} [AddCommGroup M] [Module k M] {ps : s5 k} (c : k) (x : M) (y :
 (aQ ps).V) : x ⊗ₜ[k] (c • y) = c • (x ⊗ₜ[k] y):=(smul_tmul c x y).symm.trans (lX c x y)
private lemma fI : ∀ (z : s5 k) (q : eT z), fM z (eC z q) = (cI q : k) • eC z q
 | [], _ => by
  simp[fM,show (aQ []).act (gB 1 1 1)=0 from pD 1 1 1 (by simp),aZ,
   cI]
 | p::z,(m,r)=>by
  let u:=eC z r;set b:=algebraMap ℚ k (normCoeff 1)
  have o (s) (a:k) : coeff 1 (lB s a)=s*b:=by
   induction s with
   | zero=>simp[spinNormSeries]
   | succ s n=>
    rw[show lB (s+1) a=lB s a*mS (a+s) from prod_range_succ _ s,coeff_one_mul,n,lB,bU,fW,
     show coeff 1 (mS (a+s))=b by
      unfold mS normShift;rw[coeff_subst' (cN _),finsum_eq_single _ 1]
      · simp[normSeriesQ,invShiftSeries,b]
      · rintro(_ | _ | d) h;exacts[by simp,(h rfl).elim,smul_eq_zero_of_right _
         (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp[invShiftSeries])) _)
          1 (by omega))]];push_cast;ring
  have j:(dH p.1.1 p.2).act (gB 1 1 1) (bC m)=((p.1.1:k)*b+m.1)•bC m:=by
   rw[kT,spinModeEnd,o,jW rfl,show coeff 1 (lB p.1.1 p.2*_)=1 by
    simp[coeff_one_mul,lB,bU,invShiftSeries],one_smul]
   change((p.1.1:k)*b)•bC (k:=k) m+jR p.1.1 1 1 (bC m)=((p.1.1:k)*b+m.1) •bC m
   simpa[bC,jR,add_smul] using cO (R:=k) p.1.1 1 1 m
  have g:=bW (dH p.1.1 p.2) (aQ z) 1 1 1 (bC m) u
  simp only[sum_univ_two,r3,sum_range_zero,zero_add,Nat.sub_self,Nat.sub_zero,
   show ∀ l,(dH p.1.1 p.2).act (gB 1 l 0) (bC m)= if 1=l then bC m else 0 from
    fun _=>by rw[kT,gN];split_ifs<;>rfl,isValue,zR,
   ↓reduceIte,j,show(aQ z).act (gB 1 1 1) u=((fA z:k)*b+cI r)•u by
    simpa[fM,b,sub_eq_iff_eq_add,add_smul,add_comm] using fI z r,
   show ∀ l,(aQ z).act (gB l 1 0) u = if l=1 then u else 0 from
    fun _=>by simp[tMode];split_ifs<;>simp,p6,q0,add_zero] at g
  let c:=(aQ (p::z)).V;let f:Fin (p.1.1+1)→k:=bC m;let e:c:=f⊗ₜ[k]u
  let i:c→c→c:=(· + ·)
  refine sub_eq_of_eq_add ((g.trans ((mG i (rP (Fin (p.1.1+1)→k) _) rfl).trans
   ((@zero_add c _ _).trans ((mG i (sP _ f u) (lX (R:=k) _ f u).symm).trans
    (@add_smul k c _ _ _ _ _ e).symm)))).trans ?_)
  change _•e=((m.1+cI r:ℕ):k)•e+(((p.1.1+fA z:ℕ):k)*b)•e;rw[←add_smul];congr 1;push_cast;ring
omit [Field k] [CharZero k] in
private lemma tN : ∀ {ps : s5 k} (i : eT ps), cI i = 0 ↔ i = kO ps
 | [], .unit => ⟨fun _=>rfl, fun _=>rfl⟩
 | _ :: ps, (m, r) => (Nat.add_eq_zero_iff.trans (and_congr (@ext_iff _ m 0).symm (tN r))).trans
    (@Prod.ext_iff _ _ (m, r) (0, kO ps)).symm
private lemma uN (q : s5 k) : fM q (cS q) = 0 := by
 rw[rZ,fI,(tN _).mpr rfl];simp
private lemma vO (q : s5 k) (x : (aQ q).V) (i : eT q) : kP q (fM q x) i = kP q x i * cI i := by
 conv_lhs=>rw[sO q x]
 simp[map_sum,map_smul,fI,eD,zI]
private lemma vP {ps : s5 k} {U : Submodule k (aQ ps).V} (hU : (uD (aQ ps)) U)
 {x : (aQ ps).V} (e : x ∈ U) (l : kP ps x (kO ps) ≠ 0) : cS ps ∈ U := by
 let L:ℕ→End k (aQ ps).V:=Nat.rec .id fun j f=>(fM ps-((j+1:ℕ):k)• .id).comp f
 have h (n):L n x∈U:=by
  induction n with
  | zero=>exact e
  | succ _ a=>exact U.sub_mem (U.sub_mem (hU _ a) (U.smul_mem _ a)) (U.smul_mem _ a)
 have d (n i):L n (eC ps i)= (∏ j∈range n,((cI i:k)-(j+1:ℕ)))•eC ps i:=by
  induction n with
  | zero=>simp[L]
  | succ m a=>change(fM ps-_) (L m _)=_;rw[prod_range_succ,a,map_smul,qI,
   fI,zL,id_apply,←sub_smul,smul_comm,←mul_smul,mul_comm]
 have p {b:s5 k} : ∀ i:eT b,cI i≤fA b:=by
  induction b with
  | nil=>exact fun _=>aB
  | cons _ _ a=>exact fun(m,r)=>Nat.add_le_add (lt_succ_iff.mp m.2) (a r)
 let c:=kP ps x (kO ps)*∏ j∈range (fA ps),-((j+1:ℕ):k)
 have o:=U.smul_mem c⁻¹ (h (fA ps));rwa[show L (fA ps) x=c•cS ps by
  conv_lhs=>rw[sO ps x]
  rw[map_sum,dZ (kO ps)]
  · simp[c,d,(tN _).mpr rfl,smul_smul,rZ]
  · intro i _ ne;have g:=fK (mt (tN i).mp ne);have:=p i
    rw[map_smul,d,prod_eq_zero (i:=cI i-1) (mem_range.mpr (by omega))
     (by rw[Nat.sub_add_cancel g,sub_self]),zero_smul,smul_zero]
  · simp,inv_smul_smul₀ (mN l (prod_ne_zero_iff.mpr fun j _=>
    neg_ne_zero.mpr (cast_ne_zero.mpr j.succ_ne_zero)))] at o
private noncomputable def kA (ps : s5 k) : k⟦X⟧:=(ps.map fun q=>lB q.1.1 q.2).prod
private lemma nP : ∀ q : s5 k, IsUnit (kA q)
 | [] => by simp[kA]
 | _ :: q => (isUnit_iff_constantCoeff.mpr (by simp[bU])).mul (nP q)
private noncomputable def eP (q : s5 k) (i j : Fin 2) : ℕ → End k (aQ q).V:=mI (↑(nP
 q).unit⁻¹) fun n=>(aQ q).act (gB i j n)
private lemma vQ (q : s5 k) (i j : Fin 2) (n : ℕ) :
 (aQ q).act (gB i j n) = mI (kA q) (eP q i j) n := by
 rw[eP,vM,(nP q).mul_val_inv,uJ]
private lemma vR (i j : Fin 2) (n : ℕ) : eP (k := k) [] i j n = if n = 0 ∧ i = j then 1 else 0 := by
 rw[eP,show(↑(nP (k:=k) []).unit⁻¹:k⟦X⟧)=1 from(nP (k:=k) []).mul_left_cancel
  ((nP []).mul_val_inv.trans (by simp[kA])),uJ]
 split_ifs with h;exacts[by rcases h with⟨rfl,rfl⟩;simp[tMode],pD i j n h]
private lemma tO (p : iR k) (z : s5 k) (i j : Fin 2) (n : ℕ) (v : Fin (p.1.1 + 1) → k) (w : (aQ
 z).V) : eP (p :: z) i j n (v ⊗ₜ[k] w) = v ⊗ₜ[k] eP z i j n w + ∑ l, ∑ s ∈ range (n + 1), (coeff s
 (eO (lD p)) • jR p.1.1 i l v) ⊗ₜ[k] eP z l j (n - s) w := by
 let o:=(isUnit_iff_constantCoeff.mpr (by
   simp[bU] : IsUnit (fE (lB p.1.1 p.2)))).unit
 let f:=(nP z).unit;let d:k⟦X⟧:=↑o⁻¹;let c:k⟦X⟧:=↑f⁻¹
 have t:(↑(nP (p::z)).unit⁻¹:k⟦X⟧)=d*c:=(nP (p::z)).mul_left_cancel (by
  rw[(nP _).mul_val_inv];symm;change (o:k⟦X⟧)*f*(d*c)=1
  linear_combination (f*c)*o.mul_inv+f.mul_inv)
 have r (m g) : (∑ a∈range (m+1),coeff a d*coeff (m-a) (lB p.1.1 p.2*g))=coeff m g:=by
  rw[←oB,←aJ,show d*lB p.1.1 p.2=1 from o.inv_mul,one_mul]
 have x (l m) : (∑ a∈range (m+1),coeff a d•spinModeEnd k p.1.1 p.2 i l (m-a) v)=
  (if m=0∧i=l then v else 0)+coeff m (eO (lD p))•jR p.1.1 i l v:=by
  simp only[spinModeEnd,zK,zL,id_apply,kN,lN,kS,←sum_smul,r]
  congr 1;by_cases h:i=l
  · simpa only[h,and_true,↓reduceIte,mul_one,coeff_one,ite_smul,one_smul,zero_smul]
     using zA (· •v) (r m 1)
  · simp[h]
 let e:=(Fin (p.1.1+1)→k)⊗[k](aQ z).V
 refine((lK (R:=k) (M:=e) (M₂:=e) _ _ _).trans (kL (M:=e) rfl fun s _=>(mG (· • ·)
  (zA (coeff s) t) ((bW (dH p.1.1 p.2) (aQ z) i j (n-s) v w).trans
   (by simp_rw[kT];rfl))).trans (@smul_sum k e _ _ _ (coeff s (d*c)) _ _))).trans ?_
 rw[lT];refine((kL (M:=e) rfl fun l _=>(vN d c (fun q=>spinModeEnd k p.1.1 p.2
  i l q v) (fun q=>(aQ z).act (gB l j q) w) n).trans
  ((kL (M:=e) rfl fun m _=>by
   rw[x,show(∑ b∈range (n-m+1),coeff b c•(aQ z).act (gB l j (n-m-b)) w)=eP
    z l j (n-m) w from(lK _ (fun b=>coeff b c•(aQ z).act (gB l j (n-m-b))) w).symm,
    add_tmul]).trans lN)).trans lN).trans ?_
 congr 1;rw[dZ i]
 exacts[(dZ 0 (fun _ _ h=>by simp[h]) (by simp)).trans (by simp),
  fun _ _ h=>by simp[h.symm],by simp]
private noncomputable def kB (ps : s5 k) : k⟦X⟧:=(ps.map fun q=>1-C (lD q)*X).prod
private lemma vI : ∀ (z : s5 k) (i j : Fin 2) (n : ℕ), z.length < n → mI (kB z) (eP z i j) n = 0
 | [], _, _, n, d => by rw[kB,map_nil,prod_nil,uJ,vR,jP fun h=>d.ne' h.1]
 | p :: z, i, j, n, d => ext' (M:=Fin (p.1.1+1)→k) (N:=(aQ z).V) fun v w => by
  let G:=1-C (lD p)*X;let F:=kB z
  let c:=(Fin (p.1.1+1)→k) ⊗[k] (aQ z).V;rw[length_cons] at d
  have g:mI (G*F) (eP z i j) n=0:=by
   rw[←vM,mI];refine eV fun s _=>?_;rcases s with _ | _ | _
   exacts[by rw[Nat.sub_zero,vI z i j n (by omega),smul_zero],
    by rw[vI z i j (n-1) (by omega),smul_zero],by simp[G,coeff_one]]
  let e (m):c→ₗ[k]c:=eP (p::z) i j m
  refine((lK (range (n+1)) (fun s=>coeff s (G*F)•e (n-s)) (v⊗ₜ[k]w)).trans
   ((kL (M:=c) rfl fun s _=>by
    change coeff s (G*F)•e (n-s) (v⊗ₜ[k]w)=_
    rw[show e (n-s) (v⊗ₜ[k]w)=(v⊗ₜ[k]eP z i j (n-s) w:c)+_ from tO p z i j
     (n-s) v w,kN,←lY,smul_sum]).trans lN)).trans ?_
  rw[←tmul_sum v,show(∑ a∈range (n+1),coeff a (G*F)•eP z i j (n-a) w)=0 from
   (lK _ (fun a=>coeff a (G*F)•eP z i j (n-a)) w).symm.trans (zD g w),q0,zero_add,lT]
  refine eV fun l _=>(vN G F (fun q=>coeff q (eO (lD p))•jR p.1.1 i l v)
   (fun q=>eP z l j q w) n).trans (eV fun m _=>?_)
  have f:G*eO (lD p)=X:=(mul_comm G _).trans (eZ _);simp_rw[kS,←sum_smul,←oB,f]
  rcases eq_or_ne m 1 with rfl | h
  · rw[coeff_X,jW rfl,one_smul,show(∑ b∈range (n-1+1),coeff b F•
     eP z l j (n-1-b) w)=0 from(lK _ (fun b=>coeff b F•
      eP z l j (n-1-b)) w).symm.trans (zD (vI z l j (n-1) (by omega)) w),
     q0]
  · rw[coeff_X,jP h,zero_smul,rP]
private noncomputable def gZ : s5 k → k⟦X⟧
 | [] => 1 | p::a=>(1+C (p.1.1:k)*eO (lD p))*gZ a
private lemma sA : ∀ (ps : s5 k) (n : ℕ), eP ps 0 0 n (cS ps) = coeff n (gZ ps) • cS ps ∧
 eP ps 1 1 n (cS ps) = coeff n (1 : k⟦X⟧) • cS ps ∧ eP ps 0 1 n (cS ps) = 0
 | [], _ => by simp only[vR,gZ,coeff_one,isValue,p6,p9,↓reduceIte,
    LinearMap.zero_apply, and_true]; split_ifs <;> simp
 | q :: a, n => by
  let b:Fin (q.1.1+1)→k:=bC 0
  have d (i j) : jR q.1.1 i j b = if i=0∧j=0 then (q.1.1:k)•b
   else if i=1∧j=0 then (q.1.1:k)•bC ⟨1,succ_lt_succ q.1.2⟩ else 0:=by
   have h:=cO (R:=k) q.1.1 i j 0
   fin_cases i<;>fin_cases j<;>simpa[b,bC,succ_lt_succ q.1.2] using h
  refine⟨?_,by change eP (q::a) 1 1 n (b⊗ₜ[k]cS a)=_;rw[tO,sum_univ_two,
   d,d,(sA a n).2.1,sP (ps:=a)];simp[(sA a _).2.2];rfl,
   by change eP (q::a) 0 1 n (b⊗ₜ[k]cS a)=0;rw[tO,sum_univ_two,d,d]
      simp[(sA a _).2.2];rfl⟩
  let f:=(Fin (q.1.1+1)→k) ⊗[k] (aQ a).V;let e:f:=b⊗ₜ[k]cS a
  refine(tO q a 0 0 n b (cS a)).trans ?_;rw[sum_univ_two,d,d]
  simp only[isValue,p7,zR,p9,↓reduceIte,smul_zero,rP,sum_const_zero,add_zero,(sA a _).1,sP (ps:=a),
   ←mul_smul,show ∀ c:k,((c•b)⊗ₜ[k]cS a:f)=c•e from fun c=>lX c b _,←sum_smul]
  change coeff n (gZ a)•e+_•e=coeff n (gZ (q::a))•e;rw[←add_smul]
  congr 1;rw[gZ,kH,one_mul,map_add,aJ,fF,oB,mul_sum]
  exact zA (_+ ·) (kL rfl fun _ _=>by ring)
private theorem dQ : ∀ (as : List k), as.Pairwise (fun a c => a - c + 1 ≠ 0) →
 let ps : s5 k := as.map fun a => (⟨1, aB⟩, a)
 ∀ (U : Submodule k (krRep k ps).V),
 (∀ n : ℕ, 1 ≤ n → ∀ x ∈ U, (krRep k ps).act (tMode k 1 0 n) x ∈ U) → nQ ps ∈ U → U = ⊤
 | [], _ => fun U _ h=>eq_top_iff'.mpr fun c:k => (mul_one c) ▸ (U.smul_mem c h : c * (1 : k) ∈ U)
 | a :: as, E => fun U W q => by
  rcases List.pairwise_cons.mp E with⟨G,B⟩
  let F (b:List k) : s5 k:=b.map fun c=>(⟨1,aB⟩,c)
  let p:iR k:=(⟨1,aB⟩,a);let ps:=F as
  let f:=gT k ⊗[k] (aQ ps).V;let d:Submodule k f:=U
  let i:gT k:=bC 0;let g:gT k:=bC 1
  have bm (n) {x} (J:x∈d) : (eP (p::ps) 1 0 n x:f)∈d:=
   let K (m):f→ₗ[k]f:=(aQ (p::ps)).act (gB 1 0 m)
   lK (range (n+1)) (fun s=>coeff s (↑(nP (p::ps)).unit⁻¹:k⟦X⟧)•K (n-s)) x▸
    d.sum_mem fun s _=>(Nat.eq_zero_or_pos (n-s)).elim (fun h=>by
       rw[show K (n-s)=0 by simp[K,h,tMode];rfl,smul_zero,LinearMap.zero_apply];exact d.zero_mem)
     fun h=>d.smul_mem _ (W _ h x J)
  have I (c:k):lD ((⟨1,aB⟩,c):iR k)=c:=by simp[lD]
  have O (n) (z:(aQ ps).V):(eP (p::ps) 1 0 n (i⊗ₜ[k]z):f)=(i⊗ₜ[k]eP ps 1 0 n z : f)+
   ∑ s∈range (n+1),coeff s (eO a)•(g⊗ₜ[k]eP ps 0 0 (n-s) z:f):=by
   rw[tO p ps 1 0 n i z,I,sum_univ_two]
   change _+((∑ s∈range (n+1),(coeff s (eO a)•jR 1 1 0 i)⊗ₜ[k]_)+∑ s∈range (n
    +1),(coeff s (eO a)•jR 1 1 1 i)⊗ₜ[k]_)=_
   simp only[show jR 1 1 0 i=g by simpa[i,g,bC] using cO (R:=k) 1 1 0 0,
    show jR 1 1 1 i=0 by simpa[i,bC] using cO (R:=k) 1 1 1 0,
    smul_zero,rP,sum_const_zero,add_zero,lX];rfl
  let r:f:=g⊗ₜ[k]cS ps
  have H:r∈d:=by
   let D:=as.length;let P (b:List k):k⟦X⟧:=(b.map fun c=>1-C (c-1)*X).prod
   let L:k:=(as.map fun c=>a-c+1).prod
   have o (b):kB (F b)*gZ (F b)=P b∧(∀ m,b.length<m→coeff m (P b)=0)∧
    coeff (b.length+1) (eO a*P b)=(b.map fun c=>a-c+1).prod:=by
    induction b with
    | nil=>exact⟨by simp[F,P,kB,gZ],
     fun m h=>by dsimp only[P];rw[map_nil,prod_nil,coeff_one,jP (by omega)],
     by simp[P,invShiftSeries]⟩
    | cons c b t=>
     refine⟨?_,fun | 0,h=>by simp at h | m+1,h=>?_,?_⟩
     · simp only[F,P,kB,gZ,qQ,List.prod_cons,I,cast_one,map_one,one_mul]
       rw[show(1-C c*X)*((F b).map _).prod*((1+eO c)*gZ (F b))=
        (1-C c*X)*(1+eO c)*(kB (F b)*gZ (F b)) by rw[kB];ring,
        t.1,map_sub,map_one]
       linear_combination P b*eZ c
     · change coeff (m+1) ((1-C (c-1)*X)*P b)=0;rw[length_cons] at h
       simp[sub_mul,mul_assoc,coeff_succ_X_mul,t.2.1 (m+1) (by omega),t.2.1 m (by omega)]
     · change coeff (b.length+2) (eO a*((1-C (c-1)*X)*P b))=(a-c+1)*_
       rw[show eO a*((1-C (c-1)*X)*P b)= X*P b+C (a-c+1)*(X*(eO a*P b)) by
         rw[map_add,map_sub,map_sub];linear_combination P b*eZ a]
       rw[map_add,fF,coeff_succ_X_mul,t.2.1 _ b.length.lt_succ_self,zero_add,
        coeff_succ_X_mul,t.2.2];rfl
   have S:(∑ s∈range (D+2),coeff s (kB ps)• (eP (p::ps) 1 0 (D+1-s) (i⊗ₜ[k]cS ps):f))=L•r:=by
    refine((kL (M:=f) rfl fun s _=>by
     rw[O,show(∑ x∈range (D+1-s+1),coeff x (eO a)•(g⊗ₜ[k]eP ps 0 0 (D+1 - s-x) (cS ps):f))=
      coeff (D+1-s) (eO a*gZ ps)•r by
       simp_rw[(sA ps _).1,sP (ps:=ps),←mul_smul];rw[←sum_smul,←oB]]
     exact(@smul_add k f _ _ _ _ _).trans (mG _ (lY (R:=k) _ i _).symm (mul_smul _ _
      r).symm)).trans lN).trans ?_
    rw[←tmul_sum i,show(∑ x∈range (D+2),coeff x (kB ps)•eP ps 1 0 (D+1-x)
     (cS ps))=0 from(lK _ (fun x=>coeff x (kB ps)•
      eP ps 1 0 (D+1-x)) _).symm.trans (zD (vI ps 1 0 (D+1) (by simp[ps,F,D])) _),
     q0,zero_add,←sum_smul,←oB,mL,(o as).1,(o as).2.2]
   exact inv_smul_smul₀ (List.prod_ne_zero fun h=>let⟨c,T,e⟩:=List.mem_map.mp h;G c T e)
    r▸S▸d.smul_mem L⁻¹ (d.sum_mem fun _ _=>d.smul_mem _ (bm _ q))
  let j (v:gT k):Submodule k (aQ ps).V:=d.comap (mk k _ _ v)
  have N (v) (Y:cS ps∈j v) (V:∀ m y,y∈j v→eP ps 1 0 m y∈j v):j v=⊤ :=dQ as B _ (fun n _ y l=>by
    rw[vQ,mI,lK];exact(j v).sum_mem fun _ _=>(j v).smul_mem _ (V _ y l)) Y
  have Q:=N g H fun m=>strong_induction_on m fun m A y l=>by
   have w:(eP (p::ps) 1 0 m (g⊗ₜ[k]y):f)∈d:=bm m l
   rw[tO p ps 1 0 m g y,I,sum_univ_two] at w;dsimp only[p] at w
   simp only[show jR 1 1 0 g=0 by simpa[g,bC] using cO (R:=k) 1 1 0 1,
    show jR 1 1 1 g=g by simpa[g,bC] using cO (R:=k) 1 1 1 1,
    smul_zero,rP,sum_const_zero,zero_add] at w
   rw[sum_range_succ',show coeff 0 (eO a)=0 by simp[invShiftSeries],zero_smul,rP,
    add_zero] at w
   exact show(g⊗ₜ[k]eP ps 1 0 m y:f)∈d from add_sub_cancel_right (g⊗ₜ[k]eP ps 1 0 m
    y:f) _▸d.sub_mem w (d.sum_mem fun _ J=>d.smul_mem _ (A _ (by rw[mem_range] at J;omega) y l))
  have Z:=N i q fun m y l=>show(i⊗ₜ[k]eP ps 1 0 m y:f)∈d from add_sub_cancel_right (i
   ⊗ₜ[k]eP ps 1 0 m y:f) _▸d.sub_mem (O m y▸bm m l) (d.sum_mem fun _ _=>d.smul_mem _
    (Q▸mem_top:_∈j g))
  exact show d=⊤ from eq_top_iff'.mpr fun z:f=>TensorProduct.induction_on z d.zero_mem (fun v y=>by
    rw[uL v,add_tmul]
    exact d.add_mem (d.smul_mem (v 0) (Z▸mem_top:y∈j i)) (d.smul_mem (v 1) (Q▸mem_top : y∈j g)))
   fun _ _=>d.add_mem
private def gO (q : s5 k) : Prop:= ∀ U:Submodule k (aQ q).V,(uD (aQ q)) U→cS q∈U→U=⊤
private noncomputable def dU : ∀ z : s5 k, Iso (krRep k z.reverse) (aM (krRep k z))
 | [] => (jK (0:k)).symm.trans ((jL 0 0).trans (lC (jK (0 : k)).symm))
 | p :: z => ((List.reverse_cons (a:=p) (as:=z)▸bV
    (fun q : iR k => dH q.1.1 q.2) z.reverse [p]).trans
  ((dU z).tensor ((jF _).trans (jL p.1.1 p.2)))).trans (mH (dH p.1.1 p.2) (aQ z))
private lemma uO {ps qs : s5 k} (h : fA qs = fA ps) (f : (aQ ps).Hom (aQ qs)) :
 f.1 (cS ps) = kP qs (f.1 (cS ps)) (kO qs) • cS qs := by
 have a:fM qs (f.1 (cS ps))=0:=by
  simp only[fM,qI,zL,id_apply,←f.2,h,←map_smul,←map_sub];exact(zA f.1 (uN ps)).trans f.1.map_zero
 conv_lhs=>rw[sO qs (f.1 (cS ps))]
 rw[dZ (kO qs),←rZ]
 · intro i _ b;have c:=vO qs (f.1 (cS ps)) i;rw[a,map_zero,Pi.zero_apply] at c
   simp[(mul_eq_zero.mp c.symm).resolve_right (cast_ne_zero.mpr (mt (tN i).mp b))]
 · simp
private lemma vS {ps qs : s5 k} (hsp : fA qs = fA ps) (f : (aQ ps).Hom (aQ qs)) (d :
 kM f.1) (e : gO ps) : gO qs:=fun U g a=>by
 have ht:=e (U.comap f.1) (fun b _ c=>by change f.1 _∈U;rw[f.2];exact g b c)
  (by change f.1 _∈U;rw[uO hsp f];exact U.smul_mem _ a)
 exact eq_top_iff'.mpr fun y=>by obtain⟨x,rfl⟩:=d y;exact(ht▸trivial:x∈U.comap f.1)
private lemma gJ {ps : s5 k} (hcyc : gO ps) (f : Hom (krRep k ps)
 (krRep k ps)) : ∃ c : k, f.toLinearMap = c • LinearMap.id :=
 let c:=kP ps (f.1 (cS ps)) (kO ps)
 have hK:=hcyc (ker (f.1-c• .id)) (fun a _ b=>by
  change(f.1-c• .id) _=0 at b ⊢;simp only[qI,zL,id_apply] at b ⊢
  rw[f.2,sub_eq_zero.mp b,map_smul];exact sub_self _)
  (mem_ker.mpr (sub_eq_zero.mpr (uO rfl f)))
 ⟨c,zC fun x=>sub_eq_zero.mp (mem_ker.mp (hK.symm▸mem_top:x∈ker _))⟩
private abbrev cL (a : k) : iR k:=(⟨1,aB⟩,a)
/-- Interval `{1, ..., m}`. -/
def intervalJ (m : ℕ) : Set ℤ :=
  {j : ℤ | 1 ≤ j ∧ j ≤ (m : ℤ)}
private abbrev s6 := @intervalJ
/-- Index `1`. -/
def jOne {m : ℕ} (hm : 1 ≤ m) : intervalJ m :=
  ⟨1, le_rfl, Int.ofNat_le.mpr hm⟩
/-- Index `2`. -/
def jTwo {m : ℕ} (hm : 2 ≤ m) : intervalJ m :=
  ⟨2, Int.ofNat_le.mpr (Nat.le_succ 1), Int.ofNat_le.mpr hm⟩
/-- Index `3`. -/
def jThree : intervalJ 3 :=
  ⟨3, Int.ofNat_le.mpr (Nat.le_add_left 1 2), le_rfl⟩
private abbrev s9 := jThree
/-- Weight on `intervalJ 3`. -/
noncomputable def wt3 (d₁ d₂ d₃ : ℕ) : intervalJ 3 →₀ ℕ :=
  Finsupp.single (jOne (m := 3) (Nat.le_add_left 1 2)) d₁ +
    Finsupp.single (jTwo (m := 3) (Nat.le_succ 2)) d₂ +
    Finsupp.single jThree d₃
/-- Weight degree. -/
def wtDeg {J : Set ℤ} (d : J →₀ ℕ) : ℕ :=
  d.sum fun _ n => n
/-- Degree partial order. -/
abbrev degPartialOrder (J : Set ℤ) : PartialOrder (J →₀ ℕ) where
  le := fun d₁ d₂ => d₁ = d₂ ∨ wtDeg d₁ < wtDeg d₂
  lt := fun d₁ d₂ => wtDeg d₁ < wtDeg d₂
  le_refl := fun _ => Or.inl rfl
  le_trans := fun _ _ _ h₁ h₂ =>
    h₁.elim (fun e => e ▸ h₂) fun l₁ =>
      Or.inr (h₂.elim (fun e => e ▸ l₁) (Nat.lt_trans l₁))
  lt_iff_le_not_ge := fun _ _ =>
    ⟨fun h => ⟨Or.inr h, fun hg => hg.elim (fun e => Nat.lt_irrefl _ (e ▸ h))
      (fun l => Nat.lt_asymm h l)⟩,
     fun ⟨hle, hnge⟩ => hle.elim (fun e => absurd (Or.inl e.symm) hnge) id⟩
  le_antisymm := fun _ _ h₁ h₂ =>
    h₁.elim id fun l₁ => h₂.elim Eq.symm fun l₂ => absurd (Nat.lt_trans l₁ l₂) (Nat.lt_irrefl _)
/-- Head KR list. -/
def krOfTriple (k : Type u) [Field k] (d₁ d₂ d₃ : ℕ) : KRList k :=
  let s30 : {r : ℕ // 1 ≤ r} × k := (⟨3, Nat.le_add_left 1 2⟩, 0)
  let s21 : {r : ℕ // 1 ≤ r} × k := (⟨2, Nat.le_succ 1⟩, 1)
  let s20 : {r : ℕ // 1 ≤ r} × k := (⟨2, Nat.le_succ 1⟩, 0)
  let s12 : {r : ℕ // 1 ≤ r} × k := (⟨1, le_rfl⟩, 2)
  let s11 : {r : ℕ // 1 ≤ r} × k := (⟨1, le_rfl⟩, 1)
  let s10 : {r : ℕ // 1 ≤ r} × k := (⟨1, le_rfl⟩, 0)
  if d₂ ≤ min d₁ d₃ then
    List.replicate d₂ s30 ++ List.replicate (d₃ - d₂) s12 ++ List.replicate (d₁ - d₂) s10
  else if d₁ ≤ d₂ ∧ d₂ ≤ d₃ then
    List.replicate d₁ s30 ++ List.replicate (d₂ - d₁) s21 ++ List.replicate (d₃ - d₂) s12
  else if d₃ ≤ d₂ ∧ d₂ ≤ d₁ then
    List.replicate d₃ s30 ++ List.replicate (d₂ - d₃) s20 ++ List.replicate (d₁ - d₂) s10
  else if d₁ ≤ d₃ then
    List.replicate d₁ s30 ++ List.replicate (d₃ - d₁) s21 ++ List.replicate (d₂ - d₃) s11
  else
    List.replicate d₃ s30 ++ List.replicate (d₁ - d₃) s20 ++ List.replicate (d₂ - d₁) s11
/-- Simple head module `L(d)`. -/
noncomputable def headRepJ (k : Type u) [Field k] [CharZero k] {m : ℕ}
    (d : intervalJ m →₀ ℕ) : BialgRep k (YangianBialg k) k :=
  krRep k (krOfTriple k
    (if h1 : 1 ≤ m then d (jOne h1) else 0)
    (if h2 : 2 ≤ m then d (jTwo h2) else 0)
    (if h3 : 3 ≤ m then d ⟨3, Int.ofNat_le.mpr (Nat.le_add_left 1 2), Int.ofNat_le.mpr h3⟩ else 0))
private abbrev iX:=s6
private abbrev lE (a b c : ℕ):=krOfTriple k a b c
private noncomputable abbrev lQ {m : ℕ} (d : iX m →₀ ℕ):=headRepJ k d
private abbrev iS (a : k) : iR k:=(⟨2,le_succ 1⟩,a)
private abbrev kC : iR k:=(⟨3,fL 1 2⟩,0)
private def gC (p q : {r : ℕ // 1 ≤ r} × k) : Prop :=
 Nonempty (Iso ((dH p.1.1 p.2).tensor (dH q.1.1 q.2)) ((dH q.1.1 q.2).tensor (dH p.1.1 p.2)))
private noncomputable def uP (r : ℕ) (a c : k) (d : 1 + (a + ((r - 1 : ℕ) : k) - c) ≠ 0 := by
  norm_num) (b : a + ((r - 1 : ℕ) : k) - c - r ≠ 0 := by norm_num) :
 ((dH r a).tensor (dI c)).Iso ((dI c).tensor (dH r a)) :=tM r a c (.mk0 _ d) (.mk0 _ b)
private lemma kQ (r : ℕ) (a c : k) (hr : 1 ≤ r := by omega)
 (d : 1 + (a + ((r - 1 : ℕ) : k) - c) ≠ 0 := by norm_num)
 (b : a + ((r - 1 : ℕ) : k) - c - r ≠ 0 := by norm_num) :
 gC (⟨r, hr⟩, a) (⟨1, aB⟩, c):=⟨uP r a c d b⟩
private lemma oC {u v : s5 k} (h : u.Perm v) (c : ∀ p ∈ u, ∀ q ∈ u, gC p q) :
 Nonempty (Iso (krRep k u) (krRep k v)) := by
 induction h with
 | nil=>exact⟨.refl _⟩
 | cons _ _ b=>exact⟨(Iso.refl _).tensor (pA (b fun p a q g=>
   c p (mem_cons_of_mem _ a) q (mem_cons_of_mem _ g)))⟩
 | swap x y=>
  rcases c y (by simp) x (by simp) with⟨e⟩
  exact⟨((cX _ _ _).symm.trans (e.tensor (.refl _))).trans (cX _ _ _)⟩
 | trans a _ f d=>
  exact⟨(pA (f c)).trans (pA (d fun p h q h'=>c p (a.symm.subset h) q (a.symm.subset h')))⟩
private def cU (k : Type u) [Field k] (a b c : ℕ) : s5 k :=
 zQ c (⟨1,aB⟩,(2:k))++zQ b (⟨1,aB⟩,(1:k))++zQ a (⟨1,aB⟩,(0:k))
private abbrev mV (a b c : ℕ):=cU k a b c
private lemma fC (a b c : ℕ) : gO (cU k a b c) := by
 let d:=zQ c 2++(zQ b 1++zQ a 0)
 suffices gO ((d.map (Nat.cast:ℕ→k)).map cL) by simpa[d,cL,cU]
 exact fun U e=>dQ _ (List.Pairwise.map _ (fun {x y} (h:y≤x) f=>by
  have:(x:ℤ)-y+1=0:=by exact_mod_cast f
  omega) (by
  simp only[d,pairwise_append,List.pairwise_replicate,mem_append,mem_replicate]
  exact⟨by simp,⟨by simp,by simp,by rintro _ ⟨_,rfl⟩ _ ⟨_,rfl⟩;omega⟩,
   by rintro _ ⟨_,rfl⟩ _ (⟨_,rfl⟩ | ⟨_,rfl⟩)<;>omega⟩)) U fun _ _ _=>e _
private noncomputable def qU (z u q : s5 k) : (aQ (z ++ u ++ q)).Iso ((aQ z).tensor ((aQ
 u).tensor (aQ q))) :=
 let a:=bV fun p:iR k=>dH p.1.1 p.2
 (jE z u q▸a z (u++q)).trans ((Iso.refl _).tensor (a u q))
private noncomputable def uQ (z q : s5 k) {u v : s5 k} (e : (aQ u).Iso (aQ v)) : (aQ (z ++
 u ++ q)).Iso (aQ (z ++ v ++ q)) :=
 (qU z u q).trans (((Iso.refl _).tensor (e.tensor (.refl _))).trans (qU z v q).symm)
private lemma sQ {ks ps qs : s5 k} (h : jU (aQ ks) (aQ ps) (aQ qs)) (b a : s5 k) :
 jU (aQ (b ++ ks ++ a)) (aQ (b ++ ps ++ a)) (aQ (b ++ qs ++ a)) :=
 uH (vH (vH h (aQ a)).2 (aQ b)).1 (qU b ks a) (qU b ps a).symm (qU b qs a).symm
private noncomputable def sR (p q : iR k) : (aQ [p, q]).Iso ((dH p.1.1 p.2).tensor (dH
 q.1.1 q.2)):=(Iso.refl _).tensor (jF (dH q.1.1 q.2))
private lemma qV (a : k) : jU (aQ []) (aQ [cL (a + 1), cL a]) (aQ [iS a]) :=
 let⟨c,b,p,q,r,s,_⟩:=wE a
 uH ⟨c,b,p,q,r,s⟩ (.refl _) (sR (cL (a+1)) (cL a)).symm (jF (dH 2 a)).symm
private lemma vT : jU (aQ [cL (2 : k)]) (aQ [iS 1, cL 0]) (aQ [kC]):=uH
 (wN (k:=k)) (jF _) (sR (iS 1) (cL 0)).symm (jF _).symm
private lemma vU : ∃ f : (aQ [cL (2 : k), cL 1, cL 0]).Hom (aQ [kC]), kM f.1 := by
 have a:=sQ (qV (1:k)) [] [cL 0];rw[nil_append,nil_append,show(1:k)+1=2 by norm_num] at a
 rcases a with⟨_,d,_,g,_⟩
 have b:=vT (k:=k);rcases b with⟨_,c,_,e,_⟩
 exact⟨jT c d,e.comp g⟩
private lemma sT {a : k} (Y : a = 0 ∨ a = 1) : gC (kC (k := k)) (iS a) := by
 have Z (c:k) (h:c=0∨c=1∨c=2):∃ Q:((dH 3 0).tensor (dI c)).Iso ((dI
  c).tensor (dH 3 0)),Q.1.toLinearMap=cA k 3 0 c:=
  ⟨uP 3 0 c (by rcases h with rfl | rfl | rfl<;>norm_num)
   (by rcases h with rfl | rfl | rfl<;>norm_num),rfl⟩
 obtain⟨F,V⟩:=Z (a+1) (by rcases Y with rfl | rfl<;>norm_num)
 obtain⟨G,W⟩:=Z a (Y.imp id .inl)
 let B:=((cX _ _ _).symm.trans (F.tensor (.refl _))).trans ((cX _ _ _).trans (((Iso.refl
  _).tensor G).trans (cX _ _ _).symm))
 rcases wE a with⟨i,g,r,j,o,E,n⟩
 let v {M:gU k} : M.Hom M:=⟨.id,fun _ _=>rfl⟩
 let l:(aQ [kC]).Hom _:=nZ v i;let d:=nZ (A:=dH 3 0) v g
 have p:kM d.1:=oX surjective_id j
 obtain⟨S,H⟩:=i.1.exists_leftInverse_of_injective (ker_eq_bot.mpr r)
 have w:jG l.1:=LeftInverse.injective (zD (ext' fun x y=>zA (x⊗ₜ[k] ·) (zD H y)
  : lL .id S∘ₗl.1= .id))
 let q:=jT (nZ g v) (iV B);let K:(aQ [kC]).Hom _:=jT q l
 rcases vU (k:=k) with⟨U,I⟩
 have ht:=vS (ps:=[cL (2:k),cL 1,cL 0]) (qs:=[kC]) rfl U I (by simpa[cU,cL] using fC (k:=k) 1 1 1)
  (ker K.1) (oU K) (mem_ker.mpr (by
   let D:(gT k⊗[k]gT k)→ₗ[k]Fin 3→k:=g.1;let L:gT k⊗[k]gT k:=i.1 (1:k)
   let t:=lL D (.id:(Fin 4→k)→ₗ[k]_)
   have T:D (Pi.single 1 1⊗ₜ[k]Pi.single 0 1)=D (Pi.single 0 1⊗ₜ[k]Pi.single 1 1):=
    sub_eq_zero.mp ((D.map_sub ..).symm.trans (n▸zD o (1:k)))
   let s:((Fin 4→k)⊗[k](gT k⊗[k]gT k))→ₗ[k]((gT k⊗[k]gT k)⊗[k](Fin 4→k)):=B.1.toLinearMap
   have P (x:Fin 4→k) (y z:gT k):s (x⊗ₜ[k](y⊗ₜ[k]z))=(qJ k _ _ _).symm (lL
    .id (cA k 3 0 a) (qJ k _ _ _ (cA k 3 0 (a+1) (x⊗ₜ[k]y)⊗ₜ[k]z))):=by
    dsimp only[s,B,cX,Iso.trans,Iso.symm,Iso.tensor,Iso.refl,cX,
     LinearEquiv.trans_apply,LinearEquiv.refl_toLinearMap,LinearEquiv.coe_toLinearMap]
    simp only[←V,←W];rfl
   change t (s ((bC 0:Fin 4→k)⊗ₜ[k]L))=0
   rw[show L=(bC 1:gT k)⊗ₜ[k](bC 0:gT k)-(bC 0:gT k)⊗ₜ[k](bC 1:gT k) from n,
    tmul_sub,map_sub s,map_sub t,P,P,←sub_eq_zero]
   simp[t,bC,mF (R:=k) 3 0,add_tmul,←smul_tmul',tmul_add,T,smul_smul]
   module))
 have O:=qK d.1;rw[range_eq_top.mpr p,finrank_top] at O
 have z:range l.1=ker d.1:=eq_of_le_of_finrank_eq
  (by rintro _ ⟨z,rfl⟩;exact show d.1 (l.1 z)=0 from zD (ext' fun x y=>
   (zA (x⊗ₜ[k] ·) (zD o y)).trans (q0 _ x):d.1∘ₗl.1=0) z)
  ((finrank_range_of_inj w).trans (Nat.add_left_cancel (O.trans (show finrank k ((Fin 4→k) ⊗[k]
   (gT k⊗[k]gT k))= finrank k ((Fin 4→k)⊗[k](Fin 3→k))+finrank k ((Fin 4→k)⊗[k]k) by simp))).symm)
 let eq:=d.1.quotKerEquivOfSurjective p
 let f:=((ker d.1).liftQ q.1 (z▸by
  rintro _ ⟨x,rfl⟩;exact(ht▸trivial:x∈ker K.1)))∘ₗeq.symm.toLinearMap
 have J (m):f (d.1 m)=q.1 m:=by
  rw[lW,LinearEquiv.coe_toLinearMap,show eq.symm (d.1 m)=(ker d.1).mkQ m
   from eq.injective (show eq _=eq ((ker d.1).mkQ m) from eq.apply_symm_apply (d.1 m))];rfl
 have N:kM f:=fun z=>let⟨m,e⟩:=((oX j surjective_id).comp B.1.surjective) z;⟨d.1 m,e▸J m⟩
 exact⟨⟨ofBijective f ⟨(uC (show finrank k ((Fin 4→k)⊗[k](Fin 3→k))=
  finrank k ((Fin 3→k)⊗[k](Fin 4→k)) by simp[mul_comm])).mpr N,N⟩,
  fun b y=>by
   obtain⟨m,rfl⟩:=p y;change f _=((dH 2 a).tensor (dH 3 0)).act b (f (d.1 m));rw[←d.2,J,q.2,J]⟩⟩
private lemma jM (a b c : ℕ) : ∀ p ∈ krOfTriple k a b c, ∀ q ∈ krOfTriple k a b c, gC p q := by
 have d {x y z:iR k} (o:gC x y) (t:gC x z) (l:gC y z) {a b c p q} (j:p∈ zQ a x++zQ b y++zQ c z)
  (i:q∈zQ a x++zQ b y++zQ c z):gC p q:=by
  have f {u v:iR k} : gC u v→gC v u:=fun⟨e⟩=>⟨e.symm⟩
  have g {w} (h:w∈zQ a x++zQ b y++zQ c z):w=x∨w=y∨w=z:=by
   simp only[mem_append,mem_replicate] at h;tauto
  rcases g j with rfl | rfl | rfl<;>rcases g i with rfl | rfl | rfl
  exacts[⟨.refl _⟩,o,t,f o,⟨.refl _⟩,l,f t,f l,⟨.refl _⟩]
 unfold krOfTriple;dsimp only;split_ifs<;>intro _ p _ q
 exacts[d (kQ 3 0 2) (kQ 3 0 0) (kQ 1 2 0) p q,d (sT (.inr rfl)) (kQ 3 0 2) (kQ 2 1 2) p q,
  d (sT (.inl rfl)) (kQ 3 0 0) (kQ 2 0 0) p q,d (sT (.inr rfl)) (kQ 3 0 1) (kQ 2 1 1) p q,
  d (sT (.inl rfl)) (kQ 3 0 1) (kQ 2 0 1) p q]
private def oD (m : ℕ) (ps : s5 k) : Prop:= ∀ p∈ps,p=cL 0∧1≤m∨(p=cL 1∨p=
 iS 0)∧2≤m∨(p=cL 2∨p=iS 1∨p=kC)∧3≤m
private def lR (m : ℕ) (q z : s5 k) : Prop:=fA z=fA q∧(∃ f:(aQ q).Hom (aQ z),kM f.1)∧
 ∃ a:List (s5 k),(∀ r∈a,oD m r∧fA r<fA q)∧∀ S,S.IsSimple→(aQ q).jhMult
 S=(aQ z).jhMult S+(a.map fun r=>(aQ r).jhMult S).sum
omit [Field k] [CharZero k] in
private lemma qW (a b : s5 k) : fA (a ++ b) = fA a + fA b := by
 induction a with | nil=>simp[aZ] | cons _ _ c=>simp[aZ,c,add_assoc]
private noncomputable def gD (a b c : ℕ) : Iso (krRep k (krOfTriple k a b c)) (aM (krRep
 k (krOfTriple k a b c))):=(pA (oC (List.reverse_perm _).symm (jM a b c))).trans (dU _)
/-- Finite Hernandez-Leclerc category. -/
def yangianCat (k : Type u) [Field k] [CharZero k] (m : ℕ)
    (M : BialgRep k (YangianBialg k) k) : Prop :=
  Module.Finite k M.V ∧
  ∀ S : BialgRep k (YangianBialg k) k, S.IsSimple → M.jhMult S ≠ 0 →
    ∃ d : intervalJ m →₀ ℕ, Nonempty (BialgRep.Iso S (headRepJ k d))
private abbrev t6 := @yangianCat
/-- Generator module. -/
noncomputable def yangianGen (k : Type u) [Field k] [CharZero k] {m : ℕ} (j : intervalJ m) :
    BialgRep k (YangianBialg k) k :=
  fundRep k k (((j : ℤ) - 1 : ℤ) : k)
private noncomputable abbrev tC := @yangianGen
private abbrev mW {m : ℕ} (j : iX m) : iR k:=cL (((j : ℤ)-1 : ℤ):k)
private def bG {m : ℕ} (d : s6 m →₀ ℕ) : ℕ × ℕ × ℕ :=
 (if c:1≤m then d (jOne c) else 0,if b:2≤m then d (jTwo b) else 0,
  if a:3≤m then d ⟨3,by omega,ofNat_le.mpr a⟩ else 0)
private abbrev fJ {m : ℕ} (d : iX m →₀ ℕ):=bG d
private lemma eI {m : ℕ} (hm : m ≤ 3) (j : s6 m) : (∃ h1 : 1 ≤ m, j = jOne h1) ∨
 (∃ h2 : 2 ≤ m, j = jTwo h2) ∨ (∃ h3 : 3 ≤ m, j = ⟨3, by omega, ofNat_le.mpr h3⟩) := by
 rcases j with⟨v,_,_⟩;rcases(show v=1∨v=2∨v=3 by omega) with rfl | rfl | rfl
 exacts[.inl ⟨by omega,rfl⟩,.inr (.inl ⟨by omega,rfl⟩),.inr (.inr ⟨by omega,rfl⟩)]
private lemma hG {m : ℕ} (hm : m ≤ 3) (d : s6 m →₀ ℕ) :
 wtDeg d = (bG d).1 + (bG d).2.1 + (bG d).2.2 := by
 rw[wtDeg,Finsupp.sum,sum_subset (s₂:=(if c:1≤m then {jOne c} else ∅) ∪
  (if b:2≤m then {jTwo b} else ∅) ∪
  (if a:3≤m then {(⟨3,by omega,ofNat_le.mpr a⟩:iX m)} else ∅))
  (fun j _=>by rcases eI hm j with⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩<;>simp[h])
  fun _ _=>Finsupp.notMem_support_iff.mp]
 rcases(show m=0∨m=1∨m=2∨m=3 by omega) with rfl | rfl | rfl | rfl<;>
  simp[bG,jOne,jTwo,zT,add_assoc]
omit [CharZero k] in
private lemma hN {m : ℕ} (hm : m ≤ 3) (d : s6 m →₀ ℕ) : (stdSeq d).map (fun j : s6 m => ((⟨1, aB⟩ :
 {r : ℕ // 1 ≤ r}), (((j : ℤ) - 1 : ℤ) : k))) = cU k (bG d).1 (bG d).2.1 (bG d).2.2 := by
 let r (a b:iX m):=(b:ℤ)≤a;have:IsTrans _ r:=⟨fun _ _ _ a b=>b.trans a⟩
 have z (a b:iX m):r a b→ r b a→a=b:=fun u v=>zH (le_antisymm v u)
 have:Std.Antisymm r:=⟨z⟩;have:Std.Total r:=⟨fun a b=>le_total (b:ℤ) a⟩
 let s (v:ℕ):List (iX m):=if h:1≤v∧v≤m then
  let j:iX m:=⟨v,ofNat_le.mpr h.1,ofNat_le.mpr h.2⟩;if d j=0 then [] else [j] else []
 have f (v) (g:1≤v) (j:iX m):j∈s v↔(j:ℤ)=v∧d j≠0:=by
  dsimp only[s];split_ifs with h o
  exacts[⟨by simp,fun⟨e,n⟩=>(n ((zH e:j=⟨v,ofNat_le.mpr h.1,ofNat_le.mpr h.2⟩)▸o)).elim⟩,
   ⟨fun x=>by cases List.mem_singleton.mp x;exact⟨rfl,o⟩,fun e=>List.mem_singleton.mpr
    (zH e.1)⟩,
   ⟨by simp,fun⟨e,_⟩=>(h ⟨g,by have:=j.2.2;omega⟩).elim⟩]
 have t (v):(s v).Nodup∧(s v).Pairwise r:=by dsimp only[s];split_ifs<;>simp
 have A {u v:List (iX m)} (a:u.Nodup∧u.Pairwise r) (b:v.Nodup∧v.Pairwise r) (h:∀ x∈
  u,∀ y∈v,(y:ℤ)<x):(u++v).Nodup∧(u++v).Pairwise r:=
  ⟨List.nodup_append.mpr ⟨a.1,b.1,fun _ p _ q e=>(h _ p _ (e▸q)).ne rfl⟩,pairwise_append.mpr
   ⟨a.2,b.2,fun _ p _ q=>(h _ p _ q).le⟩⟩
 have l:=le_succ 1;have i:=fL 1 2;let c:=s 3++s 2++s 1
 obtain⟨D,B⟩:=A (A (t 3) (t 2) fun _ a _ b=>by simp only[f 3 i,f 2 l] at a b;omega)
  (t 1) fun _ a _ b=>by simp only[mem_append,f 3 i,f 2 l,f 1 aB] at a b;omega
 rw[stdSeq,((List.perm_ext_iff_of_nodup (d.support.sort_nodup r) D).mpr fun j=>
  ((mem_sort r).trans mem_support_iff).trans (by
   have:=j.2.1;have:=j.2.2
   simp only[mem_append,f 3 i,f 2 l,f 1 aB];constructor<;>omega)).eq_of_pairwise
  (fun _ _ _ _=>z _ _) (d.support.pairwise_sort r) B]
 have w (v:ℕ) (g:1≤v) (a:k) (E:(((v:ℤ)-1:ℤ):k)=a:=by norm_num):((s
  v).flatMap fun x=>zQ (d x) x).map (mW (k:=k))=
  zQ (if h:v≤m then d ⟨v,ofNat_le.mpr g,ofNat_le.mpr h⟩ else 0) (cL a):=by
  dsimp only[s];by_cases h:v≤m<;>simp only[g,h,p7,p9,↓reduceDIte]
  · split_ifs with o;exacts[by simp[o],by simp[mW,cL,E]]
  · simp
 simp only[List.flatMap_append,map_append,cU,bG,jOne,jTwo]
 exact mG _ (mG _ (w 3 i 2) (w 2 l 1)) (w 1 aB 0)
private lemma tP {m : ℕ} : ∀ ε : List (iX m), sC (tC k) ε = aQ (ε.map (mW (k := k)))
 | [] => rfl | j::ε=>zA ((tC k j).tensor ·) (tP ε)
private noncomputable def iC {m : ℕ} (hm : m ≤ 3) (d : s6 m →₀ ℕ) : Iso (sC
 (tC k) (stdSeq d)) (krRep k (cU k (bG d).1 (bG d).2.1 (bG d).2.2)) :=
 ((tP (k:=k) (stdSeq d)).trans (zA (krRep k) (hN (k:=k) hm d)))▸ .refl _
private lemma dK {m : ℕ} (hm : m ≤ 3) (ε : List (s6 m)) (S : r8 k (sV k) k) (G : S.IsSimple) : (sC
 (tC k) ε).jhMult S = (sC (tC k) (stdSeq (seqWeight ε))).jhMult S := by
 have _:=hm;let F:=List.map (mW (k:=k) (m:=m));have d (p) (i j:iX m) (t) (hj:(j:ℤ)=i+1) :
  (aQ (F (p++i::j::t))).jhMult S=(aQ (F (p++j::i::t))).jhMult S:=by
  let a:k:=(((i:ℤ)-1:ℤ):k)
  have s':jU (aQ [iS a]) (aQ [cL a,cL (a+1)]) (aQ []):=uH (vK (qV a))
   (dU [_]) (dU [_,_]).symm (dU []).symm
  simpa only[F,mW,map_append,qQ,show(((j:ℤ)-1:ℤ):k)=a+1 by simp[a,hj],
   jE,cons_append,nil_append] using(tJ (sQ s' (F p) (F t)) S G).trans ((add_comm
    ..).trans (tJ (sQ (qV a) (F p) (F t)) S G).symm)
 have s {u v} (h:u.Perm v):∀ p,(aQ (F (p++u))).jhMult S=(aQ (F (p++v))).jhMult S:=by
  induction h with
  | nil=>exact fun _=>rfl
  | @cons x _ _ _ b=>exact fun p=>by simpa[jE] using b (p++[x])
  | trans _ _ q o=>exact fun p=>(q p).trans (o p)
  | swap j i=>
   intro p;have:=i.2.1;have:=i.2.2;have:=j.2.1;have:=j.2.2
   rcases(show(i:ℤ)=j∨(j:ℤ)=i+1∨(i:ℤ)=j+1∨ (i:ℤ)-j+1≠0∧(i:ℤ)-j-1≠0 by omega) with h | h | h | ⟨B,A⟩
   exacts[by rw[zH h],d p i j _ h,(d p j i _ h).symm,by
    have c {z:ℤ} {x:k} (f:z≠0) (e:(z:k)=x) (h:x=0):=f (Int.cast_eq_zero (α:=k).mp (e.trans h))
    simpa only[F,mW,map_append,qQ,jE,cons_append,nil_append] using mQ (uQ (F p)
     (F _) ((sR (cL _) (cL _)).trans
      ((uP 1 _ _ (c B (by push_cast;ring)) (c A (by push_cast;ring))).trans
      (sR (cL _) (cL _)).symm))) (.refl S)]
 rw[tP,tP];refine s ?_ [];classical refine List.perm_iff_count.mpr fun j=>?_
 have E (u:List (iX m)):u.count j=seqWeight u j:=by
  induction u with
  | nil=>simp[seqWeight]
  | cons x _ b=>
   rw[seqWeight,List.foldr_cons,r1,List.count_cons,b]
   dsimp only[seqWeight];rcases eq_or_ne x j with rfl | h
   exacts[by simp[add_comm],by simp[h,beq_eq_false_iff_ne.mpr h]]
 have D (l:List (iX m)):l.Nodup→(j∈l↔seqWeight ε j≠0)→
  (l.flatMap fun x=>zQ (seqWeight ε x) x).count j=seqWeight ε j:=by
  induction l with
  | nil=>exact fun _ g=>(Classical.not_not.mp (mt g.mpr List.not_mem_nil)).symm
  | cons _ _ b=>
   intro w g;rcases List.nodup_cons.mp w with⟨r,n⟩
   simp only[List.flatMap_cons,List.count_append,List.count_replicate,beq_iff_eq]
   split_ifs with h
   · subst h;simp only[add_eq_left,List.count_eq_zero,List.mem_flatMap,mem_replicate]
     rintro⟨_,y,_,rfl⟩;exact r y
   · exact Nat.zero_add _▸b n (by simpa[Ne.symm h] using g)
 exact(E ε).trans (D _ ((seqWeight ε).support.sort_nodup _) ((mem_sort _).trans
  mem_support_iff)).symm
private lemma uR {m : ℕ} (d : iX m →₀ ℕ) : lR m (mV (k := k) (fJ d).1 (fJ d).2.1 (fJ
 d).2.2) (lE (k := k) (fJ d).1 (fJ d).2.1 (fJ d).2.2) := by
 have g {a b c:s5 k} : lR m a b→lR m b c→lR m a c:=by
  rintro⟨O,⟨f1,W⟩,f,l1,Z⟩ ⟨I,⟨f2,V⟩,U,l2,Y⟩
  exact⟨I.trans O,⟨jT f2 f1,V.comp W⟩,U++f,fun r h=>(mem_append.mp h).elim (fun h=>⟨(l2
   r h).1,O▸(l2 r h).2⟩) (l1 r),fun S F=>by rw[Z S F,Y S F,map_append,List.sum_append,kG]⟩
 have J {a b:s5 k} (s:fA b=fA a) (e:(aQ a).Iso (aQ b)):lR m a b:=
  ⟨s,⟨iV e,e.1.surjective⟩,[],by simp,fun S _=>by simp[mQ e (.refl S)]⟩
 have B {a b:s5 k} (h:a=b):lR m a b:=h▸J rfl (.refl _)
 have P {w u v:s5 k} (p t) (hs:jU (aQ w) (aQ u) (aQ v)) (E:fA v=fA u) (lt :
  fA w<fA u) (hl:oD m (p++w++t)):lR m (p++u++t) (p++v++t):=
  let s:=sQ hs p t;let⟨_,T,_,G,_⟩:=s
  ⟨by simp[qW,E],⟨T,G⟩,[p++w++t],fun _ h=>List.mem_singleton.mp h▸
   ⟨hl,by simp[qW];omega⟩,fun S F=>by simpa[jE,add_comm] using tJ s S F⟩
 have M (q:iR k) (u:s5 k):(∀ p∈u,gC q p)→(aQ (u++[q])).Iso (aQ (q::u)):=by
  induction u with
  | nil=>exact fun _=> .refl _
  | cons _ _ K=>
   exact fun i=>((Iso.refl _).tensor (K fun _ h=>i _ (mem_cons_of_mem _ h))).trans (((cX _
    _ _).symm.trans ((pA (i _ (mem_cons_self ..))).symm.tensor (.refl _))).trans (cX _ _ _))
 have D (p u:s5 k) (q:iR k) (t:s5 k) (i:∀ x∈u,gC q x):lR m (p++(u++q::t)) (p++(q::(u++t)))∧
  lR m (p++(q::(u++t))) (p++(u++q::t)):=
  have E:fA (p++(q::u)++t)=fA (p++(u++[q])++t):=by
   simp[fA,qW,aZ];omega
  ⟨by simpa[jE] using J E (uQ p t (M q u i)),by simpa[jE] using J E.symm (uQ p t (M q u i).symm)⟩
 suffices ∀ N a b c,a+b+c=N→(b≠0→2≤m)→(c≠0→3≤m)→ ∀ p,oD m p→lR m (p++mV a b c) (p++lE a b c) by
  simpa using this _ _ _ _ rfl (by dsimp[fJ,bG];split_ifs with h<;>simp[h])
   (by dsimp[fJ,bG];split_ifs with h<;>simp[h]) [] fun _ h=>nomatch h
 intro N;refine strong_induction_on N fun N K a b c _ g2 R p hp=>?_
 rcases b with _ | b;· exact B (by simp[cU,krOfTriple])
 have Q:=g2 b.succ_ne_zero
 have j {v:s5 k} (h:∀ x∈v,x=cL 0∨x=cL 1∨x=iS 0∨c≠0∧(x=cL 2∨x =iS 1∨x=kC)):oD m (p++v):=fun _ x=>
  (mem_append.mp x).elim (hp _) fun x=>by
   rcases h _ x with rfl | rfl | rfl | ⟨i,rfl | rfl | rfl⟩<;>
    simp[Q,show 1≤m by omega];all_goals norm_num[R i]
 have L (x y:k) (e:x+1=y) (u v:s5 k) (h:oD m (u++v)) : lR m (u++(cL y::cL x::v)) (u++(iS x::v)):=by
  simpa[e,jE] using P u v (qV x) rfl Nat.zero_lt_two (by simpa[jE] using h)
 have H (x z) (q:iR k) (hq:oD m (p++[q])) (lt:x+b+z<N) (hz:z≤c) (hk:q:: lE x b z=lE a (b+1) c) :
  lR m (p++(q::(zQ z (cL 2)++(zQ b (cL 1)++zQ x (cL 0))))) (p++lE a (b+1) c):=by
  simpa[cU,cL,jE] using g (K _ lt x b z rfl (fun _=>Q) (fun _=>R (by omega))
   (p++[q]) hq) (B (by simpa[jE] using zA (p++ ·) hk))
 have A {n} {x q:iR k} (h:gC q x):∀ y∈zQ n x,gC q y:=fun _ y=>(mem_replicate.mp y).2▸h
 let f (n) (x:k):=zQ n (cL x)
 have o (x z q:ℕ) (h:x=0∧q=1∨z=0∧q=0):iS (q:k)::lE (k:=k) x b z=
  lE (if q=0 then x+1 else 0) (b+1) (if q=0 then 0 else z+1):=by
  rcases eq_or_ne b 0 with rfl | _
  · rcases h with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp[lE,krOfTriple,iS]
  have u {t} (y:iR k) (l):y::(zQ t y++l)=zQ (t+1) y++l:=by
   dsimp only[zQ];rw[oZ,cons_append]
  rcases h with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>
   simp only[zR,↓reduceIte,lE,krOfTriple,iS,Nat.sub_zero,add_sub_add_right,
    List.replicate_zero,nil_append,Nat.cast_zero,cast_one]<;>
   split_ifs<;>first | omega | exact u .. | (rw[show x=0 by omega];simp)
 rcases c with _ | c
 · rcases a with _ | a;· exact B (by simp[cU,krOfTriple])
   have e0:lR m (p++f b 1++(cL 1::cL 0::f a 0)) (p++f b 1++(iS 0::f a 0)):=
    L 0 1 (zero_add 1) _ _ (by simpa[jE] using j fun _ h=>by simp[f] at h;tauto)
   exact g (B (by
    unfold mV cU zQ
    rw[List.replicate_zero,nil_append,List.replicate_succ' (n:=b),oZ (n:=a)]))
    (g (by simpa[f,zQ,cL,jE] using e0)
     (g (D p (f b 1) (iS 0) (f a 0) (A (kQ 2 0 1))).1 (by
      simpa[f] using H a 0 (iS 0) (j (by simp)) (by omega) aB
       (by simpa using o a 0 0 (.inr ⟨rfl,rfl⟩)))))
 have u1 (n):lR m (p++mV n (b+1) (c+1)) (p++(f c 2++iS 1::(f b 1++f n 0))):=
  let h2:=L 1 2 (by norm_num) (p++f c 2) (f b 1++f n 0)
   (by simpa[jE] using j fun _ h=>by simp[f] at h;tauto)
  g (B (by unfold mV cU zQ;rw[List.replicate_succ' (n:=c),oZ (n:=b)]))
   (by simpa[f,zQ,cL,jE] using h2)
 rcases a with _ | a
 · exact g (u1 0) (g (D p _ (iS 1) _ (A (kQ 2 1 2))).1 (by
    simpa[f,cL] using H 0 c (iS 1) (j (by simp)) (by omega) c.le_succ
     (by simpa using o 0 c 1 (.inl ⟨rfl,rfl⟩))))
 have I:=P (p++f c 2++f b 1) (f a 0) (vT (k:=k)) rfl (show 1<3 by omega)
  (by simpa[jE] using j fun _ h=>by simp[f] at h;have:=c.succ_ne_zero;tauto)
 have s3:=(D p (f c 2++f b 1) kC (f a 0) fun _ h=>(mem_append.mp h).elim (A (kQ 3 0 2)
  _) (A (kQ 3 0 1) _)).1
 exact g (u1 (a+1)) (g (by simpa[f,oZ,jE] using(D (p++f c 2) (f b 1) (iS 1) _ (A (kQ 2 1 1))).2)
   (g (by simpa[f,jE] using I) (g (by simpa[f,jE] using s3)
    (H a c kC (j (by simp)) (by omega) c.le_succ (by
     dsimp only[lE,krOfTriple,kC];split_ifs<;>first | omega |
      (simp only[add_sub_add_right];rw[oZ,cons_append,cons_append]))))))
private noncomputable instance wO (k : Type u) [Field k] [CharZero k] {m : ℕ} (d : s6 m
 →₀ ℕ) : Module.Finite k (headRepJ k d).V:=eE (k:=k) _
private lemma gE {m : ℕ} (d : s6 m →₀ ℕ) : (headRepJ k d).IsSimple := by
 set a:=lE (k:=k) (fJ d).1 (fJ d).2.1 (fJ d).2.2
 rcases uR (k:=k) d with⟨p,⟨f,z⟩,_⟩
 have o:=vS p f z (fC _ _ _)
 let b:=gD (k:=k) (fJ d).1 (fJ d).2.1 (fJ d).2.2
 refine⟨⟨⟨0,cS a,(wF a).symm⟩⟩,fun U l=>Classical.or_iff_not_imp_left.mpr fun j=>?_⟩
 obtain⟨x,e,g⟩:∃ x∈U,b.1 (cS a) x≠0:=qN fun h=>by
  obtain⟨r,t⟩:=U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain⟨x,s,x0⟩:=exists_mem_ne_zero_of_ne_bot j
  let q:=jT (sN (M:=(aQ a).subrep U l) ⟨U.subtype,fun _ _=>rfl⟩) (iV b)
  have c:=qK q.1
  rw[(range_eq_top (f:=q.1)).mpr fun w=>⟨b.1.symm (w.comp r),zC fun u=>
   show b.1 (b.1.symm _) u.1=w u by rw[b.1.apply_symm_apply];exact zA w (zD t u)⟩,
   o _ (oU q) (zC fun y=>not_not.mp fun n=>h ⟨y.1,y.2,n⟩),finrank_top,finrank_top] at c
  change finrank k (Dual k U)+finrank k (aQ a).V=finrank k (aQ a).V at c
  have:0<finrank k U:=(nY (R:=k)).mpr ⟨⟨0,⟨x,s⟩,Subtype.coe_ne_coe.mp x0.symm⟩⟩
  rw[mR] at c;omega
 refine o U l (vP l e fun A=>g ?_);rw[sO a x,map_sum,dZ (kO a)]
 · simp[show kP a x (kO a)=0 from A]
 · intro i _ v
   have c:(cI i:k)*b.1 (cS a) (eC a i)=0:=by
    rw[←a9,←map_smul,←fI,fM,qI,map_sub,←iJ (aQ a),←b.2]
    change b.1 ((aQ a).act _ (cS a)) _-_=0;simp[sub_eq_zero.mp (uN a),smul_eq_mul]
   simp[(mul_eq_zero.mp c).resolve_left (cast_ne_zero.mpr (mt (tN i).mp v))]
 · simp
private abbrev oE:= @gE
private lemma bH {m : ℕ} (hm : m ≤ 3) {a b : s6 m →₀ ℕ}
 (h : Nonempty (Iso (headRepJ k a) (headRepJ k b))) : a = b := by
 obtain⟨e⟩:=h;set l:=lE (k:=k) (fJ a).1 (fJ a).2.1 (fJ a).2.2
 set d:=lE (k:=k) (fJ b).1 (fJ b).2.1 (fJ b).2.2
 have r {p q:s5 k} (f:(aQ p).Iso (aQ q)):fA p≤fA q:=by
  obtain⟨i,O⟩:∃ i,kP q (f.1 (cS p)) i≠0:=qN fun h=>wF p (f.1.map_eq_zero_iff.mp
   ((kP q).map_eq_zero_iff.mp (funext fun i=>not_not.mp (not_exists.mp h i))))
  have o:=(vO q (f.1 (cS p)) i).symm
  rw[show fM q (f.1 (cS p))=(((fA p:k)-fA q)*(-1/2))•f.1 (cS p) by
   simp only[fM,qI,zL,id_apply,←f.2,sub_eq_zero.mp (uN p),map_smul,
    show algebraMap ℚ k (normCoeff 1)= -1/2 by unfold normCoeff;norm_num,←sub_smul,
    sub_mul],map_smul,bJ,a9,mul_comm] at o
  have:=Int.cast_injective (α:=k) (by push_cast;linear_combination -2*mul_right_cancel₀ O o
   : (((fA q:ℤ)-fA p:ℤ):k)=((2*(cI i:ℤ):ℤ):k));omega
 let c:=kP d (e.1 (cS l)) (kO d)
 have y:e.1 (cS l)=c•cS d:=uO (le_antisymm (r e.symm) (r e)) (iV e)
 have P:c≠0:=fun z=>wF l (e.1.map_eq_zero_iff.mp (by simp[y,z];rfl))
 have t (i:Fin 2) (F:s5 k→k⟦X⟧) (R:∀ q n,eP q i i n (cS q)=coeff n (F q)•cS q) :
  kA l*F l=kA d*F d:=PowerSeries.ext fun n=>mul_right_cancel₀ P (by
  have H (q):(aQ q).act (gB i i n) (cS q)=coeff n (kA q*F q)•cS q:=by
   simp only[vQ,oB,mI,lK,zL,R,kS,←sum_smul]
  let eL:(aQ l).V→ₗ[k](aQ d).V:=e.1.toLinearMap
  have o:eL (coeff n (kA l*F l)•cS l)=c•coeff n (kA d*F d)•cS d:=by
   rw[←H];exact(e.2 (gB i i n) (cS l)).trans (by
    change(aQ d).act _ _=_;rw[y,map_smul,H])
  rw[eL.map_smul,show eL (cS l)=_ from y] at o
  simpa[rZ d,eD,mul_comm c] using zB (zA (kP d) o) (kO d))
 let L (f:k⟦X⟧):k×k×k:=(coeff 1 f,2*coeff 2 f-coeff 1 f^2,3*coeff 3 f-3*
  coeff 1 f*coeff 2 f+coeff 1 f^3)
 have E {f g} (p:fE f=1) (q:fE g=1):L (f*g)=L f+L g:=by
  ext<;>simp only[L,Prod.fst_add,Prod.snd_add,oB,r3,sum_range_zero,Nat.sub_self,kV,p,q]<;>ring
 have J (p:iR k):fE (1+C (p.1.1:k)*eO (lD p))=1:=by
  simp[invShiftSeries]
 have K (q:s5 k):fE (gZ q)=1:=by
  induction q with | nil=>simp[gZ] | cons _ _ w=>simp[gZ,invShiftSeries,w]
 have N (u v:s5 k):L (gZ (u++v))=L (gZ u)+L (gZ v):=by
  induction u with
  | nil=>simp[L,gZ]
  | cons p _ w=>simp only[cons_append,gZ,E (J p) (K _),w,kG]
 have M (n) (p:iR k):L (gZ (zQ n p))=(n:k)•((p.1.1:k),
  lD p^2-(lD p-p.1.1)^2,lD p^3-(lD p-p.1.1)^3):=by
  induction n with
  | zero=>simp[L,gZ]
  | succ _ w=>
   unfold zQ;rw[oZ,gZ,E (J p) (K _),w]
   ext<;>(simp only[L,map_add,fF];simp[invShiftSeries,eO,coeff_one];ring)
 have D (a b s):L (gZ (lE a b s))=((a:k)+b+s,-(a:k)+b+3*s,(a:k)+b+7*s):=by
  unfold lE krOfTriple;dsimp only;split_ifs<;>ext<;>
   simp only[N,M,lD,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    a9]<;>(repeat rw[cast_sub (by omega)])<;>(push_cast;ring)
 have Q:kA l=kA d:=by simpa using t 1 (fun _=>1) fun q n=>(sA q n).2.1
 have G:=zA L ((nP d).mul_left_cancel (Q▸t 0 gZ fun q n=>(sA q n).1))
 rw[D,D,Prod.mk.injEq,Prod.mk.injEq] at G;rcases G with⟨o,I,A⟩
 have B:fJ a=fJ b:=Prod.ext (cast_injective (by linear_combination (2*o-3*I+A)/6:(_:k)=_))
  (Prod.ext (cast_injective (by linear_combination (5*o+3*I-2*A)/6:(_:k)=_))
   (cast_injective (by linear_combination (A-o)/6:(_:k)=_)))
 ext j;rcases eI hm j with⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
 exacts[by simpa[fJ,bG,h] using zA Prod.fst B,by simpa[fJ,bG,h] using zA (fun x=>x.2.1) B,
  by simpa[fJ,bG,h] using zA (fun x=>x.2.2) B]
private noncomputable def gV {m : ℕ} (d : s6 m →₀ ℕ) : Iso (headRepJ k d)
 (aM (headRepJ k d)):=gD _ _ _
private lemma uS {m : ℕ} (hm : m ≤ 3) (d : iX m →₀ ℕ) : ∃ f : (sC (tC k) (stdSeq
 d)).Hom (lQ d), kM f.1 :=
 let ⟨g,a⟩:=(uR (k:=k) d).2.1;let e:=iC (k:=k) hm d
 ⟨jT g (iV e),a.comp e.1.surjective⟩
private lemma fN {m : ℕ} (hm : m ≤ 3) : ∀ (n : ℕ) (d : s6 m →₀ ℕ), wtDeg d = n → (sC (tC k) (stdSeq
 d)).jhMult (headRepJ k d) = 1 ∧ ∀ S : r8 k (sV k) k, S.IsSimple → (sC (tC k) (stdSeq d)).jhMult S ≠
 0 → Nonempty (Iso S (headRepJ k d)) ∨ ∃ d' : s6 m →₀ ℕ, wtDeg d' < wtDeg d ∧ Nonempty (Iso S
 (headRepJ k d')) := by
 let F:=List.map (mW (k:=k) (m:=m))
 let y (c:ℕ) (_:1≤c:=by omega) (_:c≤m:=by omega):iX m:=⟨c,by omega,by omega⟩
 have R (c h1 h2):mW (k:=k) (y c h1 h2)=cL ((c-1:ℕ):k):=
  Prod.ext rfl (by dsimp[y];push_cast[h1];ring)
 let Q (g:List (iX m)) (w:s5 k):=∃ f:(aQ (F g)).Hom (aQ w),kM f.1
 have I {g w} {v:s5 k} (e:F g=v) (f:(aQ v).Hom (aQ w)) (s:kM f.1) :
  Q g w:=by dsimp only[Q];rw[e];exact⟨f,s⟩
 have lq (G:s5 k):oD m G→∃ g,g.length=fA G∧Q g G:=by
  induction G with
  | nil=>exact fun _=>⟨[],rfl,iV (.refl _),surjective_id⟩
  | cons p G A=>
   intro Z;rcases A fun q hq=>Z q (mem_cons_of_mem _ hq) with⟨v,l2,f2,J⟩
   have P (c:ℕ) (a:k) (e:(c:k)=a:=by norm_num) (_:c+1≤m:=by omega):∃ g,
    g.length=1∧Q g [cL a]:=⟨[y (c+1)],rfl,I (by simp[F,R,e]) (iV (.refl _)) surjective_id⟩
   have V (c:ℕ) (a:k) (e:(c:k)=a:=by norm_num) (_:c+2≤m:=by omega) :
    ∃ g,g.length=2∧Q g [iS a]:=let⟨_,π,_,M,_⟩:=qV a
    ⟨[y (c+2),y (c+1)],rfl,I (by simp[F,R,show c+2-1=c+1 by omega,←e]) π M⟩
   obtain⟨u,l1,f1,K⟩:∃ g,g.length=p.1.1∧Q g [p]:=by
    rcases Z p (mem_cons_self ..) with⟨rfl,_⟩ | ⟨rfl | rfl,_⟩ | ⟨rfl | rfl | rfl,_⟩
    exacts[P 0 0,P 1 1,V 0 0,P 2 2,V 1 1,let⟨p3,N⟩:=vU (k:=k)
     ⟨[y 3,y 2,y 1],rfl,I (by simp only[F,qQ,map_nil,R];norm_num) p3 N⟩]
   let ap:=bV (fun q:iR k=>dH q.1.1 q.2) (F u) (F v)
   let Y:=jF (dH p.1.1 p.2);let g1:=jT (iV Y) f1
   have s0:kM g1.1:=Y.1.surjective.comp K
   exact⟨u++v,by simp[l1,l2,aZ],I map_append (jT (nZ g1 f2) (iV ap)) ((oX
    s0 J).comp ap.1.surjective)⟩
 have sr (t) (a:k):fA (zQ t (cL a))=t:=by
  induction t with | zero=>rfl | succ _ A=>exact(zA (1+ ·) A).trans (add_comm ..)
 have O (u:List (iX m)):wtDeg (seqWeight u)=u.length:=by
  induction u with
  | nil=>simp[seqWeight,wtDeg]
  | cons j _ A=>
   exact(Finsupp.sum_add_index' (fun _=>rfl) fun _ _ _=>rfl).trans (mG _ A
    (Finsupp.sum_single_index (a:=j) (b:=1) rfl))
 intro n;refine strong_induction_on n fun n A d E=>?_
 rcases uR (k:=k) d with⟨_,_,L,x,hj⟩
 have sp:fA (mV (k:=k) (fJ d).1 (fJ d).2.1 (fJ d).2.2)=n:=by
  rw[←E,hG hm d];unfold fJ mV cU;rw[qW,qW];simp only[sr];omega
 have W {r} (B:r∈L) {S} (D:S.IsSimple) (o:(aQ r).jhMult S≠0) :
  ∃ d':iX m→₀ ℕ,wtDeg d'<n∧Nonempty (S.Iso (lQ d')):=by
  rcases lq r (x r B).1 with⟨g,_,f,hf⟩
  have lt:wtDeg (seqWeight g)<n:=by have:=O g;have:=(x r B).2;omega
  exact((A _ lt _ rfl).2 S D fun z=>o (Nat.le_zero.mp ((tP (k:=k) g▸(dK hm
   g S D).trans z)▸dJ f hf D))).elim (⟨_,lt,·⟩) fun⟨d',a,b⟩=>⟨d',a.trans lt,b⟩
 have U (T) (l:List (s5 k)) : (l.map fun r=>(aQ r).jhMult T).sum=0↔∀ r∈l,(aQ r).jhMult T=0:=by
  induction l with
  | nil=>simp
  | cons _ _ h=>
   simp only[qQ,List.sum_cons,Nat.add_eq_zero_iff,List.forall_mem_cons,h]
 have H:=oE (k:=k) d;refine⟨((mQ (iC hm d) (.refl _)).trans (hj _ H)).trans ?_,fun S D o=>?_⟩
 · change(lQ d).jhMult _+_=1
   rw[oY H,jW ⟨.refl _⟩,(U _ _).mpr fun r B=>qN fun h=>
    let⟨_,_,i⟩:=W B H h;by cases bH hm i;omega,add_zero]
 · rw[(mQ (iC hm d) (.refl S)).trans (hj S D)] at o
   refine(ne_or_eq ((lQ d).jhMult S) 0).elim (.inl∘uI H) fun z=>?_
   obtain⟨r,B,rn⟩:=not_forall₂.mp (mt (U S _).mpr fun s=>o (by
    change(lQ d).jhMult S+_=0;rw[z,s,add_zero]))
   exact let⟨d',l,i⟩:=W B D rn;.inr ⟨d',E▸l,i⟩
/-- Monoidal Serre subcategory. -/
theorem yangianCat_isMonoidalSerreSubcat {m : ℕ} (hm : m ≤ 3) :
    IsMonoidalSerreSubcat (yangianCat k m) where
 finite _ h := h.1
 iso_closed h:=fun⟨e⟩=>
  let _:=h.1;⟨.equiv e.1,fun S s n=>h.2 S s (by rwa[mQ e (.refl S)])⟩
 sub_closed {M} W c h:=
  let _:=h.1;⟨inferInstance,fun S s _=>h.2 S s (by rw[nX M S W c s];omega)⟩
 quot_closed {M} W c h:=
  let _:=h.1;⟨inferInstance,fun S s _=>h.2 S s (by rw[nX M S W c s];omega)⟩
 ext_closed {M} _ W c a b:=⟨inferInstance,fun S s h=>by
  rw[nX M S W c s] at h
  exact(ne_or_eq ((M.subrep W c).jhMult S) 0).elim (a.2 S s) fun _=>b.2 S s (by omega)⟩
 unit_mem:=⟨inferInstance,fun _ _ h=>⟨0,uI (oE (k:=k) 0)
  (by simpa[lQ,headRepJ,krOfTriple,krRep,ofList] using h)⟩⟩
 tensor_closed {M N} O y:=by
  have B (F:gU k→gU k) (A:∀ X,eW k X.V→eW k (F X).V) (H:∀ X,eW k X.V→finrank
   k X.V=0→finrank k (F X).V=0)
   (L:∀ d,t6 k m (F (lQ d)))
   (I:∀ {K X Q} [eW k K.V] [eW k X.V] [eW k Q.V],jU K X Q→jU (F K) (F X) (F Q)) :
   ∀ n (X:gU k),t6 k m X→@finrank k X.V _ _ X.instModule=n→t6 k m (F X):=
   fun n=>strong_induction_on n fun n G X q x=>by
    have:=q.1;have:=A X this;rcases Nat.eq_zero_or_pos n with rfl | J
    · have:=finrank_zero_iff.mp (H X q.1 x)
      exact⟨inferInstance,fun S _ h=>(h (bI _ S)).elim⟩
    · have:=nY.mp (x▸J);obtain⟨W,c,t⟩:=eX X
      rcases q.2 _ t (by rw[nX X _ W c t,oY t,jW ⟨.refl _⟩];omega) with⟨d,⟨P⟩⟩
      have:0<finrank k W:=(nY (R:=k)).mpr t.1;have:=W.finrank_quotient_add_finrank
      have E:=G _ (show finrank k (X.V⧸W)<n by omega) (X.quotRep W c)
       ⟨inferInstance,fun S s _=>q.2 S s (by rw[nX X S W c s];omega)⟩ rfl
      have:=A _ (wO k d);have:=E.1;refine⟨inferInstance,fun S j h=>?_⟩
      rw[tJ (I (uH (uG W c) P.symm (.refl _) (.refl _))) S j] at h
      exact(ne_or_eq ((F (lQ d)).jhMult S) 0).elim ((L d).2 S j) fun z=>E.2 S j (by
        unfold lQ at z;omega)
  have:=y.1
  refine B (·.tensor N) (fun _ _=>inferInstance)
   (fun _ _ h=>finrank_tensorProduct.trans (by simp[h])) (fun r=>
   B ((lQ r).tensor ·) (fun _ _=>inferInstance)
    (fun _ _ h=>finrank_tensorProduct.trans (by simp[h])) (fun w=>?_)
    (fun s=>(vH s _).1) _ N y rfl) (fun s=>(vH s N).2) _ M O rfl
  rcases uS (k:=k) hm r with⟨o,g⟩;rcases uS (k:=k) hm w with⟨l,f⟩
  let p:=stdSeq r++stdSeq w;let D:=bV (tC k) (stdSeq r) (stdSeq w)
  have:eW k (sC (tC k) p).V:=by rw[tP (k:=k) p];infer_instance
  exact⟨inferInstance,fun S j v=>((fN hm _ (seqWeight p) rfl).2 S j fun z=>v
   (Nat.le_zero.mp ((dK hm p S j).trans z▸dJ (jT (nZ o l) (iV
    D)) ((oX g f).comp D.1.surjective) j))).elim
   (⟨_,·⟩) fun⟨d',_,i⟩=>⟨d',i⟩⟩
private lemma kW {m : ℕ} (d : s6 m →₀ ℕ) : t6 k m (headRepJ k d) ∧
 (headRepJ k d).IsSimple:=⟨⟨eE _,fun _ _ h=>⟨d,uI (oE d) h⟩⟩,oE d⟩
private lemma pX {m : ℕ} (q : m ≤ 3) (j : s6 m) :
 t6 k m (yangianGen k j) ∧ (yangianGen k j).IsSimple := by
 obtain⟨e⟩:Nonempty ((yangianGen k j).Iso (lQ (single j 1))):=by
  have mk (c:k) (f:lQ (single j 1)=aQ [cL c]) (a:(((j:ℤ)-1:ℤ):k)=c) :
   Nonempty ((yangianGen k j).Iso (lQ (single j 1))):=by
   rw[f,show yangianGen k j=dI c from zA dI a];exact⟨(jF _).symm⟩
  rcases eI q j with⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩<;>refine mk _ ?_ rfl<;>
   dsimp only[lQ,headRepJ]
  · by_cases a:2≤m<;>by_cases d:3≤m<;>simp[krOfTriple,zT,jOne,jTwo,cL,h,a,d]
  · by_cases d:3≤m<;>simp[krOfTriple,zT,jOne,jTwo,cL,h,Nat.one_le_of_lt h,d]
  · simp[krOfTriple,zT,jOne,jTwo,cL,h,show 1≤m by omega,show 2≤m by omega]
 rcases kW (k:=k) (single j 1) with⟨i,f,a⟩
 exact⟨(yangianCat_isMonoidalSerreSubcat q).iso_closed i ⟨e.symm⟩,e.1.toEquiv.nontrivial,
  fun U g=>(a (U.comap e.symm.1.toLinearMap) fun b _ x=>by
   change e.symm.1 _∈U;rw[e.symm.2];exact g b x).imp
   (fun b=>eq_bot_iff.mpr fun y l=>e.1.injective (by
    simpa using(mem_bot k).mp (eq_bot_iff.mp b (show e.1.symm (e.1 y)∈U by
      rwa[e.1.symm_apply_apply]))))
   fun t=>eq_top_iff'.mpr fun y=>by
    simpa using(show e.1.symm _∈U from(t.symm▸mem_top:e.1 y∈U.comap _))⟩
private lemma kR {m : ℕ} (z : m ≤ 3) (d : s6 m →₀ ℕ) : ∃ W : Submodule k (sC (tC k) (stdSeq d)).V, ∃
 hW : (uD (sC (tC k) (stdSeq d))) W, W ≠ ⊤ ∧ (∀ U : Submodule k (sC (tC k) (stdSeq d)).V, (uD (sC
 (tC k) (stdSeq d))) U → U ≠ ⊤ → U ≤ W) ∧ Nonempty (Iso ((sC (tC k) (stdSeq d)).quotRep W hW)
 (headRepJ k d)) := by
 let e:=iC (k:=k) z d;rcases uS (k:=k) z d with⟨f,p⟩
 let a:=mV (k:=k) (fJ d).1 (fJ d).2.1 (fJ d).2.2
 let g:(sC (tC k) (stdSeq d)).V→ₗ[k] k:=(LinearMap.proj (kO a)).comp ((kP
  a).toLinearMap.comp e.1.toLinearMap)
 have o {U} (c:(uD (sC (tC k) (stdSeq d))) U) (l:U≠⊤) : U≤ker g:=fun _ j=>
  qN fun h=>l (eq_top_iff'.mpr fun y=>let n:=vL (iV e) c
   let⟨_,r,q⟩:=(fC _ _ _ _ n (vP n (mem_map_of_mem j) h)▸trivial:e.1 y∈
    U.map _);e.1.injective q▸r)
 have ne:ker f.1≠⊤ :=fun t=>let⟨y,s⟩:=@exists_ne _ (oE (k:=k) d).1 0
  let⟨x,j⟩:=p y;s (j▸(t▸trivial:x∈ker f.1))
 refine⟨_,oU f,ne,fun U c l=>((oE d).2 _ (vL f c)).elim (fun b _ x=>eq_bot_iff.mp b
  (mem_map_of_mem x)) fun t=>False.elim ?_,⟨wD f p⟩⟩
 obtain⟨u,i,w⟩:=(t▸mem_top:f.1 (e.1.symm (cS a))∈U.map f.1)
 have v:g (e.1.symm (cS a)-u+u)=0:=(ker g).add_mem
  (o (oU f) ne (mem_ker.mpr (by rw[map_sub,w,sub_self]))) (o c l i)
 simp[g,rZ,eD] at v
private lemma tQ {m : ℕ} (z : m ≤ 3) {d q : s6 m →₀ ℕ} (hne : q ≠ d) (hjh : (sC
 (tC k) (stdSeq d)).jhMult (headRepJ k q) ≠ 0) : (degPartialOrder (s6 m)).lt q d :=
 ((fN z _ d rfl).2 _ (oE q) hjh).elim (fun a=>absurd (bH z a) hne) fun⟨_,lt,a⟩=>bH z a▸lt
private lemma lS {m : ℕ} (S : r8 k (sV k) k) (hS : t6 k m S)
 (hSimp : S.IsSimple) : ∃ d : s6 m →₀ ℕ, Nonempty (Iso S (headRepJ k d)) :=
 hS.2 S hSimp (by rw[oY hSimp,jW ⟨.refl S⟩];exact zR)
/-- PBW axioms for `yangianCat`. -/
theorem yangianPBW_laws (k : Type u) [Field k] [CharZero k] (m : ℕ) (hm : m ≤ 3) :
    (∀ j : intervalJ m, yangianCat k m (yangianGen k j) ∧ (yangianGen k j).IsSimple) ∧
    (∀ d : intervalJ m →₀ ℕ, yangianCat k m (headRepJ k d) ∧ (headRepJ k d).IsSimple) ∧
    (∀ d : intervalJ m →₀ ℕ, ∃ (W : Submodule k (ofList (yangianGen k) (stdSeq d)).V)
      (hW : (ofList (yangianGen k) (stdSeq d)).IsSubrep W), W ≠ ⊤ ∧
      (∀ U, (ofList (yangianGen k) (stdSeq d)).IsSubrep U → U ≠ ⊤ → U ≤ W) ∧
      Nonempty (((ofList (yangianGen k) (stdSeq d)).quotRep W hW).Iso (headRepJ k d))) ∧
    (∀ S, yangianCat k m S → S.IsSimple → ∃ d : intervalJ m →₀ ℕ, Nonempty (S.Iso (headRepJ k d))) ∧
    (∀ {d₁ d₂ : intervalJ m →₀ ℕ}, Nonempty ((headRepJ k d₁).Iso (headRepJ k d₂)) → d₁ = d₂) ∧
    (∀ d : intervalJ m →₀ ℕ, (ofList (yangianGen k) (stdSeq d)).jhMult (headRepJ k d) = 1) ∧
    (∀ {d d' : intervalJ m →₀ ℕ}, d' ≠ d →
      (ofList (yangianGen k) (stdSeq d)).jhMult (headRepJ k d') ≠ 0 →
      (degPartialOrder (intervalJ m)).lt d' d) :=
 ⟨pX hm,kW,kR hm,lS,bH hm,fun d=>(fN hm _ d rfl).1,tQ hm⟩
/-- PBW theory on `yangianCat`. -/
noncomputable def yangianPBW (k : Type u) [Field k] [CharZero k] (m : ℕ) (hm : m ≤ 3) :
    PBWTheory (yangianCat k m) (intervalJ m) where
  L := yangianGen k
  ord := degPartialOrder (intervalJ m)
  head := headRepJ k
  gen_in_C := (yangianPBW_laws k m hm).1
  head_in_C := (yangianPBW_laws k m hm).2.1
  std_simple_head := (yangianPBW_laws k m hm).2.2.1
  head_complete := (yangianPBW_laws k m hm).2.2.2.1
  head_injective := (yangianPBW_laws k m hm).2.2.2.2.1
  jh_diag := (yangianPBW_laws k m hm).2.2.2.2.2.1
  jh_lt := (yangianPBW_laws k m hm).2.2.2.2.2.2
private noncomputable abbrev t5 := @yangianPBW
end YangianCategory
section YangianDeformations
open BialgRep PowerSeries TensorProduct Finset Submodule Matrix Equiv List Function
  LaurentPolynomial
open TensorProduct (assoc rid)
open LinearMap (proj_apply ker mem_ker baseChange_tmul)
open LinearEquiv (coe_coe)
private noncomputable abbrev iF:= @toPSLinearMap
private abbrev cQ:= @LinearEquiv.apply_symm_apply
private noncomputable abbrev e3:= @toLaurentTensorEquiv
private noncomputable abbrev hX:= @TensorProduct.congr
private abbrev nD:=pB ℤ
private noncomputable abbrev mA:= @yangianCounitAlgHom
private abbrev oJ (k : Type u) [Field k]:=r8 k (sV k)
private abbrev mB:=Nat.two_pow_pos
private abbrev nF:= @Quotient.ind'
private abbrev oK:= @Submodule.ext
private abbrev dD:= @Pi.single
private noncomputable abbrev qZ:= @TensorProduct.mk
private lemma rA {n a b : ℕ} (h : b < 2 ^ n) : (a * 2 ^ n + b) / 2 ^ n = a ∧ (a * 2 ^ n + b) % 2
 ^ n = b:=by rw[mul_comm];exact
    ⟨by simp[Nat.mul_add_div (mB n),Nat.div_eq_of_lt h],by simp[Nat.mod_eq_of_lt h]⟩
private lemma sW {R} [CommRing R] {r} {d : Perm (Fin r)} (h : Involutive d) :
    let M : Matrix _ _ R := of fun x y => if y = d x then 1 else 0
 Mᵀ = M ∧ M * M = 1 ∧ ∀ A, M * A * M = of fun x y => A (d x) (d y) := by
 intro M;have e a b:a=d b↔b=d a:=⟨(· ▸(h b).symm),(· ▸(h a).symm)⟩
 have c A:M*A*M=of fun x y=>A (d x) (d y):=zF fun x y=>by
  simp only[M,mul_apply,of_apply,ite_mul,one_mul,zero_mul,lU,lM,
   ↓reduceIte,mul_ite,mul_one,mul_zero];simp_rw[e y];simp
 exact⟨zF fun _ _=>if_congr (e ..) rfl rfl,(by simpa using c 1:M*M=_).trans
  (by ext;simp[one_apply]),c⟩
private lemma pG {J : Set ℤ} : ∀ (l : List J) j, seqWeight l j = l.count j
  | [], _ => rfl
  | a :: l, j => by
   rw[count_cons,show seqWeight (a::l)=seqWeight l+ .single a 1 from rfl,r1,zJ,pG]
   by_cases h:a=j<;>[simp[h];simp[h,mt zH]]
private lemma pH {R M N P} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
 [Module R M] [Module R N] [Module R P] (f g : (M ⊗[R] N) →ₗ[R] P) (h : ∀ x y, f (x ⊗ₜ y) = g (x ⊗ₜ
 y)) (z) : f z = g z:=zD (ext' h) z
variable {k : Type u} [Field k]
private abbrev eJ (k : Type u) [Field k]:=Fin 2→k⟦X⟧
private noncomputable abbrev b7:=aF k
private abbrev i4 {R} [Semiring R]:= @constantCoeff R _

/-- Spectral-shift deformation datum on the interval `J_m = [1, m] cap Z`. -/
structure DeformSpec (k : Type u) [Field k] (m : ℕ) where
  /-- Shift series. -/
  shift : intervalJ m → k⟦X⟧
  /-- Zero constant. -/
  const_zero : ∀ j : intervalJ m, PowerSeries.constantCoeff (shift j) = 0
  /-- Adjacent gap. -/
  adj_ne : ∀ i j : intervalJ m, (j : ℤ) = (i : ℤ) + 1 → shift j - shift i ≠ 0
private abbrev tS := @DeformSpec
private abbrev hY:=tS

/-- Deformed spectral parameter `(j - 1) + shift j` in `k[[X]]`. -/
noncomputable def DeformSpec.param {m : ℕ} (S : DeformSpec k m) (j : intervalJ m) : k⟦X⟧ :=
  PowerSeries.C (((j : ℤ) - 1 : ℤ) : k) + S.shift j
private noncomputable abbrev t8 := @DeformSpec.param
private noncomputable def DeformSpec.lparam {m : ℕ} (S : tS k m) (j : s6 m) : k⸨X⸩ :=
 algebraMap k⟦X⟧ k⸨X⸩ (t8 S j)
private noncomputable abbrev t9 := @DeformSpec.lparam

/-- Leading `X`-adic valuation exponent `alpha_{i,j}` of the `R`-matrix product. -/
noncomputable def DeformSpec.alpha {m : ℕ} (S : DeformSpec k m) (i j : intervalJ m) : ℕ :=
  if (j : ℤ) = (i : ℤ) + 1 then psVal (S.shift j - S.shift i)
  else if (i : ℤ) = (j : ℤ) + 1 then psVal (S.shift i - S.shift j) else 0
private lemma a7 {m : ℕ} (S : tS k m) (i j : s6 m) : fE
 (t8 S i - t8 S j) = (((i : ℤ) - (j : ℤ) : ℤ) : k) := by
 simp[DeformSpec.param,S.const_zero]
private lemma dO {m : ℕ} (S : tS k m) {i j : s6 m} (h : (j : ℤ) =
 (i : ℤ) + 1) : 0 < S.alpha i j ∧ 0 < S.alpha j i :=
  have v : 0<psVal _:=((bF 1).mp (by simp[X_dvd_iff,S.const_zero])).resolve_left (S.adj_ne i j h)
  ⟨by simpa[DeformSpec.alpha,h] using v,
   by rw[DeformSpec.alpha,jP (by omega),jW h];exact v⟩
private lemma sX {a : k⟦X⟧} (h : i4 a ≠ 0) : IsUnit a:=isUnit_iff_constantCoeff.mpr h.isUnit
private lemma uV (M N : oJ k k⟦X⟧) (v w) : e3 M N (1 ⊗ₜ
 (v ⊗ₜ w)) = ((1 : k⸨X⸩) ⊗ₜ v) ⊗ₜ ((1 : k⸨X⸩) ⊗ₜ w):=(e3 M N).symm.injective<|((e3 M
 N).symm_apply_apply _).trans (zA (· ⊗ₜ _) (mul_one _).symm)
private noncomputable abbrev iG (a b : k⟦X⟧):=(LinearMap.id+(a-b)•(cD
 k⟦X⟧ (eJ k) (eJ k)).toLinearMap).baseChange k⸨X⸩
private lemma qA {M P} [AddCommGroup M] [AddCommGroup P] [Module k⟦X⟧ M] [Module k⸨X⸩ P]
 (f g : (k⸨X⸩ ⊗[k⟦X⟧] M) →ₗ[k⸨X⸩] P) (h : ∀ x, f (1 ⊗ₜ x) = g (1 ⊗ₜ x)) (z) : f z = g z :=
  TensorProduct.induction_on z (by simp) (fun s x=>by
   rw[←mul_one s,←a9,←lX,map_smul,map_smul,h]) (by simp +contextual)
private lemma sD (a b : k⟦X⟧) : ∀ z, iG a b (iG b a z) = (1 - b7 (a - b) ^ 2) • z :=
  qA (iG a b∘ₗiG b a) ((1-b7 (a-b)^2)• .id) fun u=>by
   have y x z : .id+(x-z)•(cD k⟦X⟧ (eJ k) _).toLinearMap= eS k⟦X⟧ x z:=ext' fun _ _=>(eB ..).symm
   simp only[lW,iG,y,baseChange_tmul]
   rw[show eS k⟦X⟧ a b _=_ from zD (pU b a) u,zL,qX,←smul_tmul,←algebraMap_smul k⸨X⸩,
    ←neg_sub a,neg_sq];simp[aF,b7,smul_tmul']
private lemma uW {a b : k⟦X⟧} (h : cC k 1 * b7 a = b7 b) : i4 b = 0 := by
 rw[show(1:ℤ)=(1:ℕ) from rfl,bO,pow_one,←map_mul] at h;simpa using zA (i4 (R:=k)) (cF h).symm
private lemma rD {r} (A : Matrix (Fin r) (Fin r) k⟦X⟧) (g) : aC A (aA k _ g) =
 aA k _ (A.mulVec g):=by ext;simp[aC,aA,mulVec,dotProduct]
private noncomputable abbrev iN {M N : oJ k k⟦X⟧} {U V} [AddCommGroup U]
 [Module k⸨X⸩ U] [AddCommGroup V] [Module k⸨X⸩ V] (e : M.toLaurent.V ≃ₗ[k⸨X⸩] U)
 (f : N.toLaurent.V ≃ₗ[k⸨X⸩] V):=(e3 M N).trans (hX e f)
private lemma sE {r} {A : Matrix (Fin r) _ k⟦X⟧} (B) (d : A.det ≠ 0) {n : ℤ} (h : n ≤ -(psVal
 A.det : ℤ)) : aD A B n = ⊤:=let ⟨u,e⟩:=cV d
  eq_top_iff.mpr fun v _=>dX A B h ⟨C∘v,mem_iSup_of_mem (-(psVal A.det:ℤ))
    ⟨(aE ..).mpr ⟨_,fun _=>⟨_,rfl⟩,by
      change aC A (aA k _ ((u.inv•A.adjugate).mulVec (C∘v)))=_
      rw[neg_neg,rD,zS,Matrix.mul_smul,mul_adjugate,e,kS,←aJ,u.inv_val,one_mul,
        smul_mulVec,one_mulVec];exact funext fun _=>by
          rw[bO,←e];exact map_mul b7 ..⟩,
      by rw[sub_self,iH];exact fun _=>⟨_,(zB (rD B _) _).symm⟩⟩,
    by ext;exact constantCoeff_C _⟩
private lemma bA {r : ℕ} (A : Matrix (Fin r) (Fin r) k⟦X⟧) (n : ℤ) (hn : n ≤ 0) :
 aD 1 A n = ⊤:=sE A (by simp) (by simpa[dF isUnit_one] using hn)
private lemma sF {r} (A : Matrix (Fin r) _ k⟦X⟧) (v) : v ∈ aD 1 A 1 ↔ (A.map
 (i4 : k⟦X⟧ →+* k)).mulVec v = 0 := by
 let a:k⟦X⟧ →+* k:=i4
 have d (g:Fin r→k⟦X⟧) i:a (A.mulVec g i)=(A.map a).mulVec (a∘g) i:=by
  simp[mulVec,dotProduct]
 have c (g:Fin r→k⟦X⟧) q i:b7 q=aC A (cC k (-1)•aA k _ g) i↔A.mulVec g i=X*q:=by
  rw[map_smul,rD,bJ,a9,←mul_right_inj' (show cC k 1≠0 from
    HahnSeries.single_ne_zero zR),←aJ,←eY,add_neg_cancel,fV,
    one_mul,show(1:ℤ)=(1:ℕ) from rfl,bO,pow_one,←map_mul,eq_comm]
  exact cF.eq_iff
 rw[gX];refine⟨fun⟨g,h,e⟩=>e▸funext fun i=>?_,fun h=>?_⟩
 · rcases(aE ..).mp h i with⟨q,b⟩
   exact(d g i).symm.trans (by simp[(c g q i).mp b,a])
 · choose q b using fun i=>X_dvd_iff.mpr<|(d (C∘v) i).trans
    (by simpa[comp_def,a] using zB h i)
   exact⟨C∘v,(aE ..).mpr fun i=>⟨_,(c ..).mpr (b i)⟩,by ext;exact constantCoeff_C _⟩
private lemma uX {M S : oJ k k} {U V u v} (e : U = V) : (uT M U V u v).jhMult S = 0 :=
  have:Subsingleton (uT M U V u v).V:=⟨Quotient.ind₂' fun x y=>(fQ _).mpr
    (sub_mem (e▸x.2) (e▸y.2))⟩;bI ..
private lemma bB {m : ℕ} (_ : m ≤ 3) (d : s6 m →₀ ℕ) : seqWeight (stdSeq d) = d
:=zG fun j=>(pG _ j).trans<|by
    rw[stdSeq,count_flatMap,((d.support.sort_perm_toList _).map _).sum_eq,←Multiset.sum_coe,
     ←Multiset.map_coe,coe_toList]
    simpa[count_replicate,beq_iff_eq,←zT] using Eq.symm
variable [CharZero k]
private noncomputable abbrev i5:=sL k k⟦X⟧
private noncomputable abbrev f4 (a : k⟦X⟧):=(fB 1 a).1
private lemma c7 {m : ℕ} (_ : m ≤ 3) (S : tS k m) (i j : s6 m)
 : t9 S i - t9 S j ≠ 1 ∧ t9 S i - t9 S j ≠ -1 :=
  have n a b (h:t9 S b-t9 S a=1):False:=by
   have e:t8 S b-t8 S a=1:=cF (by simpa[aF,DeformSpec.lparam] using h)
   have q:(b:ℤ)=a+1:=by have:=Int.cast_injective (α:=k) (by
     simpa[a7] using zA i4 e:((b-a:ℤ):k)=(1:ℤ));omega
   exact S.adj_ne a b q (by convert sub_eq_zero.mpr e using 1;simp[DeformSpec.param,q];ring)
  ⟨n j i,(n i j<|by linear_combination -·)⟩
private lemma uY {m} (S : hY k m) (i j) : ∃ u : k⟦X⟧ˣ, 1 - (t8 S i - t8 S j) ^ 2 =
 u.val * X ^ S.alpha i j := by
 have g {a b:iX m} (h:(b:ℤ)=a+1):∃ u:k⟦X⟧ˣ,1-(t8 S a-t8 S b)^2=
  u.val*X^psVal (S.shift b-S.shift a):=
  let d:=S.shift b-S.shift a;let⟨u,e⟩:=cV (S.adj_ne a b h)
  have v:=sX (a:= -(2+d)) (by simp[d,map_ofNat,S.const_zero])
  ⟨u*v.unit,(show _=d* -(2+d) by simp[DeformSpec.param,d,h];ring).trans
    (by rw[Units.val_mul,v.unit_spec];linear_combination -e*(2+d))⟩
 rw[DeformSpec.alpha];split_ifs with c f
 · exact g c
 · rcases g f with⟨u,e⟩;exact⟨u,by linear_combination e⟩
 · have u:IsUnit (1-(t8 S i-t8 S j)^2):=sX<|by
    rw[map_sub,_root_.map_one,map_pow,a7]
    intro h;have e:(1:ℤ)-(i-j)^2=0:=by exact_mod_cast h
    exact(sq_eq_one_iff.mp (sub_eq_zero.mp e).symm).elim (by omega) (by omega)
   exact⟨u.unit,by simp⟩
private noncomputable def rE {M N : oJ k k⟦X⟧} : Iso (M.tensor
 N).toLaurent (M.toLaurent.tensor N.toLaurent) :=
  let e:=(e3 M N).toLinearMap;let m:=qZ k⟦X⟧ k⸨X⸩ (M.V ⊗[k⟦X⟧] N.V) 1
  ⟨e3 M N,bX _ fun p q n _=>
    let f:=e∘ₗ ((M.tensor N).act (tMode k p q n)).baseChange k⸨X⸩
    let g:=(M.toLaurent.tensor N.toLaurent).act (tMode k p q n)∘ₗ e
    qA f g fun x:M.V ⊗[k⟦X⟧] N.V=>TensorProduct.induction_on (motive:=fun z=>f (m z)=g (m z)) x
      (by rw[m.map_zero];exact f.map_zero.trans g.map_zero.symm)
      (fun v w=>((zA e ((zA m (bW M N p q n v w)).trans (map_sum m ..))).trans (map_sum ..)).trans<|
      (dY rfl fun _ _=>((zA e (map_sum m ..)).trans (map_sum ..)).trans (dY rfl
      fun _ _=>uV M N ..)).trans (bW M.toLaurent N.toLaurent p q n (1 ⊗ₜ v) (1 ⊗ₜ w)).symm)
      fun _ _ a b=>by
       rw[m.map_add];exact(f.map_add ..).trans ((mG (· + ·) a b).trans (g.map_add ..).symm)⟩
private noncomputable def kK {m : ℕ} (S : tS k m) (i j : s6 m) :
 Iso ((sL k k⟦X⟧ (t8 S i)).tensor (sL k k⟦X⟧ (t8 S j))).toLaurent ((sL k k⸨X⸩
 (t9 S i)).tensor (sL k k⸨X⸩ (t9 S j))):=rE.trans ((fB 1 (t8 S i)).tensor (fB 1 (t8 S j)))
private noncomputable abbrev oL:= @kK k _ _
private lemma sY {m} (S : hY k m) (i j) (z : k⸨X⸩ ⊗[k⟦X⟧] (eJ k ⊗[k⟦X⟧] eJ k)) : (oL S j i).1 (iG
 (t8 S i) (t8 S j) z) = eS k⸨X⸩ (t9 S i) (t9 S j) ((oL S i j).1 z) := by
 let F:=oL S
 have t a b (v w:eJ k):(F a b).1 ((1:k⸨X⸩)⊗ₜ(v⊗ₜw))=(b7∘v)⊗ₜ[k⸨X⸩]
  (b7∘w):=(zA (hX (f4 _) (f4 _)) (uV (i5 _) (i5 _) v w)).trans<|
  (congr_tmul ..).trans (mG _ (funext fun _=>one_mul _) (funext fun _=>one_mul _))
 let a:=(F j i).1
 refine qA (a.toLinearMap∘ₗiG (t8 S i) (t8 S j)) (eS k⸨X⸩ (t9 S i)
   (t9 S j)∘ₗ(F i j).1.toLinearMap) (fun x=>TensorProduct.induction_on x (by simp)
   (fun v w=>?_) fun _ _ c d=>by simp only[tmul_add,map_add,c,d]) z
 have h:iG (t8 S i) (t8 S j) (1⊗ₜ(v⊗ₜw))=1⊗ₜ(v⊗ₜw)+b7 (t8 S i - t8 S j)•(1:k⸨X⸩)⊗ₜ(w⊗ₜv):=by
   change(1:k⸨X⸩)⊗ₜ(v⊗ₜ[k⟦X⟧]w+(t8 S i-t8 S j)•(w⊗ₜ[k⟦X⟧]v))=_
   rw[tmul_add,←smul_tmul,←algebraMap_smul k⸨X⸩,lX]
 exact((zA a h).trans<|(a.map_add ..).trans<|mG _ (t j i v w)<|(a.map_smul ..).trans
   <|mG (· • ·) (map_sub b7 ..) (t j i w v)).trans ((zA _ (t i j v w)).trans
   (eB ..)).symm

/-- Intertwiner, lattice, scalar-composition, and Yang-Baxter laws for `deformRmat`. -/
theorem deformRmat_laws {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) (i j : intervalJ m) :
    let p := S.param; let V := Fin 2 → k⟦X⟧; let c := (1 - algebraMap k⟦X⟧ k⸨X⸩ (p i - p j) ^ 2)⁻¹
    let r (a b : intervalJ m) : (k⸨X⸩ ⊗[k⟦X⟧] (V ⊗[k⟦X⟧] V)) →ₗ[k⸨X⸩] _ :=
      (LinearMap.id + (p a - p b) • (TensorProduct.comm k⟦X⟧ V V).toLinearMap).baseChange k⸨X⸩
    let M a b := ((fundRep k k⟦X⟧ (p a)).tensor (fundRep k k⟦X⟧ (p b))).toLaurent.act
    LeftInverse (fun z => c • r j i z) (r i j) ∧ RightInverse (fun z => c • r j i z) (r i j) ∧
      ∀ b z, r i j (M i j b z) = M j i b (r i j z) :=
  let ⟨q,o⟩:=c7 hm S i j;let d:=b7 (t8 S i-t8 S j)
  have l : 1-d ^ 2≠0:=by
   rw[show 1-d^2=(1+d)*(1-d) by ring,show d=S.lparam i-S.lparam j from map_sub ..]
   exact mN (o<|by linear_combination ·) (sub_ne_zero.mpr q.symm)
  let F:=oL S;⟨fun z=>by
   change _•iG _ _ (iG _ _ z)=z
   rw[sD,←neg_sub (S.param i),map_neg,neg_sq,kS,inv_mul_cancel₀ l,one_smul],
   fun z=>by change iG _ _ (_•iG _ _ z)=z;rw[map_smul,sD,kS,inv_mul_cancel₀ l,one_smul],
    fun b z=>(F j i).1.injective<|(sY S i j _).trans<|(zA _ ((F i j).2
      b z)).trans<|((pE 1 ..).2 b _).trans ((zA _ (sY S i j z).symm).trans ((F j i).2 b _).symm)⟩

/-- Normalized generic-fiber Yang `R`-matrix on `L_i(X) (x) L_j(X)`. -/
noncomputable def deformRmat {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) (i j : intervalJ m) :
  BialgRep.Iso (((fundRep k k⟦X⟧ (S.param i)).tensor (fundRep k k⟦X⟧ (S.param j))).toLaurent)
  (((fundRep k k⟦X⟧ (S.param j)).tensor (fundRep k k⟦X⟧ (S.param i))).toLaurent) :=
  let p := S.param; let V := Fin 2 → k⟦X⟧; let h := deformRmat_laws hm S i j
  let r a b := (LinearMap.id + (p a - p b) • (TensorProduct.comm k⟦X⟧ V V).toLinearMap).baseChange
    k⸨X⸩
  ⟨{ r i j with
      invFun := fun z => (1 - algebraMap k⟦X⟧ k⸨X⸩ (p i - p j) ^ 2)⁻¹ • r j i z
      left_inv := h.1, right_inv := h.2.1 }, h.2.2⟩
private noncomputable abbrev t7 := @deformRmat
private lemma h7 {m : ℕ} (S : tS k m) (j : s6 m) : Nonempty (Iso
 (sL k k⟦X⟧ (t8 S j)).specializeZero (tC k j)):=⟨by
    simpa[yangianGen,fundRep,DeformSpec.param,S.const_zero] using jV 1 (t8 S j)⟩
private lemma uZ {m} (y : m ≤ 3) (S : hY k m) (l) {M} (e : Iso M (sC (sL k k⸨X⸩ <| t9 S ·) l)) (g :
 Module.End k⸨X⸩ M.V) (A : ∀ b z, g (M.act b z) = M.act b (g z)) : ∃ c : k⸨X⸩, ∀ z, g z = c • z :=
 by
 have:=charZero_of_injective_algebraMap (algebraMap k k⸨X⸩).injective
 let j:=krRep k⸨X⸩;let o (a:List (iX m)):(sC (sL k k⸨X⸩<|t9 S ·) a).V
  ≃ₗ[k⸨X⸩] (j ((a.map (t9 S)).map ((⟨1,aB⟩,·)))).V:=
  List.rec (.refl k⸨X⸩ _) (fun _ _ r=>r.lTensor _) a;let K:=e.1.trans (o l)
 have E:ratAlgOf k k⸨X⸩=ratAlgOf k⸨X⸩ k⸨X⸩:=Algebra.algebra_ext _ _ fun _=>by
  change algebraMap k k⸨X⸩ (algebraMap ℚ k _)=_;simp[eq_ratCast]
 have d (s:List (iX m)):∀ p q r w,o s ((sC _ s).act (tMode k p q r) w)=(j _).act
  (tMode k⸨X⸩ p q r) (o s w):=by
  induction s with
  | nil=>
   rintro p q (_ | _) w;· by_cases h:p=q<;>simp[tMode,h]
   change algebraMap k k⸨X⸩ (mA k _)•w=(mA k⸨X⸩ _)•w;simp[bD]
  | cons x s f=>
   let c:=(o (x::s)).toLinearMap
   refine fun p q r=>pH (c∘ₗ(sC _ (x::s)).act _) ((j _).act _∘ₗc) fun u v=>?_
   refine(zA c (bW (sL k k⸨X⸩ _) (sC _ s) p q r u v)).trans ((map_sum c ..).trans
     <|(dY rfl fun a _=>(map_sum c ..).trans<|dY rfl fun t _
     =>mG (· ⊗ₜ ·) (zD ((cP (k:=k) 1 (t9 S x) p a t).trans (by
       rw[E];exact(cP (k:=k⸨X⸩) 1 (t9 S x) p a t).symm)) u) (f a q _ v)).trans
       (bW (sM k⸨X⸩ k⸨X⸩ 1 (t9 S x)) (j _) p q r u _).symm)
 rcases gJ (fun U n=>dQ _ (pairwise_map.mpr<|
   pairwise_iff_getElem.mpr fun a b _ _ _ h=>(c7 y S l[a] l[b]).2
    (by linear_combination h)) U fun _ _ _=>n _)
   ⟨K.toLinearMap∘ₗg∘ₗK.symm.toLinearMap,bX _ fun p q r _ z=>by
    obtain⟨w,rfl⟩:=K.surjective z
    have m u:K (M.act (tMode k p q r) u)=(j _).act (tMode k⸨X⸩ p q r) (K u):=(zA
      (o l) (e.2 ..)).trans (d l ..)
    simp only[lW,LinearEquiv.coe_coe];rw[←m w,K.symm_apply_apply,K.symm_apply_apply,A,m]⟩ with⟨c,i⟩
 exact⟨c,fun z=>K.injective (by simpa using zD i (K z))⟩
private lemma kJ {m : ℕ} (hm : m ≤ 3) (S : tS k m) (i j : s6 m) (f :
  Hom ((sL k k⟦X⟧ (t8 S i)).tensor (sL k k⟦X⟧ (t8 S j))).toLaurent ((sL k k⟦X⟧
  (t8 S i)).tensor (sL k k⟦X⟧ (t8 S j))).toLaurent) : ∃ c : k⸨X⸩, f.toLinearMap = c •
 LinearMap.id:=by let⟨c,h⟩:=uZ hm S [i,j] ((oL S i j).trans
    ((Iso.refl _).tensor (jF _).symm)) f.1 f.2;exact⟨c,zC h⟩
private lemma iY {m : ℕ} (hm : m ≤ 3) (S : tS k m) (i j : s6 m) : (((sL k k⟦X⟧ (t8 S i)).tensor (sL
 k k⟦X⟧ (t8 S j))).lattice).map (iF (t7 hm S i j).toLinearEquiv.toLinearMap) ≤ ((sL k k⟦X⟧ (t8 S
 j)).tensor (sL k k⟦X⟧ (t8 S i))).lattice := by
 let f:=LinearMap.id+(t8 S i-t8 S j)•(cD k⟦X⟧ (eJ k) (eJ k)).toLinearMap
 rintro _ ⟨_,⟨z,rfl⟩,rfl⟩;exact⟨f z,(f.baseChange_tmul (1:k⸨X⸩) z).symm⟩
private lemma g6 {m : ℕ} (hm : m ≤ 3) (S : tS k m) (i j : s6 m) : ¬ (((sL k k⟦X⟧ (t8 S i)).tensor
 (sL k k⟦X⟧ (t8 S j))).lattice).map (iF (t7 hm S i j).toLinearEquiv.toLinearMap) ≤ zScale 1 (((sL k
 k⟦X⟧ (t8 S j)).tensor (sL k k⟦X⟧ (t8 S i))).lattice) := by
 intro h;let c:(eJ k ⊗[k⟦X⟧] eJ k)→ₗ[k⟦X⟧] k⟦X⟧:=
  lift<|(LinearMap.mul k⟦X⟧ k⟦X⟧).compl₁₂ (.proj 0) (.proj 1)
 let p:=(rid k⟦X⟧ k⸨X⸩).toLinearMap∘ₗc.lTensor k⸨X⸩
 rcases h ⟨_,⟨dD 0 1⊗ₜdD 1 1,rfl⟩,rfl⟩ with⟨_,⟨z:eJ k⊗[k⟦X⟧]eJ k,rfl⟩,f⟩
 have d:p (cC k 1•((1:k⸨X⸩)⊗ₜz))=p (iG (t8 S i) (t8 S j) ((1:k⸨X⸩)⊗ₜ(dD 0 1⊗ₜdD 1 1))):=zA p f
 rw[show p (cC k 1•_)=cC k 1*b7 (c z) by
  dsimp only[p];rw[LinearMap.comp_apply,lX,LinearMap.lTensor_tmul,
   LinearEquiv.coe_toLinearMap,TensorProduct.rid_tmul,a9,mul_one,fX,mul_comm],
  show p (iG _ _ _)=b7 1 by simp[p,c,iG,dD]] at d
 simpa using uW d
private lemma k5 {m : ℕ} (hm : m ≤ 3) (S : tS k m) (i j : s6 m) : ∃ u :
  k⟦X⟧ˣ, ((t7 hm S i j).toLinearEquiv.toLinearMap).comp ((t7 hm S j
  i).toLinearEquiv.toLinearMap) = (algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) * HahnSeries.single (S.alpha i j
 : ℤ) (1 : k)) • LinearMap.id:=let ⟨u,e⟩:=uY S i j
  ⟨u,zC fun z=>(sD (t8 S i) (t8 S j) z).trans<|zA (· •z)<|
    show 1-_=b7 u.val*cC k (S.alpha i j) by rw[bO,←map_mul,←e];simp⟩
private lemma i7 {m : ℕ} (hm : m ≤ 3) (S : tS k m) :
 YangBaxterEq (fun q : s6 m => sL k k⟦X⟧ (t8 S q)) (t7 hm S) := by
 intro i j l hi hj;let t:=fun q:s6 m=>sL k k⟦X⟧ (t8 S q)
 refine⟨1,?_⟩;have:=hi.trans hj;rw[Units.val_one,map_one,one_smul]
 let u:=t9 S;let W:=Fin 2→k⸨X⸩;let Z:=W⊗[k⸨X⸩](W⊗[k⸨X⸩]W)
 let E:=assoc k⸨X⸩ W W W;let Q a b:=(eS k⸨X⸩ (u a) (u b)).lTensor W
 let P a b:=E.toLinearMap∘ₗ(eS k⸨X⸩ (u a) (u b)).rTensor W∘ₗE.symm.toLinearMap
 let e a:(t a).toLaurent.V≃ₗ[k⸨X⸩]W:=f4 _;let f a b c:=iN (e a) (iN (e b) (e c))
 have h a b x y:iN (e b) (e a) ((t7 hm S a b).1 ((iN (e a) (e b)).symm (x⊗ₜy)))=
  eS k⸨X⸩ (u a) (u b) (x⊗ₜy):=(sY S a b _).trans (zA _ (cQ (oL S a b).1 _))
 generalize(t7 hm S:∀ a b,_)=R at h ⊢
 have d (p q:Z→ₗ[k⸨X⸩]Z) (c:∀ x y z,p (x⊗ₜ(y⊗ₜz))=q (x⊗ₜ(y⊗ₜz))):=
  pH p q fun x=>let s:=qZ k⸨X⸩ W _ x;pH (p∘ₗs) (q∘ₗs) (c x)
 have o a b c z:f b a c (swapHead (t a) (t b) (t b) (t a) (t c) (R a b).1 z)= P a b (f a b c z):=by
  have G x y w:f b a c (swapHead (t a) (t b) (t b) (t a) (t c) (R a b).1
    ((f a b c).symm (x⊗ₜ(y⊗ₜw))))=P a b (x⊗ₜ(y⊗ₜw)):=by
    have p:_=(e b).symm x⊗ₜ(e a).symm y+(u a-u b)•((e b).symm y⊗ₜ(e a).symm x):=
     (hX (e b) (e a)).injective<|by
      simpa[iN,hX,congr_symm,map_add,map_smul] using (h a b x y).trans (eB ..)
    simp[f,P,E,swapHead,iN,e3,hX,congr_symm,p,eB (u a) (u b),add_tmul,smul_tmul']
  generalize swapHead (t a) (t b) (t b) (t a) (t c) (R a b).1=g at G ⊢
  obtain⟨v,rfl⟩:=(f a b c).symm.surjective z;rw[cQ]
  exact d ((f a b c).symm.trans (g.trans (f b a c))).toLinearMap (P a b) G v
 have n a b c z:f a c b (swapTail (t a) ((t b).tensor (t c)) ((t c).tensor (t b)) (R b c).1 z)=
  Q b c (f a b c z):=by
  have G x y w:f a c b (swapTail (t a) ((t b).tensor (t c)) ((t c).tensor (t b)) (R b c).1
    ((f a b c).symm (x⊗ₜ(y⊗ₜw))))=x⊗ₜiN (e c) (e b) ((R b c).1 ((iN (e b) (e c)).symm (y⊗ₜw))):=by
    simp[f,swapTail,iN,e3,hX,congr_symm]
  generalize swapTail (t a) ((t b).tensor (t c)) ((t c).tensor (t b)) (R b c).1=g at G ⊢
  obtain⟨v,rfl⟩:=(f a b c).symm.surjective z;rw[cQ]
  exact d ((f a b c).symm.trans (g.trans (f a c b))).toLinearMap (Q b c)
   (fun x y w=>(G x y w).trans (zA (x ⊗ₜ ·) (h b c y w))) v
 exact zC fun z=>(f l j i).injective<|by
  dsimp only[coe_coe,LinearEquiv.trans_apply];rw[o j l i,n j i l,o i j l,n l i j,o i l j,n i j l]
  have q:=pV (u i) (u j) (u l);dsimp only[P,Q,E] at q ⊢
  dsimp only[cT] at q ⊢;generalize eS k⸨X⸩=Y,TensorProduct.assoc k⸨X⸩ W W W=F at q ⊢
  let c a b:=F.toLinearMap∘ₗ(Y (u a) (u b)).rTensor W∘ₗF.symm.toLinearMap
  let s a b:=(Y (u a) (u b)).lTensor W
  exact d (c j l∘ₗs i l∘ₗc i j) (s i j∘ₗc i l∘ₗs j l) q (f i j l z)

/-- Consistent GC deformation axioms for `yangianDeform`. -/
theorem yangianDeform_laws {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) :
    let tL := fun j : intervalJ m => fundRep k k⟦X⟧ (S.param j)
    (∀ j, Nonempty ((tL j).specializeZero.Iso (yangianGen k j))) ∧
    (∀ (i j : intervalJ m)
      (f : BialgRep.Hom ((tL i).tensor (tL j)).toLaurent ((tL i).tensor (tL j)).toLaurent),
      ∃ c : k⸨X⸩, f.toLinearMap = c • .id) ∧
    (∀ i j, (((tL i).tensor (tL j)).lattice).map
      (toPSLinearMap (deformRmat hm S i j).toLinearEquiv.toLinearMap) ≤
      ((tL j).tensor (tL i)).lattice) ∧
    (∀ i j, ¬ (((tL i).tensor (tL j)).lattice).map
      (toPSLinearMap (deformRmat hm S i j).toLinearEquiv.toLinearMap) ≤
      zScale 1 (((tL j).tensor (tL i)).lattice)) ∧
    (∀ i j, ∃ u : k⟦X⟧ˣ, (deformRmat hm S i j).toLinearEquiv.toLinearMap.comp
      (deformRmat hm S j i).toLinearEquiv.toLinearMap =
      (algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) * HahnSeries.single (S.alpha i j : ℤ) (1 : k)) •
        LinearMap.id) ∧
    YangBaxterEq tL (deformRmat hm S) :=
  ⟨h7 S,kJ hm S,iY hm S,g6 hm S,k5 hm S,i7 hm S⟩

/-- Consistent GC `k[[X]]`-deformation of `C_[0, m - 1]`. -/
noncomputable def yangianDeform {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) :
    ConsistentGCDeformation (yangianPBW k m hm) :=
  { tL := fun j => fundRep k k⟦X⟧ (S.param j)
    finite_tL := fun _ => Module.Finite.pi
    free_tL := fun _ => Module.Free.pi k⟦X⟧ _
    specialize_iso := (yangianDeform_laws hm S).1
    rmat := deformRmat hm S
    end_scalar := (yangianDeform_laws hm S).2.1
    rmat_maps_lattice := (yangianDeform_laws hm S).2.2.1
    rmat_not_in_max := (yangianDeform_laws hm S).2.2.2.1
    alpha := S.alpha
    rmat_comp := (yangianDeform_laws hm S).2.2.2.2.1
    yang_baxter := (yangianDeform_laws hm S).2.2.2.2.2 }
private noncomputable abbrev c9:= @yangianDeform k _ _
private def dE : ∀ n : ℕ, (Fin n → Fin 2) ≃ Fin (2 ^ n)
  | 0 => ⟨fun _=>⟨0,Nat.one_pos⟩, fun _ i=>i.elim0, fun _=>funext fun i=>i.elim0, fun x =>
      kF (Nat.lt_one_iff.mp x.2).symm⟩
  | n + 1 => let e:=dE n
    ⟨fun b=>⟨(b 0).1*2 ^ n+(e (b∘ .succ)).1,by
      have:=(e (b∘ .succ)).2;generalize b 0=c;fin_cases c<;>simp[Nat.pow_succ]<;>omega⟩,
     fun x=>Fin.cases ⟨x.1 / 2 ^ n,Nat.div_lt_of_lt_mul (Nat.pow_succ .. ▸x.2)⟩ (e.symm ⟨x.1 % 2
      ^ n,Nat.mod_lt _ (mB n)⟩),fun b=>funext<|Fin.cases (kF (rA (e
      _).2).1) fun j=>zB (show e.symm _=b∘ .succ by
        rw[show (⟨_,_⟩ : Fin _)=e _ from kF (rA (e _).2).2];simp) j,
     fun x=>kF<|show _+(e (e.symm _)).1=_ by simp[mul_comm,Nat.div_add_mod]⟩
private noncomputable def d5 (R : Type u) [CommRing R] [Algebra k R] : ∀ us : List R, (sC (fun u : R
 => sL k R u) us).V ≃ₗ[R] (Fin (2 ^ us.length) → R)
  | [] => ⟨⟨⟨fun c _=>c, fun _ _=>rfl⟩, fun _ _=>rfl⟩,(· ⟨0,Nat.one_pos⟩), fun _=>rfl, fun
      f => funext fun x => zA f (kF (Nat.lt_one_iff.mp x.2).symm)⟩
  | _ :: us => let e:=d5 R us;let N:=2^us.length
    have g (q:Fin 2) (y:Fin N) : q.1*N+y.1<2 ^ (us.length+1):=by
     have:=y.2;fin_cases q<;>simp[Nat.pow_succ,N]<;>omega
    let b:((Fin 2→R) ⊗[R] (sC (sL k R) us).V)→ₗ[R] (Fin (2 ^ (us.length+1))→R):=
      lift<|LinearMap.mk₂ R (fun v z x=>v ⟨x.1 / N,Nat.div_lt_of_lt_mul (Nat.pow_succ .. ▸
      x.2)⟩*e z ⟨x.1 % N,Nat.mod_lt _ (mB _)⟩) (fun _ _ _=>by ext;simp[add_mul]) (fun _ _
        _=>by ext;simp[mul_assoc]) (fun _ _ _=>by ext;simp[mul_add]) (fun _ _
      _=>by ext;simp[mul_left_comm])
    let a (q:Fin 2) : (Fin (2 ^ (us.length+1))→R)→ₗ[R] ((Fin 2→R) ⊗[R] _):=qZ R _ _
      (dD q 1)∘ₗ e.symm.toLinearMap∘ₗ ⟨⟨fun f y=>f ⟨q.1*N+y.1,g q y⟩,fun _ _=>rfl⟩,fun _ _=>rfl⟩
    .ofLinearMap b (a 0+a 1) (zC fun f=>funext fun x=>by
     generalize d:(⟨x.1 / N,Nat.div_lt_of_lt_mul (Nat.pow_succ .. ▸x.2)⟩ : Fin 2)=q
     have h:q.1*N+x.1 % N=x.1:=by rw[←d,mul_comm,Nat.div_add_mod]
     change b (a 0 f) x+b (a 1 f) x=f x
     fin_cases q<;>simpa[a,b,d,dD] using zA f (kF (by simpa using h)))
     (ext' fun v w=>by
       have q c:a c (b (v⊗ₜw))=(v c•dD c 1)⊗ₜw:=by
        have:(fun y:Fin N=>b (v⊗ₜw) ⟨c.1*N+y.1,g c y⟩)=v c•e w:=funext fun y=>
         mG _ (zA v (kF (rA y.2).1)) (zA _ (kF (rA y.2).2))
        simpa[a,tmul_smul,smul_tmul'] using zA (qZ R _ _ _∘e.symm) this
       exact(mG (· + ·) (q 0) (q 1)).trans<|(add_tmul ..).symm.trans<|zA (· ⊗ₜ[R]w)<|
        funext fun c=>show v 0*(dD 0 1:Fin 2→R) c+v 1*(dD 1 1:Fin 2→R) c= v c by
         fin_cases c<;>simp[dD])
private noncomputable def qB {R : Type u} [CommRing R] [Algebra k R] {α} (g : α → R) : ∀ l : List α,
 (sC (fun x => sL k R (g x)) l).V ≃ₗ[R] (sC (sL k R) (l.map g)).V
  | [] => .refl R R
  | _ :: l => (qB g l).lTensor _
private noncomputable def h8 {R : Type u} [CommRing R] [Algebra k R] {α} (g : α → R) (l : List α)
 : (sC (fun x => sL k R (g x)) l).V ≃ₗ[R] (Fin (2 ^ l.length) → R):=(qB g l).trans
 ((d5 R (l.map g)).trans (.piCongrLeft R (fun _=>R) (kY (zA _ (l.length_map g)))))
private lemma pI {R : Type u} [CommRing R] [Algebra k R] {α} (g : α → R) (a l) (v : Fin 2 → R) (w :
 (sC (sL k R <| g ·) l).V) (x : Fin (2 ^ (l.length + 1))) : h8 g (a :: l) (v ⊗ₜ w) x = v ⟨x.1 / 2 ^
 l.length, Nat.div_lt_of_lt_mul (Nat.pow_succ .. ▸ x.2)⟩ * h8 g l w ⟨x.1 % 2 ^ l.length, Nat.mod_lt
 _ (mB _)⟩ := by
 have p {c d} (h:c=d) (f:Fin c→R) i :
  LinearEquiv.piCongrLeft R (fun _=>R) (kY h) f i=f ⟨i.1,h▸i.2⟩:=by subst h;rfl
 let n:=l.length;let s:=l.map g;let F:=d5 R s (qB g l w)
 have h:=l.length_map g
 exact(p (zA (2 ^ ·) ((a::l).length_map g)) (d5 R (g a::s) (v⊗ₜqB g l w)) x).trans<|mG (· * ·)
    (zA v (kF (show x.1/2^s.length=x.1/2^n by rw[h])))<|
    (zA F (kF (show x.1 % 2^s.length=x.1 % 2^n by rw[h]))).trans
      (p (zA (2 ^ ·) h) F ⟨x.1 % 2^n,Nat.mod_lt _ (mB n)⟩).symm
private lemma nG {R : Type u} [CommRing R] [Algebra k R] {α} (g : α → R) (a l) (v : Fin 2 → R) (w
  : (sC (sL k R <| g ·) l).V) (b) : h8 g (a :: l) (v ⊗ₜ w) (dE _ b) = v (b 0) *
 h8 g l w (dE _ (b ∘ .succ)):=let⟨p,q⟩:=rA (dE _ (b ∘ .succ)).2
  (pI g a l v w _).trans (mG _ (zA v (kF p)) (zA _ (kF q)))
private noncomputable abbrev b3 {m} (S : hY k m):=sC (i5<|t8 S ·)
private noncomputable abbrev b9 {m}:=sC (tC k (m:=m))
private noncomputable def oM {m} (S : hY k m) : ∀ a, Iso (b3 S a).toLaurent (sC (sL k k⸨X⸩ <| t9 S
 ·) a)
  | [] => let e:=AlgebraTensorModule.rid k⟦X⟧ k⸨X⸩ k⸨X⸩
    ⟨e,bX _ fun p q n _=>qA (e.toLinearMap∘ₗ ((b3 S []).act _).baseChange k⸨X⸩)
      ((unit k _ k⸨X⸩).act _∘ₗ e.toLinearMap) fun(x:k⟦X⟧)=>by
       have z:mA k (tMode k p q n)=0:=by simp[bD];omega
       change e ((1:k⸨X⸩) ⊗ₜ (mA k _•x))=algebraMap k k⸨X⸩ (mA k _)•e (1 ⊗ₜ x)
       simp[z]⟩
  | j::l=>rE.trans ((fB 1 (t8 S j)).tensor (oM S l))
private noncomputable def oN {m : ℕ} (S : tS k m) (ε : List (s6 m)) : (sC
 (fun j => sL k k⟦X⟧ (t8 S j)) ε).V ≃ₗ[k⟦X⟧] (Fin (2 ^ ε.length) → k⟦X⟧):=h8 (t8 S) ε
private noncomputable abbrev g8:= @oN k _ _
private noncomputable def g7 {m : ℕ} (S : tS k m) (ε : List (s6 m)) : (sC
 (fun j => sL k k⟦X⟧ (t8 S j)) ε).toLaurent.V ≃ₗ[k⸨X⸩] (Fin (2 ^ ε.length) → k⸨X⸩) :=
 (oM S ε).1.trans (h8 (t9 S) ε)
private noncomputable abbrev b6:= @g7 k _ _
private lemma i6 {m} {S : hY k m} {c : List (iX m)} : ∀ x, b6 S c ((b3 S
 c).latEmbed x) = aA k _ (g8 S c x):=by induction c with
  | nil=>
    exact fun x:k⟦X⟧=>funext fun _=>show x•(1:k⸨X⸩)=_ from (fX ..).trans (mul_one _)
  | cons j c g=>
    let L:=(b6 S (j::c)).toLinearMap.toAddMonoidHom.comp
      (b3 S (j::c)).latEmbed.toAddMonoidHom
    let R:=aA k _∘ₗ (g8 S (j::c)).toLinearMap
    refine fun x=>TensorProduct.induction_on (motive:=fun z=>L z=R z) x
      (L.map_zero.trans R.map_zero.symm) (fun v w=>funext fun i=> ?_) fun _ _ a b=>
      (L.map_add ..).trans ((mG (· + ·) a b).trans (R.map_add ..).symm)
    exact
      have h:(oM S (j::c)).1 ((1:k⸨X⸩) ⊗ₜ (v ⊗ₜ w))=(b7∘v) ⊗ₜ (oM S c).1 ((1 :
        k⸨X⸩) ⊗ₜ w):=(zA (hX (f4 _) (oM S c).1) (uV (i5 _) (b3 S c) v w)).trans<|
        (congr_tmul ..).trans (zA (· ⊗ₜ _) (funext fun _=>one_mul _))
      (zB (zA (h8 (t9 S) (j::c)) h) i).trans<|(pI (t9 S) j c _ _ i).trans<| (zA _ (zB (g w)
       _)).trans ((zA b7 (pI (t8 S) j c v w i)).trans (map_mul ..)).symm
private noncomputable def eG {m : ℕ} (S : tS k m) (ε : List (s6 m)) : (sC
 (fun j => sL k k⟦X⟧ (t8 S j)) ε).specializeZero.V ≃ₗ[k] (Fin (2 ^ ε.length) → k) :=
  let t:=g8 S ε;let a:=aY k _∘ₗ t.toLinearMap.restrictScalars k
  (quotEquivOfEq (b3 S ε).maxIdealSub (ker a)<|oK fun _=>⟨fun⟨y,e⟩=>mem_ker.mpr<|e▸
    funext fun i=>by simp[a,aY],fun h=>by
     choose g e using fun i=>X_dvd_iff.mpr (zB (mem_ker.mp h) i)
     exact⟨t.symm g,t.injective<|funext fun i=>
      (t.map_smul X _▸zB (zA (X• ·) (cQ t g)) i).trans (e i).symm⟩⟩).trans
    (a.quotKerEquivOfSurjective fun
    v=>⟨t.symm (C∘v),by ext;simp[a,aY]⟩)
private noncomputable abbrev b4:= @eG k _ _
private lemma c6 {m : ℕ} (S : tS k m) (ε : List (s6 m)) (x : (sC
 (fun j => sL k k⟦X⟧ (t8 S j)) ε).V) : eG S ε ((sC (fun j => sL k k⟦X⟧
 (t8 S j)) ε).evZero x) = aY k (Fin (2 ^ ε.length)) (oN S ε x):=rfl
private noncomputable def a5 {m : ℕ} (ε : List (s6 m)) : (sC (tC k) ε).V
 ≃ₗ[k] (Fin (2 ^ ε.length) → k):=h8 (fun j:s6 m=>(((j : ℤ)-1 : ℤ):k)) ε
private noncomputable def dP {m : ℕ} (S : tS k m) (ε : List (s6 m)) :
 Iso (sC (fun j => sL k k⟦X⟧ (t8 S j)) ε).specializeZero (sC (tC k) ε) :=
  ⟨(eG S ε).trans (a5 ε).symm,bX _ fun p q n _=>nF fun x=>(a5
  ε).injective<|(cQ (a5 ε) _).trans<|by
      let d:k⟦X⟧ →+* k:=i4;let i:=tMode k;let h:=a5 (k:=k) (m:=m)
      let f (a:iX m):k:=((a.1-1:ℤ):k)
      have B a b c r (v:eJ k) t:d ((sL k k⟦X⟧ a).act (i b c r) v t)=
        (sL k k (d a)).act (i b c r) (d∘v) t:=by
        let _:=ratAlgOf k k⟦X⟧;let _:=ratAlgOf k k
        have g:fG d (invShiftSeries a)=invShiftSeries (d a):=by
         ext (_ | _)<;>simp[invShiftSeries,d]
        have o:fG d (spinNormSeries 1 a)=spinNormSeries 1 (d a):=by
         simp only[spinNormSeries,Finset.range_one,Finset.prod_singleton,Nat.cast_zero,
          add_zero,normShift]
         exact(map_subst (cN a) _).trans (mG _ g<|by
           ext;simp)
        rw[cP 1,cP 1];change d (spinModeEnd k⟦X⟧ 1 a b c r v t)=spinModeEnd k 1 (d a) b c r (d∘v) t
        simp only[spinModeEnd,zK,zL,qX,bN,bJ,a9,map_add,map_mul,apply_ite d,map_zero, ←coeff_map
         d,o,g,Nat.sub_self,Nat.cast_zero,add_zero]
        exact zA (_+_* ·) (show d (spinLaxEnd k⟦X⟧ 1 b c v t)=spinLaxEnd k 1 b c (d∘v) t by
          unfold spinLaxEnd;split_ifs<;>simp[d,zI,apply_ite d])
      let e l:=aY k _∘ₗ(g8 S l).toLinearMap.restrictScalars k
      refine(show ∀ x p q n,e ε ((b3 S ε).act (i p q n) x)=
        h ε ((b9 ε).act (i p q n) ((h ε).symm (e ε x))) from ?_) x p q n
      clear! x p q n;induction ε with
      | nil=>
        intro x p q n
        exact((e []).map_smul (mA k _) x).trans (((h []).map_smul ..).trans (zA _ (cQ (h [])
         _))).symm
      | cons j l s=>
        intro x p q n
        let P:(b3 S (j::l)).V→ₗ[k]_:=e (j::l)∘ₗ((b3 S (j::l)).act (i p q
          n)).restrictScalars k
        let Q:(b3 S (j::l)).V→ₗ[k]_:=(h (j::l)).toLinearMap∘ₗ(b9 (j::l)).act
          (i p q n)∘ₗ(h (j::l)).symm.toLinearMap∘ₗe (j::l)
        refine TensorProduct.induction_on (motive:=fun z=>P z=Q z) x (P.map_zero.trans
          Q.map_zero.symm) (fun v w=>?_) fun _ _ a b=>(P.map_add ..).trans ((mG (· + ·) a
          b).trans (Q.map_add ..).symm)
        have H u y r:=(zA d (pI (k:=k) (t8 S) j l u y r)).trans (map_mul d ..)
        have E:(h (j::l)).symm (e (j::l) (v⊗ₜw))=(d∘v)⊗ₜ(h l).symm (e l w):=(h
          _).injective<|funext fun r=>(zB (cQ (h _) _) r).trans<|(H v w r).trans
          ((pI (k:=k) f j l (d∘v) _ r).trans (zA _ (zB (cQ (h l) (e l w)) _))).symm
        refine(zA (e _) (bW (i5 _) (b3 S l) p q n v w)).trans<|Eq.trans ?_ (zA (h _)<|(zA _ E).trans
         (bW (tC k j) (b9 l) p q n (d∘v) _)).symm
        refine(map_sum (e _) ..).trans<|Eq.trans ?_ (map_sum (h _) ..).symm
        refine dY rfl fun c _=>(map_sum (e _) ..).trans<|Eq.trans ?_ (map_sum (h _) ..).symm
        refine dY rfl fun t _=>funext fun r=>
          (H _ _ r).trans<|Eq.trans ?_ (pI (k:=k) f j l _ _ r).symm
        rw[show d (h8 S.param l _ _)=_ from zB (s w c q (n-t)) _,B (S.param j) p c t v,
          show d (t8 S j)=f j by simp[DeformSpec.param,d,f,S.const_zero]];rfl⟩
private noncomputable abbrev nH:= @dP k _ _
private def aG (n p : ℕ) (hp : p + 1 < n) : Perm (Fin (2 ^ n)):=(dE
  n).symm.trans ((Equiv.arrowCongr (Equiv.swap ⟨p,by omega⟩ ⟨p+1,hp⟩) (.refl _)).trans
  (dE n))
private lemma vA {n} {a : Perm (Fin n)} (h : a.symm = a) : Involutive ((dE
 n).symm.trans ((arrowCongr a (.refl _)).trans (dE n))):=fun x=>by
  simp only[trans_apply,symm_apply_apply]
  refine(zA (dE n) (funext fun i=> ?_)).trans ((dE n).apply_symm_apply x)
  change (dE n).symm x (a.symm (a.symm i))=_;nth_rw 1 [h];simp
private lemma e8 (n p : ℕ) (hp : p + 1 < n) : aG n p hp ⟨0,
 Nat.two_pow_pos n⟩ = ⟨0, Nat.two_pow_pos n⟩ := by
 have z r:dE r 0=⟨0,mB r⟩:=by
  induction r with
  | zero=>rfl
  | succ r ih=>exact kF (by change 0*_+(dE r 0).1=0;simp[ih])
 simp[←z n,aG];rfl
private def e9 (n : ℕ) : Perm (Fin (2 ^ n)):=(dE n).symm.trans ((arrowCongr Fin.revPerm
 (.refl _)).trans (dE n))
private lemma oO (n) : Involutive (e9 n):=vA rfl
private noncomputable def aU (R : Type*) [CommRing R] (n p : ℕ) (hp : p + 1 < n) : Matrix
 (Fin (2 ^ n)) (Fin (2 ^ n)) R:=of fun x y=>if y=aG n p hp x then 1 else 0
private def sZ (R) [CommRing R] (n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R:=of fun x y=>if y
 =e9 n x then 1 else 0
private lemma e5 (R : Type*) [CommRing R] (n p : ℕ) (hp : p + 1 < n) : aU R n
 p hp * aU R n p hp = 1:=(sW (vA (symm_swap ..))).2.1
private noncomputable def aL {m : ℕ} (S : tS k m) (n p : ℕ) (hp : p + 1 < n) (i j :
 s6 m) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k⟦X⟧:=1+(t8 S i-t8 S j)• aU k⟦X⟧ n p hp
omit [CharZero k] in
private lemma vJ {m} (S : hY k m) (n p : ℕ) (hp : p + 1 < n) (i j : iX m) (f : Fin (2 ^ n) → k⸨X⸩)
 (idx : Fin (2 ^ n)) : aC (aL S n p hp i j) f idx = f idx + (t9 S i - t9 S j) * f (aG n p hp idx) :=
 by
 let d0:=t8 S i-t8 S j;let φ:=algebraMap k⟦X⟧ k⸨X⸩;let y:=aG n p hp idx
 let dl:=t9 S i-t9 S j
 have h2 (x:Fin (2 ^ n)) : φ (aL S n p hp i j idx x)*f x=
   (if idx = x then f x else 0)+(if x = y then dl*f x else 0):=by
  have ha : aL S n p hp i j idx x = (if idx = x then 1 else 0)+(if x = y then d0 else 0):=by
   change (1 : Matrix _ _ k⟦X⟧) idx x+d0*(if x = y then 1 else 0) = _
   rw[one_apply];by_cases hB : x = y
   · rw[jW hB,jW hB,mul_one]
   · rw[jP hB,jP hB,mul_zero]
  rw[ha,map_add,kH];refine mG (· + ·) ?_ ?_
  · by_cases hA : idx = x
    · rw[jW hA,jW hA,map_one,one_mul]
    · rw[jP hA,jP hA,map_zero,zero_mul]
  · by_cases hB : x = y
    · rw[jW hB,jW hB];exact zA (· *f x) (map_sub φ (t8 S i) (t8 S j))
    · rw[jP hB,jP hB,map_zero,zero_mul]
 change ∑ x:Fin (2 ^ n),φ (aL S n p hp i j idx x)*f x=_
 exact(dY rfl fun x _=>h2 x).trans (sum_add_distrib.trans
  (mG (· + ·) ((sum_ite_eq univ idx f).trans (jW (lM idx)))
   ((lU univ y fun x=>dl*f x).trans (jW (lM y)))))
omit [CharZero k] in
private lemma vV {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module k⸨X⸩ A]
  [Module k⸨X⸩ B] (F G : (A ⊗[k⸨X⸩] B) →ₗ[k⸨X⸩] k⸨X⸩) (h : ∀ a b, F (a ⊗ₜ b) = G (a ⊗ₜ b))
 (z) : F z = G z:=DFunLike.congr_fun (TensorProduct.ext' h) z
omit [CharZero k] in
private lemma vW {A : Type u} [Ring A] [Bialgebra k A] (M N₁ N₂ : r8 k A k⟦X⟧) {U V₁ V₂ Z₁ Z₂ : Type
 u} [AddCommGroup U] [Module k⸨X⸩ U] [AddCommGroup V₁] [Module k⸨X⸩ V₁] [AddCommGroup V₂] [Module
 k⸨X⸩ V₂] [AddCommGroup Z₁] [Module k⸨X⸩ Z₁] [AddCommGroup Z₂] [Module k⸨X⸩ Z₂] (f : M.toLaurent.V
 ≃ₗ[k⸨X⸩] U) (h₁ : N₁.toLaurent.V ≃ₗ[k⸨X⸩] V₁) (h₂ : N₂.toLaurent.V ≃ₗ[k⸨X⸩] V₂) (q : N₁.toLaurent.V
 ≃ₗ[k⸨X⸩] N₂.toLaurent.V) (e₁ : (M.tensor N₁).toLaurent.V ≃ₗ[k⸨X⸩] (U ⊗[k⸨X⸩] V₁)) (he₁ : ∀ w, e₁ w
 = hX f h₁ (e3 M N₁ w)) (e₂ : (M.tensor N₂).toLaurent.V ≃ₗ[k⸨X⸩] (U ⊗[k⸨X⸩] V₂)) (he₂ : ∀ w, e₂ w =
 hX f h₂ (e3 M N₂ w)) (sw1 : (M.tensor N₁).toLaurent.V ≃ₗ[k⸨X⸩] (M.tensor N₂).toLaurent.V) (hsw : ∀
 w, sw1 w = swapTail M N₁ N₂ q w) (d : k⸨X⸩) (p₀ : Z₂ →ₗ[k⸨X⸩] k⸨X⸩) (p₁ p₂ : Z₁ →ₗ[k⸨X⸩] k⸨X⸩) (g₁
 : (U ⊗[k⸨X⸩] V₁) ≃ₗ[k⸨X⸩] Z₁) (g₂ : (U ⊗[k⸨X⸩] V₂) ≃ₗ[k⸨X⸩] Z₂) (hr : ∀ (u : U) (t : V₁), p₀ (g₂ (u
 ⊗ₜ h₂ (q (h₁.symm t)))) = p₁ (g₁ (u ⊗ₜ t)) + d * p₂ (g₁ (u ⊗ₜ t))) (z : U ⊗[k⸨X⸩] V₁) : p₀ (g₂ (e₂
 (sw1 (e₁.symm z)))) = p₁ (g₁ z) + d * p₂ (g₁ z) := by
 let F:(U ⊗[k⸨X⸩] V₁)→ₗ[k⸨X⸩] k⸨X⸩:=
  p₀ ∘ₗ g₂.toLinearMap∘ₗ ((e₁.symm.trans sw1).trans e₂).toLinearMap
 let G:(U ⊗[k⸨X⸩] V₁)→ₗ[k⸨X⸩] k⸨X⸩:=(p₁+d•p₂)∘ₗ g₁.toLinearMap
 refine vV F G (fun u t=> ?_) z
 have hs:e₁.symm (u ⊗ₜ t)=(e3 M N₁).symm (f.symm u ⊗ₜ h₁.symm t):=
  e₁.injective (by rw[e₁.apply_symm_apply,he₁];simp[hX])
 have ht:e₂ (sw1 (e₁.symm (u ⊗ₜ t)))=u ⊗ₜ h₂ (q (h₁.symm t)):=by
  rw[hs,hsw,he₂];simp[swapTail,e3,hX]
 exact(zA (fun y=>p₀ (g₂ y)) ht).trans (hr u t)
omit [CharZero k] in
private lemma wJ {A : Type u} [Ring A] [Bialgebra k A] (M₁ M₂ Q : r8 k A k⟦X⟧) {U₁ U₂ W Z₁ Z₂ : Type
 u} [AddCommGroup U₁] [Module k⸨X⸩ U₁] [AddCommGroup U₂] [Module k⸨X⸩ U₂] [AddCommGroup W] [Module
 k⸨X⸩ W] [AddCommGroup Z₁] [Module k⸨X⸩ Z₁] [AddCommGroup Z₂] [Module k⸨X⸩ Z₂] (f₁ : M₁.toLaurent.V
 ≃ₗ[k⸨X⸩] U₁) (f₂ : M₂.toLaurent.V ≃ₗ[k⸨X⸩] U₂) (q : Q.toLaurent.V ≃ₗ[k⸨X⸩] W) (e₁₂ : (M₂.tensor
 Q).toLaurent.V ≃ₗ[k⸨X⸩] (U₂ ⊗[k⸨X⸩] W)) (he₁₂ : ∀ w, e₁₂ w = hX f₂ q (e3 M₂ Q w)) (e₁ : (M₁.tensor
 (M₂.tensor Q)).toLaurent.V ≃ₗ[k⸨X⸩] (U₁ ⊗[k⸨X⸩] (U₂ ⊗[k⸨X⸩] W))) (he₁ : ∀ w, e₁ w = hX f₁ e₁₂ (e3
 M₁ (M₂.tensor Q) w)) (e₂₂ : (M₁.tensor Q).toLaurent.V ≃ₗ[k⸨X⸩] (U₁ ⊗[k⸨X⸩] W)) (he₂₂ : ∀ w, e₂₂ w =
 hX f₁ q (e3 M₁ Q w)) (e₂ : (M₂.tensor (M₁.tensor Q)).toLaurent.V ≃ₗ[k⸨X⸩] (U₂ ⊗[k⸨X⸩] (U₁ ⊗[k⸨X⸩]
 W))) (he₂ : ∀ w, e₂ w = hX f₂ e₂₂ (e3 M₂ (M₁.tensor Q) w)) (R0 : (M₁.tensor M₂).toLaurent.V
 ≃ₗ[k⸨X⸩] (M₂.tensor M₁).toLaurent.V) (sw0 : (M₁.tensor (M₂.tensor Q)).toLaurent.V ≃ₗ[k⸨X⸩]
 (M₂.tensor (M₁.tensor Q)).toLaurent.V) (hsw : ∀ w, sw0 w = swapHead M₁ M₂ M₂ M₁ Q R0 w) (d : k⸨X⸩)
 (c₁ : U₁ → U₂) (c₂ : U₂ → U₁) (hR : ∀ (u : U₁) (v : U₂), ((e3 M₂ M₁).trans (hX f₂ f₁)) (R0 (((e3 M₁
 M₂).trans (hX f₁ f₂)).symm (u ⊗ₜ v))) = c₁ u ⊗ₜ c₂ v + d • (v ⊗ₜ u)) (p₀ : Z₂ →ₗ[k⸨X⸩] k⸨X⸩) (p₁ p₂
 : Z₁ →ₗ[k⸨X⸩] k⸨X⸩) (g₁ : (U₁ ⊗[k⸨X⸩] (U₂ ⊗[k⸨X⸩] W)) ≃ₗ[k⸨X⸩] Z₁) (g₂ : (U₂ ⊗[k⸨X⸩] (U₁ ⊗[k⸨X⸩]
 W)) ≃ₗ[k⸨X⸩] Z₂) (hr : ∀ (u : U₁) (v : U₂) (t : W), p₀ (g₂ (c₁ u ⊗ₜ (c₂ v ⊗ₜ t))) + d * p₀ (g₂ (v
 ⊗ₜ (u ⊗ₜ t))) = p₁ (g₁ (u ⊗ₜ (v ⊗ₜ t))) + d * p₂ (g₁ (u ⊗ₜ (v ⊗ₜ t)))) (z : U₁ ⊗[k⸨X⸩] (U₂ ⊗[k⸨X⸩]
 W)) : p₀ (g₂ (e₂ (sw0 (e₁.symm z)))) = p₁ (g₁ z) + d * p₂ (g₁ z) := by
 let F:(U₁ ⊗[k⸨X⸩] (U₂ ⊗[k⸨X⸩] W))→ₗ[k⸨X⸩] k⸨X⸩:=
  p₀ ∘ₗ g₂.toLinearMap∘ₗ ((e₁.symm.trans sw0).trans e₂).toLinearMap
 let G:(U₁ ⊗[k⸨X⸩] (U₂ ⊗[k⸨X⸩] W))→ₗ[k⸨X⸩] k⸨X⸩:=(p₁+d•p₂)∘ₗ g₁.toLinearMap
 refine vV F G (fun u=>vV (F∘ₗ TensorProduct.mk k⸨X⸩ _ _ u)
  (G∘ₗ TensorProduct.mk k⸨X⸩ _ _ u) fun v t=> ?_) z
 have hs:e₁.symm (u ⊗ₜ (v ⊗ₜ t))=
   (e3 M₁ (M₂.tensor Q)).symm (f₁.symm u ⊗ₜ (e3 M₂ Q).symm (f₂.symm v ⊗ₜ q.symm t)):=
  e₁.injective (by rw[e₁.apply_symm_apply,he₁];simp[he₁₂,hX])
 have hw:M₂.toLaurentTensorEquiv M₁ (R0 ((M₁.toLaurentTensorEquiv M₂).symm
   (f₁.symm u ⊗ₜ f₂.symm v)))=f₂.symm (c₁ u) ⊗ₜ f₁.symm (c₂ v)+d•(f₂.symm v ⊗ₜ f₁.symm u):=
  (TensorProduct.congr f₂ f₁).injective
   (by simpa[e3,hX,map_add,map_smul,TensorProduct.congr_tmul] using hR u v)
 have ht:e₂ (sw0 (e₁.symm (u ⊗ₜ (v ⊗ₜ t))))= c₁ u ⊗ₜ (c₂ v ⊗ₜ t)+d•(v ⊗ₜ (u ⊗ₜ t)):=by
  rw[hs,hsw,he₂];simp[he₂₂,e3,hX,swapHead,hw,TensorProduct.add_tmul,TensorProduct.smul_tmul']
 exact(zA (fun y=>p₀ (g₂ y)) ht).trans (by simpa[G,map_add,map_smul] using hr u v t)
private lemma vB {m} (H : m ≤ 3) (S : hY k m) (r i j o) (q : r.length + 1 < _) (z : (b3 S (r ++ i ::
 j :: o)).toLaurent.V) : (fun x : Fin (2 ^ (r ++ i :: j :: o).length) => b6 S _ ((c9 H S).adjSwap r
 i j o z) ⟨x.1, by
 have:=x.2;simp_all⟩)=aC (aL S _ r.length q i j) (b6 S _ z):=by
  let e l:=(oM S l).1;let d:=t9 S i-t9 S j;let E:=dE
  let g:=h8 (k:=k) (t9 S);let U c:=c++i::j::o;let V c:=c++j::i::o
  have he (x:iX m) (l:List (iX m)) (w) :
    e (x::l) w=hX (f4 (t8 S x)) (e l) (e3 (i5 (t8 S x)) (b3 S l) w):=LinearEquiv.trans_apply w
  let c₁ : (sL k k⸨X⸩ (t9 S i)).V→(sL k k⸨X⸩ (t9 S j)).V:=id
  let c₂ : (sL k k⸨X⸩ (t9 S j)).V→(sL k k⸨X⸩ (t9 S i)).V:=id
  have hB (u:(sL k k⸨X⸩ (t9 S i)).V) (v:(sL k k⸨X⸩ (t9 S j)).V) :
      ((e3 (i5 (t8 S j)) (i5 (t8 S i))).trans (hX (f4 (t8 S j)) (f4 (t8 S i))))
      ((t7 H S i j).1 (((e3 (i5 (t8 S i)) (i5 (t8 S j))).trans (hX (f4 (t8 S i)) (f4 (t8 S
       j)))).symm (u ⊗ₜ v)))=
      c₁ u ⊗ₜ c₂ v+d•(v⊗ₜ[k⸨X⸩]u):=
    (((sY S i j _).trans (zA _ (cQ (oL S i j).1 _))).trans (eB (t9 S i) (t9 S j) u v))
  let sw (R':((i5 (t8 S i)).tensor (i5 (t8 S j))).toLaurent.V ≃ₗ[k⸨X⸩]
      ((i5 (t8 S j)).tensor (i5 (t8 S i))).toLaurent.V) :
      ∀ c,(b3 S (U c)).toLaurent.V ≃ₗ[k⸨X⸩] (b3 S (V c)).toLaurent.V:=fun c=>
    c.recOn (swapHead _ _ _ _ _ R') fun _ _ q=>swapTail _ _ _ q
  have hsw:∀ c,(c9 H S).adjSwap c i j o=sw (t7 H S i j).1 c:=fun c=>by
   induction c with | nil=>rfl | cons _ _ ih=>exact zA (swapTail _ _ _) ih
  rw[hsw r];clear hsw;generalize (t7 H S i j).1=R0 at hB ⊢
  have y c:∀ (p:c.length+1<(U c).length) (A:(V c).length=(U c).length) (b:Fin (U c).length→Fin 2) w,
      g (V c) (e (V c) (sw R0 c ((e (U c)).symm w))) (E _ (b∘kY A))=
      g (U c) w (E _ b)+d*g (U c) w (E _ (b∘swap ⟨c.length,by omega⟩ ⟨_,p⟩)):=by
   induction c with
   | nil=>
    intro p A b z0
    refine wJ (i5 (t8 S i)) (i5 (t8 S j)) (b3 S o) (f4 (t8 S i)) (f4 (t8 S j))
      (e o) (e (j::o)) (he j o) (e (i::j::o)) (he i (j::o)) (e (i::o)) (he i o)
      (e (j::i::o)) (he j (i::o)) R0 (sw R0 []) (fun _=>rfl) d
      c₁ c₂ hB (.proj (E _ (b∘kY A))) (.proj (E _ b))
      (.proj (E _ (b∘swap ⟨0,by omega⟩ ⟨1,p⟩))) (g (i::j::o)) (g (j::i::o))
      (fun u v t=> ?_) z0
    have n2 (x y:iX m) (u':(sL k k⸨X⸩ (t9 S x)).V)
        (v':(sL k k⸨X⸩ (t9 S y)).V) (b':Fin (o.length+2)→Fin 2) :
        g (x::y::o) (u' ⊗ₜ (v' ⊗ₜ t)) (E _ b')=
          u' (b' 0)*(v' (b' 1)*g o t (E _ fun s=>b' s.succ.succ)):=
      (nG (t9 S) x (y::o) u' (v' ⊗ₜ t) b').trans
        (zA (u' (b' 0)* ·) (nG (t9 S) y o v' t (b'∘ .succ)))
    let f0:Fin (o.length+2):=0;let f1:Fin (o.length+2):=1
    let swp:Perm (Fin (o.length+2)):=Equiv.swap f0 f1
    have h2:(fun s:Fin o.length=>b (swp s.succ.succ))=fun s=>b s.succ.succ:=
      funext fun s=>zA b (swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h=>by have:=zA Fin.val h;change s.1+2=1 at this;omega))
    have s0:b (swp f0)=b f1:=zA b (swap_apply_left f0 f1)
    have s1:b (swp f1)=b f0:=zA b (swap_apply_right f0 f1)
    refine(mG (fun x y=>x+d*y) (n2 j i (c₁ u) (c₂ v) (b∘kY A))
      (n2 j i v u (b∘kY A))).trans (Eq.trans ?_
        (mG (fun x y=>x+d*y) (n2 i j u v b) (n2 i j u v (b∘swp))).symm)
    dsimp only[c₁,c₂,id,Function.comp_apply,finCongr_apply,Fin.cast_mk]
    change u (b f0)*(v (b f1)*g o t (E _ fun s=>b s.succ.succ))+
      d*(v (b f0)*(u (b f1)*g o t (E _ fun s=>b s.succ.succ)))=
      u (b f0)*(v (b f1)*g o t (E _ fun s=>b s.succ.succ))+
      d*(u (b (swp f0))*(v (b (swp f1))*g o t (E _ fun s=>b (swp s.succ.succ))))
    rw[h2,s0,s1];ring
   | cons a c s=>
    intro p A b z0;clear hB c₁ c₂
    let w:=Equiv.swap (⟨c.length+1,by simp[U]⟩ : Fin (U (a::c)).length) ⟨_,p⟩
    have hrc:∀ (u:(sL k k⸨X⸩ (t9 S a)).V) (t:(sC (fun x=>sL k k⸨X⸩ (t9 S x)) (U c)).V),
        g (a::V c) (u ⊗ₜ e (V c) (sw R0 c ((e (U c)).symm t))) (E _ (b∘kY A))=
          g (a::U c) (u ⊗ₜ t) (E _ b)+d*g (a::U c) (u ⊗ₜ t) (E _ (b∘w)):=by
      intro u t
      have n:(b∘ .succ)∘Equiv.swap ⟨c.length,by simp⟩ ⟨c.length+1,by simp⟩=
        (b∘w)∘ .succ:=
        funext fun _=>zA b<|kF<|by
          simp[w,swap_apply_def];split_ifs<;>simp_all[Fin.ext_iff]
      have h:b (w (0:Fin (a::U c).length))=b (0:Fin (a::U c).length):=
        zA b<|swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (Nat.zero_ne_add_one _)) (Fin.ne_of_val_ne
         (Nat.zero_ne_add_one _))
      have hs0:g (V c) (e (V c) (sw R0 c ((e (U c)).symm t)))
          (E _ ((b∘kY A)∘ .succ))=g (U c) t (E _ (b∘ .succ))+
          d*g (U c) t (E _ ((b∘ .succ)∘Equiv.swap ⟨c.length,by simp[U]⟩
            ⟨c.length+1,by simp[U]⟩)):=
        (zA (fun q=>g (V c) (e (V c) (sw R0 c ((e (U c)).symm t))) (E _ q))
          (funext fun _=>rfl)).trans (s (by simp[U]) (by simp[U,V]) (b∘ .succ) t)
      refine(nG (t9 S) a (V c) u _ (b∘kY A)).trans (Eq.trans ?_
        (mG (fun x y=>x+d*y) (nG (t9 S) a (U c) u t b) (nG (t9 S) a (U c) u t (b∘w))).symm)
      dsimp only[g,E] at hs0
      rw[hs0,←zA (h8 S.lparam (U c) t<|dE _ ·) n,show u ((b∘w) (0:Fin (a::U c).length))=
        u (b (0:Fin (a::U c).length)) from zA u h,show (b∘finCongr A) (0:Fin (a::V c).length)=
        b (0:Fin (a::U c).length) from rfl]
      ring
    exact vW (i5 (t8 S a)) (b3 S (U c)) (b3 S (V c)) (f4 (t8 S a))
      (e (U c)) (e (V c)) (sw R0 c) (e (U (a::c))) (he a (U c)) (e (V (a::c)))
      (he a (V c)) (sw R0 (a::c)) (fun _=>rfl) d (LinearMap.proj (E _ (b∘kY A)))
      (LinearMap.proj (E _ b)) (LinearMap.proj (E _ (b∘w)))
      (g (U (a::c))) (g (V (a::c))) (fun u t=>hrc u t) z0
  refine funext fun x=> ?_;obtain⟨b,rfl⟩:=(E _).surjective x
  have C {a c} (h:a=c) p {w} : (⟨(E c p).1,w⟩ : Fin _)=E a (p∘kY h):=by
   subst h;rfl
  have hUVr:(V r).length=(U r).length:=by simp[U,V]
  have hy:=(zA (fun w=>g (V r) (e (V r) (sw R0 r w)) (E _ (b∘kY hUVr)))
    ((e (U r)).symm_apply_apply z).symm).trans (y r q hUVr b (e (U r) z))
  have hP:aG (U r).length r.length q (E _ b)=
      E _ (b∘Equiv.swap ⟨r.length,by omega⟩ ⟨r.length+1,q⟩):=by
   simp[aG,E];rfl
  exact(zA (b6 S (V r) _) (C hUVr b)).trans
    (hy.trans ((zA (fun t=>b6 S (U r) z (E _ b)+d*b6 S (U r) z t) hP.symm).trans
      (vJ S (U r).length r.length q i j (b6 S (U r) z) (E _ b)).symm))
private lemma rF {m d} {S : hY k m} {a b f} (g : (c9 d S).Intertwines a b f) (x z) : f ((sC (c9 d
 S).tL a).toLaurent.act x z) = (sC (c9 d S).tL b).toLaurent.act x (f z) := by
 let D:=c9 d S
 have h c (i j:iX m) s:∃ e:Iso (b3 S (c++i::j::s)).toLaurent (b3 S (c
   ++j::i::s)).toLaurent,e.1=D.adjSwap c i j s:=by
   induction c with
   | nil=>
    let l:=@rE k _
    exact⟨(((l ..).trans ((Iso.refl _).tensor (l ..))).trans (cX ..).symm).trans
     (((((((l ..).symm.trans (D.rmat i j)).trans (l ..)).tensor (.refl _)).trans
     (cX ..)).trans ((Iso.refl _).tensor (l ..).symm)).trans (l ..).symm),rfl⟩
   | cons r c t=>
    exact let⟨e,o⟩:=t
     ⟨(rE.trans ((Iso.refl _).tensor e)).trans rE.symm,by
      change _=swapTail ..;rw[←o];rfl⟩
 induction g with
 | refl=>rfl
 | step c i j s _ f _ _ t=>
  rcases h c i j s with⟨e,o⟩;dsimp;rw[←o];exact(zA f (e.2 x z)).trans (t _)
omit [CharZero k] in
private lemma vC {m} {S : hY k m} (n p a i j) : (aL S n p a i
 j).mulVec (dD ⟨0, mB n⟩ 1) = (1 + (t8 S i - t8 S j)) • dD ⟨0, mB n⟩ 1:=funext
  fun x=>by
  have q:aG n p a 0=0:=e8 n p a
  have e:(0:Fin (2^n))=aG n p a x↔x=0:=
    ⟨((aG n p a).injective<| ·.symm.trans q.symm),(·.symm▸q.symm)⟩
  rw[dD,mulVec_single_one];change aL S n p a i j x 0=_;simp[aL,aU,one_apply,zI,e];split_ifs<;>ring
private lemma vD {m J} {S : hY k m} {a b p q} (M : (c9 J S).Intertwines a b p) (N :
 (c9 J S).Intertwines a b q) : ∃ u : k⟦X⟧ˣ, p.toLinearMap = b7 u.val • q.toLinearMap := by
 let D:=c9 J S;let d n:Fin (2^n)→k⸨X⸩:=aA k _ (dD 0 1)
 let C c:=(b6 S c).symm (d c.length)
 have l {a b} {f} (y:D.Intertwines a b f) : ∃ u:k⟦X⟧ˣ,b6 S b (f (C a))=b7 u.val•d _:=by
  induction y with
  | refl=>
   exact⟨1,by rw[Units.val_one,_root_.map_one,one_smul];exact cQ (b6 S _) _⟩
  | step r i j s _ f B _ t=>
   rcases t with⟨v,w⟩;have u:IsUnit (1+(t8 S i-t8 S j)):=sX<|by
    rw[map_add,map_one,a7];exact_mod_cast (by
      intro h;have:0<D.alpha i j:=(dO S (by omega)).1
      rcases B with _ | ⟨_,_⟩<;>omega:1+(i.1-j)≠0)
   have H:=vB J S r i j s (by simp) (C _)
   rw[cQ (b6 S _),rD,show(0:Fin (2^(r++i::j::s).length))=⟨0,mB _⟩ from rfl,vC] at H
   have z:D.adjSwap r i j s (C _)=b7 u.unit.val•C _:=(b6 S _).injective<|funext
    fun x=>(zB H ⟨x.1,by have:=x.2;simp_all⟩).trans<|by
      rw[(b6 S _).map_smul,show b6 S _ (C _)=_ from cQ (b6 S _) _,IsUnit.unit_spec]
      by_cases e:x=0;· subst e;simp[d,aA,dD,zI,Algebra.smul_def,aF]
      simp[d,aA,dD,e]
   exact⟨u.unit*v,((zA (b6 S _<|f ·) z).trans<|(zA _ (f.map_smul ..)).trans<|
     ((b6 S _).map_smul ..).trans (zA _ w)).trans (by rw[kS,Units.val_mul,map_mul])⟩
 rcases l M with⟨g,G⟩;rcases l N with⟨e,F⟩
 rcases uZ J S a (oM S a) (q.symm.toLinearMap∘ₗp.toLinearMap) (fun x z=>q.injective<|
   (cQ q _).trans<|(rF M x z).trans<|(zA _ (cQ q
   _).symm).trans (rF N x _).symm) with⟨c,A⟩
 have o z:p z=c•q z:=(cQ q _).symm.trans ((zA q (A z)).trans (map_smul ..))
 have:=zB (G.symm.trans<|(zA (b6 S b) (o (C a))).trans<|((b6 S b).map_smul ..).trans (zA _ F)) 0
 have E:b7 g.val=c*b7 e.val:=by
  simpa[d,aA,dD,aF,b7] using this
 exact⟨g*e⁻¹,zC fun z=>(o z).trans<|zA (· •_)<|by
  rw[Units.val_mul,map_mul,E,aJ,←map_mul,←Units.val_mul,mul_inv_cancel,
   Units.val_one,_root_.map_one,mul_one]⟩
private def jN {m : ℕ} (hm : m ≤ 3) (S : tS k m) (n : ℕ) (ε₁ ε₂ : List (s6 m)) (A
 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k⟦X⟧) : Prop:= ∃ (h1 : ε₁.length=n) (h2 : ε₂.length=n)
 (f:(sC (yangianDeform hm S).tL ε₁).toLaurent.V ≃ₗ[k⸨X⸩] (sC (yangianDeform hm S).tL
 ε₂).toLaurent.V),(yangianDeform hm S).Intertwines ε₁ ε₂ f∧A.det≠0∧ ∀ z,(fun x:Fin (2 ^ n)
 =>g7 S ε₂ (f z) ⟨x.1,h2▸x.2⟩)=aC A (fun x:Fin (2 ^ n)=>g7 S ε₁ z ⟨x.1,h1▸x.2⟩)
private lemma gW {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) :
 jN hm S ε.length ε ε 1:=⟨rfl,rfl,.refl ..,.refl ε,by simp,fun _=>by
    ext;simp[aC,map_one]⟩
private inductive aN {m : ℕ} (S : tS k m) : ∀ n, List (s6 m) → List (s6 m) → Matrix (Fin (2 ^ n))
 (Fin (2 ^ n)) k⟦X⟧ → Prop
  | refl (n : ℕ) (ε : List (s6 m)) (h : ε.length = n) : aN S n ε ε 1
  | step {n : ℕ} (pre : List (s6 m)) (i j : s6 m) (post ε₃ : List (s6 m)) (h1 :
      (pre ++ i :: j :: post).length = n) (hji : (j : ℤ) < (i : ℤ)) (A : Matrix (Fin (2 ^ n)) (Fin
      (2 ^ n)) k⟦X⟧) : aN S n (pre ++ j :: i :: post) ε₃ A → aN S n (pre ++ i :: j :: post)
      ε₃ (A * aL S n pre.length (by simp [← h1]) i j)
private lemma aW {m : ℕ} (hm : m ≤ 3) (S : tS k m) {n : ℕ} {ε₁ ε₂ : List
  (s6 m)} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k⟦X⟧} (h : aN S n ε₁ ε₂ A) : jN hm
 S n ε₁ ε₂ A:=by induction h with
  | refl ε l=>exact l▸gW hm S ε
  | step a i j b g c s _ _ o=>
    rcases o with⟨_,x,f,t,w,r⟩;rcases uY S i j with⟨u,q⟩
    have p:a.length+1<n:=by simp[←c]
    exact⟨c,x,((c9 hm S).adjSwap a i j b).trans f,.step a i j b g f (if e:S.alpha i j=0
      then .inl e else .inr ⟨fK e,s⟩) t,by
        rw[mU];exact mN w fun e=>by
         simpa[e,q,u.ne_zero,X_ne_zero] using zA det (show aL S n _ p j i*
           aL S n _ p i j=(1-(t8 S i-t8 S j)^2)•1 by
           refine zF fun _ _=>?_
           simp[aL,add_mul,mul_add,smul_smul,e5,one_apply]
           split_ifs<;>ring).symm,
      fun z=>by
       rw[LinearEquiv.trans_apply,r];cases c;rw[vB hm S a i j b p z]
       simp[aC]⟩
private abbrev nI {m}:=aW (k:=k) (m:=m)
omit [CharZero k] in
private lemma sG {m} {S : hY k m} {n a b c A B} (g : aN S n a b A) (h : aN S n b
 c B) : aN S n a c (B * A):=by induction g with
  | refl=>simpa using h
  | step e i j f _ l q _ _ u=>rw[←zE];exact .step e i j f c l q _ (u h)
omit [CharZero k] in
private lemma sH {m} {S : hY k m} {n a b A} (h : aN S n a b A) : aN S n
 b.reverse a.reverse (sZ k⟦X⟧ n * Aᵀ * sZ k⟦X⟧ n) := by
 let P:=sZ k⟦X⟧ n;rcases sW (R:=k⟦X⟧) (oO n) with⟨_,o:P*P=1,s⟩
 induction h with
 | refl l c=>
  rw[transpose_one,mul_one,o];exact .refl n _ (length_reverse.trans c)
 | step e i j d _ f q B _ g=>
  have c:(d.reverse++i::j::e.reverse).length=n:=by simp[←f];omega
  have u:e.length+1<n:=by simp[←f]
  simp only[reverse_append,reverse_cons,pY,append_assoc] at g ⊢
  have r:P*aU k⟦X⟧ n e.length u*P=aU k⟦X⟧ n d.reverse.length (by simp
    [←c]):=(s _).trans<|zF fun x y=>if_congr (by
     rw[←(oO n).injective.eq_iff,oO n];simp only[e9,aG,trans_apply,symm_apply_apply]
     refine(zA (y= ·)<|zA (dE n)<|funext fun _=>zA ((dE n).symm x)<|kF ?_).to_iff
     have:d.length+e.length+2=n:=by simp[←f];omega
     simp[swap_apply_def];split_ifs<;>simp_all[Fin.ext_iff,Fin.rev]<;>omega) rfl rfl
  let Q:=aL S n d.reverse.length (by simp[←c]) i j
  have E:P*(B*aL S n e.length u i j)ᵀ*P=Q*(P*Bᵀ*P):=by
   simp only[Q,aL,transpose_mul,transpose_add,transpose_smul,show(aU k⟦X⟧ n
     e.length u)ᵀ=_ from(sW (vA (symm_swap ..))).1,kI,kH,mul_one,one_mul,
     Algebra.mul_smul_comm,Algebra.smul_mul_assoc,←r,←zE,o,zE _ P P];rfl
  exact E▸sG g (one_mul Q▸ .step d.reverse i j e.reverse _ c q 1 (.refl _ _ (by simp[←
    c])))
omit [CharZero k] in
private lemma tA {m} (u : m ≤ 3) (S : hY k m) (w) :
 ∃ A, aN S w.length (stdSeq (seqWeight w)) w A := by
 have s {n a b A} x (h:aN S n a b A):∃ B,aN S (n+1) (x::a) (x::b) B:=by
  induction h with
  | refl _ l=>exact⟨1,.refl _ _ (by simp[l])⟩
  | step z i j D E l q _ _ c=>
   exact let⟨B,g⟩:=c;⟨_,.step (x::z) i j D _ (by simp[←l]) q B g⟩
 let r (a b:iX m):=b.1≤a.1;let _:DecidableRel r:=fun _ _=>Int.decLe ..
 have:Std.Total r:=⟨fun _ _=>le_total ..⟩;have:IsTrans _ r:=⟨fun _ _ _=>flip le_trans⟩
 have d x (l:List _):∃ A,aN S (l.length+1) (l.orderedInsert r x) (x::l) A:=by
  induction l with
  | nil=>exact⟨1,by simpa using aN.refl (S:=S) 1 [x] rfl⟩
  | cons y l c=>
   rw[orderedInsert_cons];split_ifs with h;· exact⟨1,.refl _ _ rfl⟩
   rcases c with⟨_,f⟩;rcases s y f with⟨_,e⟩
   exact⟨_,sG e (.step [] y x l _ rfl (lt_of_not_ge h) 1 (.refl _ _ rfl))⟩
 have t (l:List _):∃ A,aN S l.length (l.insertionSort r) l A:=by
  induction l with
  | nil=>exact⟨1,by simpa using aN.refl (S:=S) 0 [] rfl⟩
  | cons x l c=>
   rcases c with⟨_,f⟩;rcases s x f with⟨_,e⟩
   rcases l.length_insertionSort (r:=r)▸d x (l.insertionSort r) with⟨_,o⟩
   rw[insertionSort_cons];exact⟨_,sG o e⟩
 exact(((List.perm_iff_count.mpr fun _=>by rw[←pG,bB u,pG] :
   (stdSeq (seqWeight w)).Perm w).trans (w.perm_insertionSort r).symm).eq_of_pairwise
    (fun _ _ _ _ p q=>zH (le_antisymm q p))
    (by rw[stdSeq];exact List.pairwise_flatMap.mpr ⟨fun _ _=>
      List.pairwise_replicate.mpr (.inr aB),(pairwise_sort _ _).imp fun h _ u _ v=>by
       rwa[(mem_replicate.mp u).2,(mem_replicate.mp v).2]⟩)
    (w.pairwise_insertionSort r)).symm▸t w
private lemma qC {m c} {S : hY k m} {a b p q} (M : (c9 c S).Intertwines a b p) (L : (c9 c
 S).Intertwines a b q) : (b3 S a).lattice.map (iF p.toLinearMap) ≤ (b3 S a).lattice.map (iF
 q.toLinearMap) ∧ comap (iF q.toLinearMap) (b3 S b).lattice ≤ comap (iF p.toLinearMap) (b3 S
 b).lattice :=
  have A s (u:k⟦X⟧) x:(b3 S s).latEmbed (u•x)=b7 u•_:=
    (map_smul ..).trans (algebraMap_smul k⸨X⸩ ..).symm
  let⟨u,e⟩:=vD M L
  ⟨by rintro _ ⟨_,⟨x,rfl⟩,rfl⟩;exact⟨_,⟨u.1•x,rfl⟩,
        ((zA q (A ..)).trans (q.map_smul ..)).trans (zD e _).symm⟩,
   fun z ⟨x,r⟩=>⟨u.1•x,(A ..).trans (r.symm▸(zD e z).symm)⟩⟩
private lemma qD {m} {S : hY k m} {l} (z) : z ∈ (b3 S l).lattice ↔ b6 S l z ∈
 bM k _:=⟨fun⟨x,e⟩ _=>⟨_,e▸(zB (i6 x) _).symm⟩,fun h=>by
    choose g N using h;exact⟨(g8 S l).symm g,(b6 S l).injective<|funext fun i=>
      (zB (i6 _) i).trans (by simpa[aA] using N i)⟩⟩
private lemma aI {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) {A₁ A₂ : Matrix (Fin (2 ^
 ε.length)) (Fin (2 ^ ε.length)) k⟦X⟧} (hA₁ : jN hm S ε.length (stdSeq (seqWeight ε)) ε A₁) (hA₂ :
 jN hm S ε.length ε (costdSeq (seqWeight ε)) A₂) (n : ℤ) : ((yangianDeform hm S).jantzenFil ε n).map
 (eG S ε).toLinearMap = aD A₁ A₂ n := by
 let D:=c9 hm S;let f:=b6 S ε;let a:=g8 S ε
 rcases hA₁ with⟨o,_,P,t,_,E⟩;rcases hA₂ with⟨_,F,O,s,_,B⟩
 let c:(k⸨X⸩⊗[k⟦X⟧](b3 S ε).V)→ₗ[k⟦X⟧]_:=
  { f with map_smul':=fun r z=>by rw[←algebraMap_smul k⸨X⸩];exact f.map_smul .. }
 let G:=Submodule.map (iF P.toLinearMap) (b3 S _).lattice
 let H:=comap (iF O.toLinearMap) (b3 S _).lattice
 have W q (U:Submodule k⟦X⟧ _):(zScale q U).map c=zScale q (U.map c):=oK fun _=>⟨fun
  ⟨_,⟨y,h,rfl⟩,r⟩=>⟨f y,⟨y,h,rfl⟩,(f.map_smul ..).symm.trans r⟩,fun⟨_,⟨y,h,rfl⟩,r⟩
  =>⟨_,⟨y,h,rfl⟩,(f.map_smul ..).trans r⟩⟩
 have Q:G.map c=(bM k _).map ((aC A₁).restrictScalars _):=oK fun _=>
  ⟨fun⟨_,⟨w,h,rfl⟩,r⟩=>⟨_,fun _=>(qD w).mp h _,(E w).symm.trans r⟩,
   fun⟨g,h,r⟩=>let v i:=g ⟨i.1,o▸i.2⟩;let w:=(b6 S _).symm v
    have m:=cQ (b6 S _) v
    ⟨P w,⟨w,(qD w).mpr (m.symm▸fun _=>h _),rfl⟩,(E w).trans (by rwa[m])⟩⟩
 have R:H.map c=(bM k _).comap ((aC A₂).restrictScalars _):=oK fun x=>
  ⟨fun⟨y,h,r⟩=>r▸fun i=>zB (B y) i▸(qD (O y)).mp h _,fun h=>⟨f.symm x,(qD (O _)).mpr fun i=>by
    have b:=zB (B (f.symm x)) ⟨i.1,by simpa[F] using i.2⟩
    rw[cQ f x] at b;exact b.symm▸h _,cQ f x⟩⟩
 let V:=⨆ q,zScale q G⊓zScale (n-q) H
 have K:V.map c=dR ((bM k _).map ((aC A₁).restrictScalars _))
  ((bM k _).comap ((aC A₂).restrictScalars _)) n:=(Submodule.map_iSup ..).trans<|
   iSup_congr fun q=>(map_inf c f.injective).trans<|mG (· ⊓ ·)
    ((W q G).trans (zA (zScale q) Q)) ((W (n-q) H).trans (zA (zScale (n-q)) R))
 let M0:=sC D.tL ε
 have hV (p : {g // D.Intertwines _ ε g}) (q : {g // D.Intertwines ε _ g}) :
  (⨆ m,zScale m ((sC D.tL _).lattice.map (toPSLinearMap p.1.toLinearMap))⊓
    zScale (n-m) ((sC D.tL _).lattice.comap (toPSLinearMap q.1.toLinearMap)))=V:=
  iSup_congr fun m=>mG (· ⊓ ·) (zA (zScale m) (le_antisymm (qC p.2 t).1 (qC t p.2).1))
   (zA (zScale (n-m)) (le_antisymm (qC s q.2).2 (qC q.2 s).2))
 have hJ:D.jantzenFil ε n=((V.comap M0.latEmbed).restrictScalars k).map M0.evZero:=
  le_antisymm (iSup_le fun p=>iSup_le fun q=>(hV p q)▸aB)
   ((hV ⟨P,t⟩ ⟨O,s⟩).symm▸le_iSup_of_le ⟨P,t⟩ (le_iSup_of_le ⟨O,s⟩ aB))
 have hM:Submodule.map (b4 S ε).toLinearMap
  (((V.comap M0.latEmbed).restrictScalars k).map M0.evZero)=
  (((V.map c).comap (aA k _)).restrictScalars k).map (aY k _):=by
  clear hJ hV K Q R W;refine Submodule.ext fun z=>⟨?_,?_⟩
  · rintro⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact⟨a x,show aA k _ (a x)∈V.map c from
     Set.mem_of_eq_of_mem (i6 x).symm ⟨M0.latEmbed x,hx,rfl⟩,c6 S ε x⟩
  · rintro⟨v,⟨y,hy,ey⟩,rfl⟩
    have hy':M0.latEmbed (a.symm v)∈V:=by
     suffices c (M0.latEmbed (a.symm v))=c y from Set.mem_of_eq_of_mem (f.injective this) hy
     exact(i6 (a.symm v)).trans ((zA _ (cQ a v)).trans ey.symm)
    exact⟨M0.evZero (a.symm v),⟨a.symm v,hy',rfl⟩,(c6 S ε _).trans (zA _ (cQ a v))⟩
 exact(zA (Submodule.map (b4 S ε).toLinearMap) hJ).trans
  (hM.trans (zA (fun W=>((W.comap (aA k _)).restrictScalars k).map (aY k _)) K))
private lemma aR {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List
  (s6 m)) (n : ℤ) : (sC (yangianDeform hm S).tL ε).specializeZero.IsSubrep
 ((yangianDeform hm S).jantzenFil ε n):=fun b _=>by
  let D:=c9 hm S;let M:=sC D.tL ε;let a:=M.toLaurent.act b
  have s q (U:Submodule k⟦X⟧ (k⸨X⸩⊗[k⟦X⟧]M.V)) (h:∀ y∈U,a y∈U) x:x∈zScale q U→a x∈
    zScale q U:=fun⟨y,m,e⟩=>⟨a y,h y m,(a.map_smul ..).symm.trans (zA a e)⟩
  exact fun h=>(show D.jantzenFil ε n≤comap (M.specializeZero.act b) (D.jantzenFil ε n) from
    iSup_le fun p=>iSup_le fun r=>by
     let L:=map (iF p.1.toLinearMap) (sC D.tL _).lattice
     let R:=comap (iF r.1.toLinearMap) (sC D.tL _).lattice
     let W:=⨆ q,zScale q L⊓zScale (n-q) R
     rintro _ ⟨x,m,rfl⟩;refine mem_iSup_of_mem p<|mem_iSup_of_mem r ⟨M.act b x,?_,rfl⟩
     exact(show W≤W.comap (iF a) from iSup_le fun q _ ⟨u,v⟩=>
       le_iSup (fun q=>zScale q L⊓zScale (n-q) R) q ⟨s q L
       (by rintro _ ⟨_,⟨y,rfl⟩,rfl⟩;exact⟨_,⟨(sC D.tL _).act b y,rfl⟩,
         show p.1 ((sC D.tL _).latEmbed ((sC D.tL _).act b y))=a (p.1 _) from
          rF p.2 b ((sC D.tL _).latEmbed y)⟩) _
       u,s _ R (fun w ⟨z,e⟩=>⟨(sC D.tL _).act b z,(zA ((sC D.tL _).toLaurent.act b)
       e).trans (rF r.2 b w).symm⟩) _ v⟩) m) h
private abbrev h9:= @aR k _ _
private noncomputable def fD {m} (l : List (iX m)) : (b9 (k := k) l.reverse).V →ₗ[k]
 (aM (b9 (k := k) l)).V:= .mk₂ k (fun y x=>a5 l x ⬝ᵥ fun i=>a5 l.reverse y
  ⟨(e9 l.length i).1,by simp⟩) (fun _ _ _=>by simp[dotProduct,mul_add,sum_add_distrib])
    (fun c y _=>by
     simp only[dotProduct,(a5 l.reverse).map_smul,bJ,a9,mul_sum]
     exact dY rfl fun _ _=>mL ..)
    (fun _ _ _=>by rw[map_add];exact add_dotProduct ..) fun _ _ _=>by
     rw[map_smul];exact smul_dotProduct ..
private abbrev pJ:= @gE k _ _
private lemma sI {m} {M : oJ k k} {d : iX m →₀ ℕ} (e : Iso M (headRepJ
 k d)) : M.jhMult (headRepJ k d) = 1:=(mQ e (.refl _)).trans ((cE (pJ d)).trans (jW ⟨.refl _⟩))
private lemma i1 {m : ℕ} {S : tS k m} {n : ℕ} {ε₁ ε₂ : List (s6 m)} {A : Matrix (Fin (2 ^ n)) (Fin
 (2 ^ n)) k⟦X⟧} (h : aN S n ε₁ ε₂ A) : ∃ u : k⟦X⟧ˣ, A.mulVec (Pi.single ⟨0, by positivity⟩ 1) = (u :
 k⟦X⟧) • Pi.single ⟨0, by positivity⟩ 1 := by
 induction h with
 | refl=>exact⟨1,by rw[one_mulVec,Units.val_one,one_smul]⟩
 | step _ i j _ _ _ hj _ _ g=>
  rcases g with⟨v,e⟩;have u:IsUnit (1+(t8 S i-t8 S j)):=sX<|by
   rw[map_add,map_one,a7];exact_mod_cast (by omega:1+(i.1-j)≠0)
  exact⟨u.unit*v,by rw[←zS,vC,mX,e,kS,Units.val_mul,u.unit_spec]⟩
private lemma d7 {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) : ∃ A₁ A₂ : Matrix (Fin (2 ^
 ε.length)) (Fin (2 ^ ε.length)) k⟦X⟧, aN S ε.length (stdSeq (seqWeight ε)) ε A₁ ∧ aN S ε.length ε
 (costdSeq (seqWeight ε)) A₂ ∧ jN hm S ε.length (stdSeq (seqWeight ε)) ε A₁ ∧ jN hm S ε.length ε
 (costdSeq (seqWeight ε)) A₂ := by
 rcases tA hm S ε with⟨_,p⟩;rcases ε.length_reverse▸tA hm S ε.reverse with⟨_,q⟩
 have r:=ε.reverse_reverse▸sH ((zG fun _=>by simp[pG] :
   seqWeight ε.reverse=seqWeight ε)▸q);exact⟨_,_,p,r,nI hm S p,nI hm S r⟩
private abbrev tB:= @d7 k _ _
private lemma cR {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) (n : ℤ)
 (d' : s6 m →₀ ℕ) : (yangianDeform hm S).grMult ε n d' = ((sC (yangianDeform hm S).tL
 ε).specializeZero.subquotRep ((yangianDeform hm S).jantzenFil ε (n + 1)) ((yangianDeform hm
 S).jantzenFil ε n) (h9 hm S ε (n + 1)) (h9 hm S ε n)).jhMult (headRepJ k d'):=(ciSup_pos _).trans
 (ciSup_pos _)
private lemma oP {m} {c : m ≤ 3} {S : hY k m} {ε : List (iX m)} {r} (d : ε.length = r) {A B} (a : jN
 c S r (stdSeq (seqWeight ε)) ε A) (b : jN c S r ε (costdSeq (seqWeight ε)) B) (n : ℤ) (x) : x ∈ (c9
 c S).jantzenFil ε n ↔ (fun i : Fin (2 ^ r) => b4 S ε x ⟨i.1, d ▸ i.2⟩) ∈ aD A B n := by
 subst d;rw[←aI c S ε a b n];exact⟨mem_map_of_mem,fun⟨_,y,e⟩=>(b4 S ε).injective e▸y⟩
private lemma d6 {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) :
 Antitone ((yangianDeform hm S).jantzenFil ε):=let⟨_,_,_,_,a,b⟩:=tB hm S ε
  fun _ _ h x=>by simp only[oP rfl a b];exact(dX _ _ h ·)
private lemma bL {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) : ∃ (a : ℤ) (K : ℕ), (∀ n ≤ a,
 (yangianDeform hm S).jantzenFil ε n = ⊤) ∧ (∀ n ≥ a + (K : ℤ), (yangianDeform hm S).jantzenFil ε n
 = ⊥) := by
 rcases tB hm S ε with⟨A,B,_,_,a,b⟩
 have c:=oP rfl a b;rcases a,b with⟨⟨_,_,_,_,e,_⟩,_,_,_,_,d,_⟩
 refine⟨-(psVal A.det:ℤ),psVal A.det+psVal B.det+1,fun n h=>eq_top_iff.mpr fun x _=>(c
   n x).mpr (sE B e h▸trivial),fun n _=>eq_bot_iff.mpr fun x f=>(b4 S ε).injective<|
   (b4 S ε).map_zero.symm▸funext fun i=>?_⟩
 have h:=(c n x).mp f;rw[←iI (aD ..),eH e d,sE _ (by simpa using d) (by simp;omega)] at h
 simpa[dotProduct,dD,zI] using h (dD i 1) trivial
private lemma a6 {m : ℕ} (hm : m ≤ 3) (S : tS k m) {ε : List (s6
  m)} {a : ℤ} {K : ℕ} (ht : ∀ n ≤ a, (yangianDeform hm S).jantzenFil ε n = ⊤) (hb : ∀ n ≥ a + (K :
  ℤ), (yangianDeform hm S).jantzenFil ε n = ⊥) {n : ℤ} (hn : n < a ∨ a + (K : ℤ) ≤ n) (d' :
 s6 m →₀ ℕ) : (yangianDeform hm S).grMult ε n d' = 0:=(cR hm S ..).trans<|uX
  <|hn.elim (fun _=>(ht _ (by omega)).trans (ht _ (by omega)).symm) fun _=>(hb _ (by omega)).trans
   (hb _ (by omega)).symm
private lemma bZ {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) {a : ℤ} {K : ℕ} (ht :
 (yangianDeform hm S).jantzenFil ε a = ⊤) (hb : (yangianDeform hm S).jantzenFil ε (a + (K : ℤ)) = ⊥)
 (d' : s6 m →₀ ℕ) : ∑ j ∈ range K, (yangianDeform hm S).grMult ε (a + (j : ℤ)) d' = (sC (tC k)
 ε).jhMult (headRepJ k d') :=
  have:Module.Finite k (sC (c9 hm S).tL ε).specializeZero.V:=Module.Finite.equiv (b4 S ε).symm
  (dY rfl fun _ _=>cR hm S ..).trans<|(iP _ _ (pJ d') _
    (h9 hm S ε) (d6 hm S ε) ht K hb).symm.trans (mQ (nH S ε) (.refl _))
private lemma a8 {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) (d' : s6 m →₀ ℕ) {a : ℤ} {K :
 ℕ} (ht : ∀ n ≤ a, (yangianDeform hm S).jantzenFil ε n = ⊤) (hb : ∀ n ≥ a + (K : ℤ), (yangianDeform
 hm S).jantzenFil ε n = ⊥) : (yangianDeform hm S).qClass ε d' = ∑ n ∈ Ico a (a + (K : ℤ)),
 ((yangianDeform hm S).grMult ε n d' : pB ℤ) * .T (2 * n) := by
 let D:=c9 hm S;have:Finite (iX m):=Set.finite_Icc (1:ℤ) m
 have b : {x:iX m→₀ ℕ | wtDeg x≤wtDeg (seqWeight ε)}.Finite:=Set.finite_coe_iff.mp<|
  Finite.of_injective (fun x j=>(⟨x.1 j,Nat.lt_succ_of_le<|(if h:x.1 j=0 then by simp[h]
  else single_le_sum (f:=x.1) (fun _ _=>Nat.zero_le _) (by simpa)).trans x.2⟩:Fin _)) fun _
  _ h=>zH<|zG (zA Fin.val<|zB h ·)
 let o {n}:=a6 hm S (ε:=ε) ht hb (n:=n)
 have d n x (c:D.grMult ε n x≠0):x∈b.toFinset:=b.mem_toFinset.mpr<|by
  have:a≤n∧n<a+K:=by by_contra;exact c (o (by omega) x)
  rcases(fN (k:=k) hm _ _ rfl).2 _ (pJ x) (by
    rw[←dK hm ε _ (pJ x),←bZ hm S ε (ht a aB) (hb _ aB) x];intro e
    have q:=Finset.sum_eq_zero_iff.mp e (n-a).toNat (Finset.mem_range.mpr (by omega))
    exact c (by rwa[show a+↑(n-a).toNat=n by omega] at q)) with i | ⟨_,l,i⟩
  · change wtDeg x≤_;rw[bH hm i]
  · exact(bH hm i).symm▸l.le
 let g n x:=Finsupp.single x ((D.grMult ε n x:nD)* .T (2*n))
 change(∑ᶠ n,∑ᶠ x,g n x) d'=_
 simp_rw[show ∀ n,∑ᶠ x,g n x=∑ x∈insert d' b.toFinset,g n x from fun n=>
  finsum_eq_sum_of_support_subset _ fun x h=>mem_coe.mpr<|mem_insert_of_mem<|d n x fun e=>
  h (by simp[g,e])]
 rw[finsum_eq_sum_of_support_subset _ (s:=Ico a (a+(K:ℤ))) fun n h=>mem_coe.mpr<|mem_Ico.mpr<|by
   by_contra p;rw[not_and_or] at p
   exact h<|eV fun x _=>by simp[g,D,o (n:=n) (by omega) x]]
 simp[g,D,Finsupp.finsetSum_apply,zJ]
private lemma bR {m : ℕ} (hm : m ≤ 3) (S : tS k m) (ε : List (s6 m)) (d' : s6 m →₀ ℕ) (r : ℤ) :
 ((yangianDeform hm S).qClass ε d').coeff r = if Even r then ((yangianDeform hm S).grMult ε (r / 2)
 d' : ℤ) else 0 := by
 rcases bL hm S ε with⟨a,K,b,d⟩
 rw[a8 hm S ε d' b d,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
 simp_rw[show ∀ c:ℕ,∀ n,((c:nD)* .T (2*n)).coeff r = if 2*n=r then ↑c else 0 from
  fun _ _=>by simp[AddMonoidAlgebra.natCast_def,LaurentPolynomial.T,zJ,
  -single_eq_C_mul_T]]
 split_ifs with e
 · rcases e with⟨n,rfl⟩
   simp_rw[show ∀ x,2*x=n+n↔x=n by omega,show(n+n)/2=n by omega,lU]
   split_ifs with h;· rfl
   rw[a6 hm S b d (by rw[mem_Ico] at h;omega)];rfl
 · exact eV fun n _=>jP fun _=>e ⟨n,by omega⟩
private lemma i8 {m : ℕ} (hm : m ≤ 3) (S : tS k m) {ε : List (s6 m)} {x :
 sB (s6 m)} (h : ∀ d' r, ((yangianDeform hm S).qClass ε d').coeff r = (x
 d').coeff r) : (yangianDeform hm S).qClass ε = x:=zG fun d'=>LaurentPolynomial.ext (h d')
private lemma vE {m} (l : List (iX m)) : ∀ b y, fD l ((b9 (k := k) l.reverse).act b y)
 = (aM (b9 l)).act b (fD l y) := by
 induction l with
 | nil=>
  refine bX _ fun p q s _ (y:k)=>zC fun(x:k)=>Eq.trans ?_
   (iJ (b9 ([]:List (iX m))) p q s (fD [] y) x).symm
  have z a b:mA k (tMode k a b s)=0:=by simp[bD];omega
  change fD [] (mA k _•y) x=fD [] y (mA k _•x)
  simp only[z,zero_smul];exact(zD (fD []).map_zero x).trans (map_zero _).symm
 | cons j l B=>
  let I:=b9 (k:=k) (m:=m);let H:=tC k j
  refine bX (M:=I _) (N:=aM _) (fD (j::l)) fun p q s _ y=>?_
  let C {a} (e:a=l.reverse++[j]):Iso (I a) ((I l.reverse).tensor _):=e▸
   (bV _ l.reverse [j]).trans ((Iso.refl _).tensor (jF _))
  let d:=C reverse_cons;let G:=tMode k;let F:=a5 (k:=k) (m:=m)
  let g (i:iX m):k:=((i.1-1:ℤ):k)
  have D (r:List (iX m)):∀ (w:(I r).V) (v:Fin 2→k) (f:Fin (r++[j]).length→
    Fin 2),F (r++[j]) ((bV _ r [j]).symm.1 (w⊗ₜ(v⊗ₜ(1:k)))) (dE _ f)
    =F r w (dE _ fun i=>f ⟨i.1,by simp⟩)*v (f ⟨r.length,by simp⟩):=by
    induction r with
    | nil=>
     exact fun(w:k) v f=>(zB ((h8 g [j]).map_smul w _) _).trans<|
      zA (w* ·) ((nG g j [] v (1:k) f).trans (mul_one _))
    | cons a r A=>
     intro w v f
     let P:(I (a::r)).V→ₗ[k]k:= .proj (dE _ f)∘ₗ(F _).toLinearMap∘ₗ
      (bV _ (a::r) [j]).symm.1.toLinearMap∘ₗ(qZ k _ _).flip (v⊗ₜ(1:k))
     let Q:(I _).V→ₗ[k]k:= .mulRight k (v (f ⟨r.length+1,by simp⟩))∘ₗ .proj (dE _ fun
       i=>f ⟨i.1,by simp⟩)∘ₗ(F (a::r)).toLinearMap
     exact pH P Q (fun(u:Fin 2→k) t=>
       ((nG g a _ u _ f).trans (zA _ (A t v _))).trans<|(aJ ..).symm.trans<|
        zA (· *v (f ⟨r.length+1,by simp⟩)) (show u (f (0:Fin (_+1)))*F r t
          (dE r.length fun i=>(f∘Fin.succ) ⟨i.1,by simp⟩)=
          (LinearMap.proj (dE (a::r).length fun i=>f ⟨i.1,by simp⟩)∘ₗ
            (F (a::r)).toLinearMap) (u⊗ₜt) from
          ((nG g a r u t fun i=>f ⟨i.1,by simp⟩).trans<|
            mG (· * ·) (zA (fun x=>u (f x)) (kF rfl))
             (zA (F r t) (zA (dE _) (funext fun _=>zA f (kF rfl))))).symm)) w
  have n w (v u:Fin 2→k) x:fD (j::l) (d.symm.1 (w⊗ₜv)) (u⊗ₜx)=u⬝ᵥv*fD l w
   x:=by
   have E {a} (e:a=_) i h:F a ((C e).symm.1 (w⊗ₜv)) ⟨i,h⟩=F _
    ((bV _ l.reverse [j]).symm.1 (w⊗ₜ(v⊗ₜ(1:k)))) ⟨i,e▸h⟩:=by
    subst e;rfl
   change(F _ _⬝ᵥfun i=>F _ ((C reverse_cons).symm.1 _) ⟨_,_⟩)=u⬝ᵥv*(F l x⬝ᵥ_)
   simp only[dotProduct,E reverse_cons]
   refine((dE _).sum_comp _).symm.trans<|((Fin.consEquiv _).sum_comp _).symm.trans<|
    (Fintype.sum_prod_type _).trans<|(dY rfl fun c _=>((dY rfl fun f _=>
    ?_).trans (mul_sum ..).symm).trans<|zA (u c*v c* ·) ((dE _).sum_comp fun i=>
     F l x i*F _ w ⟨e9 _ i,by simp⟩)).trans (sum_mul ..).symm
   simp only[Fin.consEquiv,coe_fn_mk,e9,trans_apply,symm_apply_apply]
   have K {a c} (h:a=c) p {w} : (⟨(dE c p).1,w⟩:Fin _)=dE a (p∘kY h):=by
    subst h;rfl
   rw[K (by simp),K (by simp)]
   refine(mG _ (nG g j l u x _) (D _ w v _)).trans ?_
   let R {q}:=arrowCongr (@Fin.revPerm q) (.refl (Fin 2))
   let K:Fin (l.reverse++[j]).length→_:=R (Fin.cons c f)∘kY (by simp)
   have z:K ⟨l.reverse.length,by simp⟩=c:=
     zA (Fin.cons c f) (show Fin.rev (⟨l.reverse.length,by simp⟩:Fin (l.length+1))=0
       from kF (by simp[Fin.rev,length_reverse]))
   have Z:(fun i:Fin l.reverse.length=>K ⟨i.1,by have:=i.2;simp at *;omega⟩)=
      R f∘kY (by simp):=
     funext fun i=>
      have hi:i.1<l.length:=Nat.lt_of_lt_of_eq i.2 length_reverse
      zA (Fin.cons c f) (show Fin.rev (⟨i.1,Nat.lt_succ_of_lt hi⟩:Fin (l.length+1))=
        (Fin.rev (⟨i.1,hi⟩:Fin l.length)).succ from kF (by simp[Fin.rev];omega))
   have hK:F l.reverse w (dE _ fun i=>K ⟨i.1,by have:=i.2;simp at *;omega⟩)*
      v (K ⟨l.reverse.length,by simp⟩)=
      F l.reverse w (dE _ (R f∘kY (by simp)))*v c:=by rw[z,Z]
   exact(mG (· * ·) (by rw[Fin.cons_zero,
     show Fin.cons c f∘Fin.succ=f from funext fun _=>rfl];rfl) hK).trans
     ((fun p1 p2 p3 p4:k=>show p1*p2*(p3*p4)=p1*p4*(p2*p3) by ring) _ _ _ _)
  have o a b r (u v:Fin 2→k):u⬝ᵥ(H).act (G a b r) v=(tC k j).act (G b a r) u⬝ᵥv:=by
    let _:=ratAlgOf k k;have c x y (z:Fin 2→k):(H).act (G x y r) z=
     spinModeEnd k 1 (g j) x y r z:=zD (cP 1 ..) z
    rw[c,c];fin_cases a<;>fin_cases b<;>
     simp[spinModeEnd,dotProduct,Fin.sum_univ_two,spinLaxEnd]<;>ring
  obtain⟨z,rfl⟩:=d.symm.1.surjective y
  let M:=d.symm.1.toLinearMap;let L:=fD (j::l)∘ₗ(I _).act (G p q s)∘ₗM
  let R:=(aM (I (j::l))).act (G p q s)∘ₗfD (j::l)∘ₗM
  refine pH L R (fun w v=>zC<|pH (L _) (R _) fun u x=>?_) z
  refine((zD (zA (fD _) ((d.symm.2 _ _).symm.trans<|zA d.symm.1 (bW (I _) H ..))) _).trans ?_).trans
   ((iJ (I (j::l)) ..).trans<|zA _ (bW H (I l) ..)).symm
  let U:=(fD (j::l)∘ₗM).flip (u⊗ₜx);let V:=fD (j::l) (M (w⊗ₜv))
  refine((_root_.map_sum U ..).trans<|dY rfl fun a _=>(_root_.map_sum U ..).trans<|
    (sum_range_reflect _ (s+1)).symm.trans<|dY rfl fun t h=>?_).trans
    ((_root_.map_sum V ..).trans<|dY rfl fun a _=>_root_.map_sum V ..).symm
  have:=Finset.mem_range.mp h;change fD _ (d.symm.1 _) _=fD _ (d.symm.1 _) _
  rw[n _ (H.act _ v) u x,n w v (H.act _ u) _,show u⬝ᵥH.act _ v=_ from o _ _ _ u v,(zD
    (B _ w) x).trans (iJ ..),r6,show s-(s-t)=t by omega]

/-- Proof of Conjecture 2.25 for `yangianDeform`. -/
theorem yangianDeform_duality {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) : DualityConjecture
  (yangianDeform hm S) := fun ε => by
  let D:=c9 hm S
  have gr (l:List (iX m)) n d':D.grMult l.reverse (-n) d'=D.grMult l n d':=by
   let r:=l.length;have U:l.reverse.length=r:=length_reverse
   let c:=e9 r;let P:=sZ k⟦X⟧ r
   rcases sW (R:=k⟦X⟧) (oO r) with⟨Pt:Pᵀ=P,P2:P*P=1,Pc⟩
   have hc (M:Matrix _ _ k⟦X⟧) (v:Fin _→k⸨X⸩) : aC (P*M*P) (v∘c)=aC M v∘
    c:=funext fun i=>by
    rw[show P*M*P=of fun x y=>M (c x) (c y) from Pc M]
    simpa[aC,mulVec,dotProduct] using sum_comp c fun j=>b7 (M (c i) j)*v j
   have E (M N:Matrix _ _ k⟦X⟧) {q g} : g∈aD M N q→g∘c∈aD (P*M*P) (P*N*P)
    q:=fun⟨y,m,e⟩=>
    let L Q:=(bM k _).map ((aC Q).restrictScalars _)
    let R Q:=comap ((aC Q).restrictScalars _) (bM k _)
    let p:=LinearMap.funLeft _ _ c
    ⟨y∘c,(show dR (L M) (R N) q≤comap p (dR (L _) (R _) q) from iSup_le fun t _
      ⟨⟨_,⟨w,u,rfl⟩,a⟩,z,v,b⟩=>mem_iSup_of_mem t ⟨⟨_,⟨w∘c,(u<|c ·),hc M w⟩,zA
      p a⟩,z∘c,fun i=>by change aC _ _ i∈_;rw[hc];exact v (c i),zA p b⟩) m,e
      ▸rfl⟩
   have f (M:Matrix _ _ k⟦X⟧) : P*(P*M*P)*P=M:=by
    rw[←zE,←zE,P2,one_mul,zE,P2,mul_one]
   rcases tA hm S l with⟨C,T⟩;rcases U▸tA hm S l.reverse with⟨O,d0⟩
   let W:=P*Oᵀ*P;have a1:=nI hm S T
   have wr:seqWeight l.reverse=seqWeight l:=zG fun _=>by simp[pG]
   have a2:=nI hm S (wr▸sH d0);rw[reverse_reverse] at a2
   let A y (i:Fin (2^r)):=b4 S l.reverse y ⟨(c i).1,U.symm▸(c i).2⟩
   have I q y:y∈D.jantzenFil l.reverse q↔A y∈fH (aD C W (1-q)):=by
    rcases a1,a2 with⟨⟨_,_,_,_,dA,_⟩,_,_,_,_,dB,_⟩;have p:P*Wᵀ*P=O:=by
     simp only[W,transpose_mul,transpose_transpose,Pt,←zE,P2,one_mul];rw[zE,P2,mul_one]
    rw[oP U (nI hm S (p.symm▸d0)) (nI hm S
      (by simpa[costdSeq,wr] using sH T)),eH dA dB,sub_sub_cancel]
    refine⟨fun h=>by have z:=E _ _ h;rwa[f,f] at z,fun h=>(funext fun i=>zA
      (b4 S _ y) (kF (show(c (c i)).1=i.1 by rw[oO])):A y∘c=fun i=>
        b4 S _ y ⟨i.1,_⟩)▸E _ _ h⟩
   let K:=h9 hm S;let o:=b4 S l;let F a:=(nH S a).1;have J:=oP rfl a1 a2
   let S0 a u:=(b3 S a).specializeZero.subquotRep _ _ (K a (u+1)) (K a u)
   let Q:=S0 l n;let Q':=S0 l.reverse (-n);let d:=o.toLinearMap∘ₗ(D.jantzenFil l
     n).subtype
   let H:=(fD l).compl₂ ((F l).toLinearMap∘ₗ(D.jantzenFil l n).subtype)∘ₗ
    (F l.reverse).toLinearMap∘ₗ(D.jantzenFil _ (-n)).subtype
   have L (y:D.jantzenFil _ (-n)) x:H y x=d x⬝ᵥA y.1:=
    mG (· ⬝ᵥ ·) (cQ (a5 l) _) (funext fun _=>zB (cQ (a5 _) _) _)
   have Z:1 - -n=n+1:=by omega
   have Y:1-(-n+1)=n:=by omega
   let B:Q'.V→ₗ[k]pF k Q.V:=liftQ _ ⟨⟨fun y=>liftQ _ (H y) fun x h=>(L y x
     ).trans ((Z▸(I _ _).mp y.2) _ ((J _ _).mp h)),fun a b=>qT _ (H.map_add a b)⟩,
     fun a y=>qT _ (H.map_smul a y)⟩ fun y h=>qT _<|zC fun x=>(L y
     x).trans ((Y▸(I _ _).mp h) _ ((J n _).mp x.2))
   have J' q z:o.symm z∈D.jantzenFil l q↔z∈aD C W q:=
    (J q (o.symm z)).trans (by rw[show(fun i=>b4 S l (o.symm z) i)=z from cQ o z])
   have bi:Bijective B:=⟨fun a b=>Quotient.inductionOn₂' a b fun u v h=>
    (fQ _).mpr<|(I _ _).mpr fun z m=>by
     let xz:D.jantzenFil l n:=⟨o.symm z,(J' n z).mpr (Y▸m)⟩
     have hz:H u xz-H v xz=0:=zD (sub_eq_zero.mpr h) (mkQ _ xz);have hA:A (u-v).1=A u.1-A v.1:=
      funext fun i=>zB ((b4 S _).map_sub u.1 v.1) _
     rw[L u xz,L v xz,show d xz=z from cQ o z,←dotProduct_sub,←hA] at hz
     exact hz,fun G=>by
    obtain⟨g,m⟩:=d.exists_leftInverse_of_injective<|LinearMap.ker_eq_bot.mpr
     (o.injective.comp Subtype.val_injective)
    let w i:=G (mkQ _ (g (dD i 1)));have M x:d x⬝ᵥw=G (mkQ _ x):=by
     let f0:=G∘ₗmkQ _∘ₗg
     have h1:f0 (d x)=G (mkQ _ x):=zA (fun z=>G (mkQ _ z)) (zD m x)
     refine(dY rfl fun i _=>?_).trans ((map_sum f0 ..).symm.trans
       ((zA f0 (univ_sum_single (d x))).trans h1))
     have hs:d x i•dD i (1:k)=dD i (d x i):=funext fun b=>by
      by_cases hb:b=i<;>simp[dD,hb]
     exact(f0.map_smul (d x i) (dD i 1)).symm.trans (zA f0 hs)
    have e:A ((b4 S _).symm fun i=>w (c ⟨i.1,U▸i.2⟩))=w:=by
     ext i;simp[A,c,oO r i]
    exact⟨mkQ _ ⟨_,(I _ _).mpr<|e.symm▸fun v u=>by
     have p:=(J' _ v).mpr (Z▸u)
     let xv:D.jantzenFil l n:=⟨o.symm v,d6 hm S l (by omega) p⟩
     exact(zA (· ⬝ᵥw) (cQ o v)).symm.trans ((M xv).trans ((zA G ((Submodule.Quotient.mk_eq_zero
      _).mpr p)).trans G.map_zero))⟩,
     qT _<|zC fun x=>(L ..).trans (e.symm▸M x)⟩⟩
   have:Module.Finite k (sC D.tL l).specializeZero.V:=Module.Finite.equiv o.symm
   have:Module.Finite k Q.V:=let _:Module.Finite k (D.jantzenFil l n):=inferInstance
    Module.Finite.of_surjective (mkQ (p:=(D.jantzenFil l (n+1)).comap
      (D.jantzenFil l n).subtype)) (mkQ_surjective _)
   have:Module.Finite k (headRepJ k d').V:=eE (k:=k) _
   exact(cR hm S ..).trans<|(mQ ⟨.ofBijective B bi,bX (M:=Q') (N:=
     aM Q) B fun p q s _=>nF fun y=>qT _<|zC fun x=>
      ((zA (fun z=>fD l z (F l x.1)) ((nH S _).2 _ y.1)).trans
        (((zD (vE l (tMode k p q s) (F _ y.1)) (F l x.1)).trans (iJ (b9 l) p q s (fD l (F _ y.1)) (F
         l x.1))).trans (zA (fD l (F _ y.1)) ((nH S l).2 (tMode k q p s) x.1).symm))).trans
        (iJ Q p q s (B (mkQ _ y)) (mkQ _ x)).symm⟩
      (gV d')).trans<|
     (jZ Q (headRepJ k d') (pJ d')).trans (cR hm S ..).symm
  refine(i8 hm S fun d' r=>?_).symm
  rw[show(barInv (D.qClass ε) d').coeff r=_ from invert_apply ..,bR,
    bR];simp only[even_neg];split_ifs with e
  · rcases e with⟨n,rfl⟩
    rw[show(n+n)/2=n by omega,show -(n+n)/2= -n by omega,←gr ε (-n),neg_neg]
  · rfl
private lemma gL {m : ℕ} (hm : m ≤ 3) (S : tS k m) (d : s6 m →₀ ℕ) : ∃ A : Matrix (Fin (2 ^ (stdSeq
 d).length)) (Fin (2 ^ (stdSeq d).length)) k⟦X⟧, aN S (stdSeq d).length (stdSeq d) (costdSeq d) A ∧
 jN hm S (stdSeq d).length (stdSeq d) (costdSeq d) A ∧ ∀ n : ℤ, ((yangianDeform hm S).jantzenFil
 (stdSeq d) n).map (eG S (stdSeq d)).toLinearMap = aD 1 A n := by
 have w:=bB hm d;rcases tB hm S (stdSeq d) with⟨_,A,_,p,_,q⟩
 exact⟨A,by simpa[w] using p,by simpa[w] using q,fun n=>aI hm
   S _ (by simpa[w] using gW hm S (stdSeq d)) q n⟩

/-- Normality of `yangianDeform`, yielding the canonical basis `{[L(d)]_t}`. -/
theorem yangianDeform_isNormal {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) : (yangianDeform hm
  S).IsNormal := fun d => by
  let D:=c9 hm S;let ε:=stdSeq d;let c:=costdSeq d
  let M:=b3 S ε;let N:=b3 S c
  rcases gL hm S d with⟨A,dA,⟨_,l2,f0,hf0,_,sp⟩,Y⟩
  rcases i1 dA with⟨v,hu0⟩
  have V n x:x∈D.jantzenFil ε n↔b4 S ε x∈aD 1 A n:=by
    rw[←Y n];exact⟨(⟨x,·,rfl⟩),fun⟨_,y,e⟩=>(b4 S ε).injective e▸y⟩
  have Z:D.jantzenFil ε 0= ⊤ :=eq_top_iff.mpr fun x _=>(V 0 x).mpr (bA A 0 aB▸trivial)
  let j y:=(g8 S c).symm fun i=>A.mulVec (g8 S ε y) ⟨i.1,l2▸i.2⟩
  have o y:N.latEmbed (j y)=f0 (M.latEmbed y):=(b6 S c).injective<|funext fun i=>by
   have h:=zB (sp (M.latEmbed y)) ⟨i.1,l2▸i.2⟩;rw[i6 (j y)];rw[show b6 S ε _=_ from i6 y] at h
   change _=aC A (aA k _ (g8 S ε y)) _ at h;rw[rD] at h;simpa[j,aA] using h.symm
  have a0:A 0 0=v.val:=by simpa[mulVec,dotProduct,zI] using zB hu0 0
  refine⟨fun f hf=> ?_,Z,h9 hm S ε 0,h9 hm S ε 1,?_⟩
  · rcases vD hf hf0 with⟨u,hu⟩
    have U y:f (M.latEmbed y)=N.latEmbed (u.val•j y):=(zD hu _).trans<|by
      change b7 u.val•f0 _=_;rw[←o,map_smul,←algebraMap_smul k⸨X⸩];rfl
    refine⟨by rintro _ ⟨_,⟨x,rfl⟩,rfl⟩;exact⟨_,(U x).symm⟩,
      fun mx=>(isUnit_iff_constantCoeff.mp (u*v).isUnit).ne_zero ?_⟩
    rcases mx ⟨_,⟨(g8 S ε).symm (dD 0 1),rfl⟩,rfl⟩ with⟨_,⟨y,rfl⟩,hy⟩
    have e:=(zB ((b6 S c).map_smul (cC k 1) (N.latEmbed y)) 0).symm.trans
      (zB (zA (b6 S c) (hy.trans (U _))) 0)
    rw[bJ,i6 y,i6] at e
    exact uW (by simpa[j,a0,dD,aA,Algebra.smul_def] using e)
  · let l:=nH S ε;let L:=nH S c;let G:=a5 (k:=k) c
    let g:=G.symm.toLinearMap∘ₗ LinearMap.funLeft _ _ (fun i:Fin _=>⟨i.1,l2▸i.2⟩)∘ₗ
      mulVecLin (A.map i4)∘ₗ (b4 S ε).toLinearMap
    have O x:g (M.evZero x)=L.1 (N.evZero (j x)):=G.injective<|funext fun _=>by
     rw[show L.1 _=G.symm _ from rfl,cQ G];refine Eq.trans ?_
      (zB ((c6 S c _).trans (zA (aY k _) (cQ (g8 S c) _))) _).symm
     simp only[g,G,lW,LinearEquiv.coe_coe,bY,LinearMap.funLeft_apply,qO,mulVec,dotProduct,map_apply,
      aY,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul]
     exact dY rfl fun i _=>zA (_* ·) (zB (c6 (k:=k) S ε x) i)
    have I b:∀ z,g (M.specializeZero.act b z)=(b9 c).act b (g z):=nF fun x=>by
     have q:j (M.act b x)=N.act b (j x):=(g8 S c).injective<|funext fun i=>cF<|by
       exact((zB (i6 _) i).symm.trans<|zB (zA (b6 S c)<|(o _).trans<| (rF hf0 b _).trans (zA _ (o
        x).symm)) i).trans (zB (i6 (N.act b _)) i)
     exact(O _).trans<|(zA (L.1<|N.evZero ·) q).trans<|
      (L.2 b (N.evZero _)).trans (zA ((b9 c).act b) (O x).symm)
    rcases (t5 k m hm).std_simple_head d with⟨W,R,_,F,⟨E⟩⟩
    have hFE:Module.Finite k (b9 ε).V:=Module.Finite.equiv (a5 (k:=k) ε).symm
    have:Module.Finite k (sC (t5 k m hm).L (stdSeq d)).V:=hFE
    have:=Module.Finite.equiv G.symm
    have:Module.Finite k (headRepJ k d).V:=wO k d;have t:=gE (k:=k) d
    have T:W=(D.jantzenFil ε 1).map l.1.toLinearMap:=le_antisymm (by
      let s:=g∘ₗ l.1.symm.toLinearMap;let K:=W.map s
      have B b x:s ((b9 ε).act b x)=(b9 c).act b (s x):=by
       change g (l.symm.1 ((b9 ε).act b x))=_;rw[l.symm.2,I];rfl
      let subK:=(b9 c).subrep K fun b _ ⟨x,h,hx⟩=>hx▸⟨_,R b h,B b x⟩
      have hFK:Module.Finite k subK.V:=inferInstanceAs (Module.Finite k K)
      have:Module.Finite k (aM subK).V:=inferInstanceAs (Module.Finite k (pF k K))
      let a:(b9 ε).V→ₗ[k] (aM subK).V:=(fD ε ∘ₗ K.subtype).flip
      have J:=bX (M:=b9 ε) (N:=aM subK) a fun p q r _ x=>zC fun y=>
        ((iJ (b9 ε) q p r (fD ε y.1) x).symm.trans (zD (vE ε (tMode k q p r) y.1) x).symm).trans (iJ
         subK p q r (a x) y).symm
      have P:(uD (b9 ε)) (ker a):=fun b z (h:a z=0)=>show a ((b9 ε).act b z)=0 by rw[J,h,map_zero]
      intro w hw;by_contra hn
      have kn:ker a≠ ⊤ :=fun H=>hn ⟨_,(V 1 _).mpr<|(sF A _).mpr<|funext fun i=>by
       let xi:=(a5 (k:=k) ε).symm (dD (e9 _ i) 1)
       have h0:fD ε (s w) xi=0:=zD (le_of_eq H.symm trivial:xi∈ker a) ⟨s w,w,hw,rfl⟩
       have hbd n (hn:n<2^ε.length) : n<2^c.length:=l2▸hn
       change (a5 ε xi⬝ᵥfun j=>G (s w) ⟨(e9 ε.length j).1,hbd _ (e9 _ j).2⟩)=0 at h0;rw[bY] at h0
       have h1:G (s w) ⟨(e9 ε.length (e9 ε.length i)).1,hbd _ (e9 _ _).2⟩=0:=by
        simpa[dotProduct,dD,Pi.single_apply] using h0
       have h2:G (s w) ⟨i.1,hbd _ i.2⟩=0:=(zA (G (s w)) (kF (show (e9 _ (e9 _ i)).1=i.1 from
          zA Fin.val (oO _ i)))).symm.trans h1
       exact(zB (cQ G _) _).symm.trans h2,cQ l.1 w⟩
      have C:=((t5 k m hm).jh_diag d).symm.trans (aS _ (headRepJ k d) W R t)
      have hIm:(uD (aM subK)) (fT a):=fun b _ ⟨x,hx⟩=>hx▸⟨_,J b x⟩
      have Q:=aS (aM subK) _ (fT a) hIm t
      rw[sI E] at C;rw[mQ (.refl _) (gV d),jZ _ _ t,←mQ (Iso.mk (M:=(b9 ε).quotRep _ P)
          (N:=(aM subK).subrep (LinearMap.range a) hIm)
          a.quotKerEquivRange fun b=>nF (zH<|J b ·)) (.refl _)] at Q
      have hle1:=dJ (M:=(sC (t5 k m hm).L (stdSeq d)).subrep W R)
        (N:=subK) ⟨(s∘ₗ W.subtype).codRestrict K fun x=>⟨x.1,x.2,rfl⟩,fun b x=>zH (B b x.1)⟩
        (fun y=>by rcases y.2 with⟨x,h,hx⟩;exact⟨⟨x,h⟩,zH hx⟩) t
      have hle2:=dJ (M:=(b9 ε).quotRep _ P) (N:=(sC (t5 k m hm).L (stdSeq d)).quotRep W R)
        ⟨factor (F _ P kn),fun _=>nF fun _=>rfl⟩ (nF (⟨mkQ _ ·,rfl⟩)) t
      rw[sI E] at hle2;linarith)
      (F _ (fun b _ ⟨x,h,hx⟩=>hx▸⟨_,h9 hm S ε 1 b h,l.2 b x⟩) fun H=>
        (isUnit_iff_constantCoeff.mp v.isUnit).ne_zero<|by
          have hH:l.1 ((b4 S ε).symm (dD 0 1))∈(D.jantzenFil ε 1).map l.1.toLinearMap:=
            le_of_eq H.symm trivial
          rcases hH with⟨x,y,e⟩
          have h0:=zB ((sF A _).mp ((V 1 _).mp (l.1.injective e▸y))) 0;rw[cQ (b4 S ε)] at h0
          simpa[a0,i4,dD,Pi.single_apply,mulVec,dotProduct] using h0)
    exact⟨⟨(Quotient.equiv _ W ((LinearEquiv.ofTop _ Z).trans l.1)<|oK fun _=>
      ⟨fun⟨z,hz,hz2⟩=>hz2▸le_of_eq T.symm ⟨z.1,hz,rfl⟩,fun h=>by
        rcases le_of_eq T h with⟨z,hz,hz2⟩
        exact hz2▸⟨⟨z,le_of_eq Z.symm trivial⟩,hz,rfl⟩⟩).trans
        E.1,fun b=>nF fun x=>(zA (E.1∘W.mkQ) (l.2 b x.1)).trans (E.2 b (W.mkQ (l.1 x.1)))⟩⟩
private lemma cJ {m : ℕ} (hm : m ≤ 3) (S : tS k m) (d : s6 m →₀ ℕ) : (yangianDeform hm S).qClass
 (stdSeq d) d = 1 ∧ ∀ d' ≠ d, (yangianDeform hm S).qClass (stdSeq d) d' ≠ 0 → wtDeg d' < wtDeg d :=
 by
 let D:=c9 hm S;let b:=stdSeq d;rcases bL hm S b with⟨a,K,_,z⟩
 rcases gL hm S d with⟨A,_,_,B⟩;let M:=(a+K).toNat
 have i n (h:n≤(0:ℤ)) : D.jantzenFil b n=⊤:=eq_top_iff.mpr fun x _=>by
  have p:b4 S b x∈aD 1 A n:=bA A n h▸trivial
  rw[←B n] at p;rcases p with⟨_,y,q⟩;exact(b4 S b).injective q▸y
 have t n (_:n≥(0:ℤ)+M) : D.jantzenFil b n=⊥:=z n (by omega)
 have g:D.grMult b 0 d=1:=
  let⟨_,_,⟨F⟩⟩:=(yangianDeform_isNormal hm S d).2.2;(cR hm S ..).trans (sI F)
 have c x:=bZ hm S b (i 0 aB) (t _ aB) x;simp only[zero_add] at c
 have J:=(c d).trans ((t5 k m hm).jh_diag d)
 have r:0<M:=fK fun e=>by simp[e] at J
 have u {x n} (p:0≤n) (h:D.grMult b n.toNat x=0) : (D.grMult b n x:nD)* .T (2*n)=0:=by
  rw[Int.toNat_of_nonneg p] at h;simp[h]
 refine⟨(a8 hm S b d i t).trans<|(dZ 0 (fun n f p=>?_)
   (by simp[r])).trans (by simp[D,g]),fun x o w=>(t5 k m
   hm).jh_lt o fun E=>w<|(a8 hm S b x i t).trans<|eV fun n f=>u
   (mem_Ico.mp f).1<|Finset.sum_eq_zero_iff.mp ((c x).trans E) _ (by simp_all)⟩
 rw[←add_sum_erase _ _ (Finset.mem_range.mpr r),Nat.cast_zero] at J;erw[g] at J
 rcases mem_Ico.mp f with⟨h,_⟩
 exact u h<|Finset.sum_eq_zero_iff.mp (Nat.add_left_cancel (J.trans (add_zero 1).symm)) n.toNat
  (mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩)

/-- Existence and uniqueness of the normalized `Z[t, t^{-1}]`-bilinear product on `K_t`. -/
theorem yangianDeform_existsUnique_product {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) (twoGamma :
  (intervalJ m →₀ ℕ) → (intervalJ m →₀ ℕ) → ℤ) : let D := yangianDeform hm S
    ∃! star : DeformedKGroup (intervalJ m) →ₗ[LaurentPolynomial ℤ] DeformedKGroup (intervalJ m)
      →ₗ[LaurentPolynomial ℤ] DeformedKGroup (intervalJ m), ∀ d₁ d₂ : intervalJ m →₀ ℕ, star
      (D.qClass (stdSeq d₁)) (D.qClass (stdSeq d₂)) = (LaurentPolynomial.T (twoGamma d₁ d₂) :
      LaurentPolynomial ℤ) • D.qClass (stdSeq d₁ ++ stdSeq d₂) := by
 intro D;let R:=nD;let b d:=D.qClass (stdSeq
   d);have i:=cJ hm S
 have r:LinearIndependent R b:=linearIndependent_iff'.mpr fun s g A J F=>by
  by_contra H;obtain⟨d,l,y⟩:=(s.filter (g · ≠0)).exists_max_image wtDeg ⟨J,by simp[F,H]⟩
  have w:∑ x∈s,g x*b x d=0:=by simpa[Finsupp.finsetSum_apply] using zA (· d) A
  rw[Finset.mem_filter] at l
  rw[dZ d (fun x j f=>if q:g x=0 then by simp[q] else by
    rw[not_not.mp<|mt ((i x).2 d f.symm) (y x (by simp[j,q])).not_gt,mul_zero]) (absurd
     l.1),
    (i d).1,mul_one] at w;exact l.2 w
 have l N:∀ d,wtDeg d=N→Finsupp.single d 1∈span R (Set.range b):=Nat.strongRecOn N fun _
  z d E=>let v:=b d-Finsupp.single d 1;sub_sub_cancel (b d) (Finsupp.single d 1)▸
  sub_mem (subset_span ⟨d,rfl⟩) (show v∈_ from v.sum_single▸sum_mem fun x (j:x∈v.support)=>
    show Finsupp.single x (v x)∈_ by
     have t:=v.mem_support_iff.mp j
     have f:x≠d:=fun e=>t (by subst e;simp[v,b,D,(i x).1])
     simpa using smul_mem _ (v x) (z _ (E▸(i d).2 x f fun e=>t (by simp[v,b,D,f,e])) x rfl))
 let B:=Module.Basis.mk r fun x _=>Finsupp.induction_linear x (zero_mem _) (fun _ _=>add_mem)
  fun d p=>by simpa using smul_mem _ p (l _ d rfl)
 have n a:B a=D.qClass (stdSeq a):=Module.Basis.mk_apply ..
 exact⟨B.constr R fun a=>B.constr R fun c=>(.T (twoGamma a c):R)•D.qClass (stdSeq a++stdSeq c),
   fun a c=>by rw[←n a,←n c];simp,
   fun _ h=>B.ext fun a=>B.ext fun c=>by rw[B.constr_basis,B.constr_basis,n,n,h]⟩

/-- Canonical rank-1 deformation datum on `J_1 = {1}`. -/
noncomputable def canonSpec1 (k : Type u) [Field k] : DeformSpec k 1 where
  shift := fun _ => 0
  const_zero := fun _ => map_zero _
  adj_ne := fun i j h _ => not_le.mpr (Int.lt_add_of_le_of_pos i.2.1 Int.one_pos) (h ▸ j.2.2)

/-- Positive resolution of Conjectures 2.19, 2.20, and 2.25 in rank `m = 1`. -/
theorem rank1_all_conjectures_hold :
    let D := yangianDeform (k := k) (m := 1) (Nat.le_add_right 1 2) (canonSpec1 k)
    D.IsNormal ∧ AssociativityConjecture D 0 ∧ StrongAssociativityConjecture D (fun _ _ => 0) ∧
      DualityConjecture D := by
 intro D;let c:=Nat.le_add_right 1 2;let g:=jOne (m:=1) aB
 have o (d:iX 1→₀ ℕ):stdSeq d=zQ (d g) g:=by
  have t j:j=g:=zH (le_antisymm j.2.2 j.2.1);rw[stdSeq]
  refine if h:d g=0 then by simp[show d=0 from zG (t · ▸h)]
  else by rw[show d.support={g} by ext j;simp[t j,h]];simp
 let A:=AddMonoidAlgebra nD (iX 1→₀ ℕ)
 have y (l:List _):(l.map fun d=>(AddMonoidAlgebra.single d 1:A)).prod= .single l.sum 1∧
  l.flatMap stdSeq=stdSeq l.sum:=by
  induction l with
  | nil=>exact⟨rfl,by simp[o]⟩
  | cons _ _ s=>exact⟨by simp[s.1],by rw[flatMap_cons,s.2];simp[o]⟩
 let S:=canonSpec1 k;have I d:D.qClass (stdSeq d)= .single d 1:=zG fun B=>by
  have w:=bB c d;have E:=gW c S (stdSeq d);have q:=oP (ε:=stdSeq d) rfl (by simpa[w] using E)
   (by rw[costdSeq,w];simpa[o] using E)
  rcases(yangianDeform_isNormal c S d).2.2 with⟨_,_,⟨J⟩⟩
  rw[a8 c S _ B (a:=0) (K:=1) (fun n h=>eq_top_iff.mpr fun x _=>(q n x).mpr
    (bA (1:Matrix _ _ k⟦X⟧) n h▸trivial)) fun _ h=>eq_bot_iff.mpr fun x G
    =>(b4 S _).injective<|(funext fun i=>by
      simpa[mulVec,dotProduct,one_apply] using zB ((sF 1 _).mp ((q 1 x).mp
        (d6 c S _ h G))) i).trans (b4 S _).map_zero.symm,show Ico (0:ℤ) (0+ (1:ℕ))={0} from rfl]
  simp only[Finset.sum_singleton,mul_zero,T_zero,mul_one,zJ,
   cR,zero_add,mQ J (.refl _),show((yangianPBW k 1 c).head d).jhMult _=_
   from cE (pJ d)]
  let _:=Classical.propDecidable (Nonempty (Iso (headRepJ k d) (headRepJ k B)))
  change((if Nonempty (Iso (headRepJ k d) (headRepJ k B)) then 1 else 0:ℕ):nD)=_
  by_cases e:d=B;· subst e;rw[jW ⟨.refl _⟩,jW rfl,Nat.cast_one]
  rw[jP e,jP (e<|bH c ·),Nat.cast_zero]
 let b:A ≃ₗ[nD] _:=⟨⟨⟨(·.1),fun _ _=>rfl⟩,fun _ _=>rfl⟩,(⟨·⟩),fun _=>rfl,fun _=>rfl⟩
 have z:StrongAssociativityConjecture D (fun _ _=>0):=⟨fun n=>
  b.toLinearMap.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin nD n A).compLinearMap fun _
  => ↑b.symm),fun _=>by change([b.symm _].prod).1=_;simp[b],fun n _ f=>by
    rcases y ((finRange n).map f) with⟨p,q⟩;rw[flatMap_map] at q
    simp only[q,I,pairGammaSum,ite_self,sum_const_zero,T_zero,one_smul];exact zA b (by
      change(ofFn _).prod=AddMonoidAlgebra.single _ 1
      rw[ofFn_eq_map,←p,nA];rfl),
   fun _ r H _ _ F=>zA b<|by
    let u:=ofFn (b.symm<|F ·)
    change u.prod=(ofFn (b.symm<|Fin.cases _ _ ·)).prod
    rw[←u.take_append_drop r,prod_append,ofFn_succ,ofFn_succ,ofFn_zero,
     List.prod_cons,List.prod_cons,prod_nil,mul_one]
    congr 2<;>exact ext_getElem (by simp[u,H.le]) (by simp[u])⟩
 exact⟨yangianDeform_isNormal c S,⟨fun _ _=>rfl,strong_assoc_implies_assoc z⟩,z,
  yangianDeform_duality c S⟩

/-- Ramification scaling `t |-> t^v` on `DeformedKGroup J`. -/
noncomputable def scaleKGroup {J : Set ℤ} (v : ℕ) : DeformedKGroup J →+ DeformedKGroup J :=
  Finsupp.mapRange.addMonoidHom (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (v :
    ℤ))).toAddMonoidHom

/-- Canonical rank-2 deformation datum `(0, X)` on `J_2 = {1, 2}`. -/
noncomputable def canonSpec2 (k : Type u) [Field k] : DeformSpec k 2 where
  shift := fun j => if (j : ℤ) = 2 then PowerSeries.X else 0
  const_zero := fun j => if h : (j : ℤ) = 2 then (congrArg _ (if_pos h)).trans constantCoeff_X
    else (congrArg _ (if_neg h)).trans (map_zero _)
  adj_ne := fun i j h e => X_ne_zero (R := k) <| (sub_zero X).symm.trans <| (congrArg₂ _
    (if_pos (le_antisymm j.2.2 (h.symm ▸ Int.add_le_add_right i.2.1 1)))
    (if_neg fun c : (i : ℤ) = 2 => not_le.mpr (Int.lt_succ 2)
      (c ▸ (h ▸ j.2.2 : (i : ℤ) + 1 ≤ 2)))).symm.trans e

/-- Rank-2 deformation rigidity reducing every `S : DeformSpec k 2` to `canonSpec2`. -/
theorem rank2_deformation_rigidity (S : DeformSpec k 2) (ε : List (intervalJ 2)) :
    let w := S.shift (jTwo le_rfl) - S.shift (jOne (Nat.le_succ 1))
    (yangianDeform (m := 2) (Nat.le_succ 2) S).qClass ε = scaleKGroup (psVal w) ((yangianDeform (m
      := 2) (Nat.le_succ 2) (canonSpec2 k)).qClass ε) := by
 intro w;let o:=fP 2;let g:=canonSpec2 k
 have t:0<psVal w:=(dO S (i:=jOne _) (j:=jTwo aB) rfl).1
 set v:=psVal w;have B:(0:ℤ)<v:=by exact_mod_cast t
 let i:=c9 (k:=k) o
 have L:∃ e:Iso (sC (i S).tL ε).specializeZero (sC (i g).tL ε).specializeZero,
  ∀ q,((i S).jantzenFil ε q).map e.1.toLinearMap=(i g).jantzenFil ε (cG q v):=by
  rcases tB o g ε with⟨A1,A2,Z,Y,K,J⟩
  have hw:HasSubst w:= .of_constantCoeff_zero (by simp[w,S.const_zero]:i4 (R:=k) w=0)
  let z:=substAlgHom (R:=k) hw
  have W i j:t8 S i-t8 S j=z (g.param i-g.param j):=by
   have c (q:iX 2):q=jOne (by omega)∨q=jTwo le_rfl:=
    (by have:=q.2.1;have:=q.2.2;omega:q.1=1∨q.1=2).imp zH zH
   rcases c i with rfl | rfl<;>rcases c j with rfl | rfl<;>
    simp[DeformSpec.param,g,canonSpec2,jOne,jTwo,z,substAlgHom_X,w]<;>ring
  have M {n a b A} (D:aN g n a b A):aN S n a b (A.map z):=by
   induction D with
   | refl l R=>simpa[map_one] using .refl _ l R
   | step r i j N O V U A _ P=>
    let p:r.length+1<n:=by simp[←V]
    have q:(aL g n r.length p i j).map z=aL S n r.length p i j:=
     zF fun _ _=>by simp[aL,aU,one_apply,W i j,apply_ite z]
    exact((dW z.toRingHom A _).trans (zA (A.map z* ·) q)).symm▸ .step r i j N O V U (A.map z) P
  have F0:=oP rfl (nI o S (M Z)) (nI o S (M Y))
  have hM1:A1.map z=A1.map (subst w):=zF fun _ _=>zB (n0 hw) _
  have hM2:A2.map z=A2.map (subst w):=zF fun _ _=>zB (n0 hw) _
  have F u x:x∈(i S).jantzenFil ε u↔
   (fun a=>b4 S ε x a)∈aD (A1.map (subst w)) (A2.map (subst w)) u:=hM1▸hM2▸F0 u x
  have⟨_,_,_,_,p,_⟩:=K;have⟨_,_,_,_,q,_⟩:=J
  let e:=(nH S ε).trans (nH g ε).symm
  have c x:b4 g ε (e.1 x)=b4 S ε x:=(cQ (b4 g ε) _).trans (cQ (a5 ε) _)
  generalize(e:Iso _ _)=E at c ⊢
  refine⟨E,fun u=>oK fun y=>Iff.trans ?_ (oP rfl K J _ y).symm⟩
  rw[←lJ (S.adj_ne (jOne _) (jTwo aB) rfl) t p q]
  have hc1 x (r:E.1 x=y):(fun a=>b4 S ε x a)=fun a=>b4 g ε y a:=
   funext fun a=>(zB (c x) a).symm.trans (zA (fun z=>b4 g ε z a) r)
  have tr {v1 v2:Fin (2^ε.length)→k} {U:Submodule k (Fin (2^ε.length)→k)}
   (he:v1=v2) (hm:v1∈U):v2∈U:=he▸hm
  exact⟨fun⟨x,h,r⟩=>tr (hc1 x r) ((F u x).mp h),
   fun h=>⟨E.1.symm y,(F u _).mpr (tr (hc1 _ (cQ E.1 y)).symm h),cQ E.1 y⟩⟩
 have H n E:(i S).grMult ε n E = if(v:ℤ)∣n then(i g).grMult ε (n/v) E else 0:=by
  rcases L with⟨e,L⟩
  let Q1:=((i S).jantzenFil ε (n+1)).comap ((i S).jantzenFil ε n).subtype
  let Q2:=((i g).jantzenFil ε (cG (n+1) v)).comap
   ((i g).jantzenFil ε (cG n v)).subtype
  let eS:=e.1.ofSubmodules _ _ (L n)
  have hQ:Q1.map eS.toLinearMap=Q2:=oK fun y=>
   ⟨fun⟨x,h,r⟩=>show y.1∈(i g).jantzenFil ε (cG (n+1) v) from
    Set.mem_of_eq_of_mem (zA Subtype.val r).symm (le_of_eq (L (n+1)) ⟨x.1,h,rfl⟩),
    fun(h:y.1∈(i g).jantzenFil ε (cG (n+1) v))=>by
     rcases le_of_eq (L (n+1)).symm h with⟨_,f,r⟩
     rcases le_of_eq (L n).symm y.2 with⟨y0,u,b⟩
     exact⟨⟨y0,u⟩,e.1.injective (b.trans r.symm)▸f,zH b⟩⟩
  let R1:=(sC (i S).tL ε).specializeZero.subquotRep _ _
   (h9 o S ε (n+1)) (h9 o S ε n)
  let R2:=(sC (i g).tL ε).specializeZero.subquotRep _ _
   (h9 o g ε (cG (n+1) v)) (h9 o g ε (cG n v))
  have hI (s:sV k):∀ z,Quotient.equiv Q1 Q2 eS hQ (R1.act s z)=
   R2.act s (Quotient.equiv Q1 Q2 eS hQ z):=nF fun x=>
    show Q2.mkQ (eS ⟨_,_⟩)=Q2.mkQ ⟨_,_⟩ from zA Q2.mkQ (zH (e.2 s x.1))
  refine(cR o S ..).trans<|
   (mQ (Iso.mk (M:=R1) (N:=R2) (Quotient.equiv Q1 Q2 eS hQ) hI) (.refl _)).trans ?_
  have D a b:cG a v=b↔v*(b-1)<a∧a≤v*b:=by
   rw[show cG a v=b↔cG a v≤b∧¬ cG a v≤b-1 by omega,eR t,eR t,not_le,and_comm]
  dsimp only[R2];split_ifs with G
  · rcases G with⟨q,rfl⟩;rw[r7 q B.ne',cR o g,
     (D _ q).mpr ⟨by rw[mul_sub,mul_one];omega,aB⟩,
     (D _ (q+1)).mpr ⟨by rw[add_sub_cancel_right];omega,by rw[kI,mul_one];omega⟩]
  · exact uX (zA ((i g).jantzenFil ε) ((D _ _).mpr
     ⟨by have:=((D n _).mp rfl).1;omega,lt_of_le_of_ne ((D n _).mp rfl).2 (G ⟨_,·⟩)⟩))
 have P:=bR o S ε;have Q:=bR o g ε
 generalize(i S).qClass ε=U at P ⊢;generalize(i g).qClass ε=Y at Q ⊢
 generalize(i S).grMult ε=u at H P;generalize(i g).grMult ε=z at H Q
 refine zG fun E=>LaurentPolynomial.ext fun r=>?_
 change(U E).coeff r=Finsupp.mapDomain (fun s:ℤ=>(v:ℤ)*s) (Y E).coeff r
 rw[P];by_cases d:∃ s,(v:ℤ)*s=r
 · rcases d with⟨s,rfl⟩
   rw[Finsupp.mapDomain_apply (mul_right_injective₀ B.ne'),Q];by_cases h:Even s
   · rcases h with⟨q,rfl⟩;rw[jW ⟨v*q,kI ..⟩,jW ⟨q,rfl⟩,
      show(v:ℤ)*(q+q)=2*(v*q) by ring,
        r7 _ mM,show(q+q)/2=q by omega,H,
      jW ⟨q,rfl⟩,r7 q B.ne']
   · rw[jP h];split_ifs with p;· rcases p with⟨z',hz'⟩;rw[H,jP fun⟨q,hq⟩=>
      h ⟨q,mul_left_cancel₀ B.ne'<|by
      rw[hz',show z'+z'=2*z' by omega,r7 _ mM] at hq;linarith⟩];simp
     rfl
 · rw[Finsupp.mapDomain_of_notMem_range _ _ d];split_ifs with p
   · rcases p with⟨z',hz'⟩;rw[H,jP fun⟨q,hq⟩=>d ⟨q+q,by
      rw[hz',show z'+z'=2*z' by omega,r7 _ mM] at hq;linarith⟩];simp
   rfl

end YangianDeformations
section MainCounterexamples
open PowerSeries Matrix Finset Submodule BialgRep Function TensorProduct Fin
open Module (finrank finrank_pos finrank_pi finrank_prod)
open LaurentPolynomial (T T_zero T_add)
open RingHom (map_det mapMatrix_apply)
open Nat (two_pow_pos zero_le pow_lt_pow_right le_succ le_add_left)
private abbrev aP (R : Type*) n:=Matrix (Fin n) (Fin n) R
private abbrev d8:=Module.Finite
section FieldOnly
variable {k : Type u} [Field k]
private noncomputable abbrev b5:=fE (R:=k)
private lemma aX {r} (A : aP k⟦X⟧ r) (d : ℕ) (v : Fin r → k) :
 v∈aD 1 A d ↔ ∃ g,aY k _ g=v∧∀ i,X^d∣(A *ᵥ g) i := by
 have c a x:cC k a*(cC k (-a)*x)=x:=by simp[←mul_assoc,←eY,fV]
 have p g i:aC A (cC k (-d:ℤ)•aA k _ g) i=cC k (-d)*
  aF k ((A*ᵥg) i):=by simp[aC,aA,mulVec,dotProduct]
 simp only[gX,Submodule.mem_map,restrictScalars_mem,mem_comap,LinearMap.restrictScalars_apply,aE]
 exact exists_congr fun _=>and_comm.trans<|and_congr_right'<|forall_congr' fun _=>
  exists_congr fun _=>⟨fun e=>(cF<|by rw[map_mul,←bO,e,p,c]
   ).symm,fun e=>by rw[p,e,map_mul,←bO];simpa using(c (-d) _).symm⟩
private lemma k6 {r} {A₁ A₂ B : aP k⟦X⟧ r} {c : k⟦X⟧} (O : c ≠ 0) (p : B * A₁ = c • 1) (q : A₁ * B =
 c • 1) (n : ℤ) {v} (H : v ∈ aD A₁ A₂ n) : B.map b5 *ᵥ v∈aD 1 (A₂*A₁) (n+2*psVal c) := by
 rcases cV O with⟨u,U⟩;let a:ℤ:=psVal c;let L:=aC (k:=k) (r:=r)
 have m M N y:L M (L N y)=L (M*N) y:=by simp[L,aC]
 have s y:L (c•1) y=(cC k a*aF k u)•y:=by
  rw[show L _ y=aF k c•y from funext fun _=>by
   simp[L,aC,Matrix.smul_apply,one_apply,apply_ite,mulVec,dotProduct],U,map_mul,←bO,mul_comm]
 have z {x} (h:x∈bM k (Fin r)) (d:ℤ) {y} (e:cC k (-d)•y=(cC k a*aF k u)•x) :
   cC k (-(a+d))•y∈bM k _:=by
  rw[neg_add,eY,mul_smul,e];exact fun i=>let ⟨f,g⟩:=h i;⟨u*f,by
   change _=cC k (-a)*(cC k a*aF k u*x i)
   rw[map_mul,←g,←aJ,←aJ,←eY,neg_add_cancel,fV,one_mul]⟩
 rcases H with⟨g,hg,rfl⟩;refine⟨B*ᵥg,?_,by ext;simp[aY,mulVec,dotProduct]⟩
 let E:=aA k (Fin r)
 have b:L B (E g)∈(dR ..).map ((L B).restrictScalars k⟦X⟧):=⟨_,hg,rfl⟩
 rw[dR,Submodule.map_iSup] at b;change E (B*ᵥg)∈dR ..
 rw[show E (B*ᵥg)=L B (E g) from funext fun _=>by
  simp[E,L,aC,aA,mulVec,dotProduct]]
 refine SetLike.le_def.mp (iSup_le ?_) b;rintro t _ ⟨w,W,rfl⟩
 refine le_iSup (fun d=>zScale d _⊓zScale (n+2*a-d) _) (a+t) ⟨(aE ..).mpr ?_,(aE ..).mpr ?_⟩
 · rcases(aE ..).mp W.1 with⟨y,Y,e⟩;exact⟨_,z Y t (by
    rw[←(L B).map_smul,←e];exact(m B A₁ y).trans (p▸s y)),funext fun _=>by
    simp[L,aC,Matrix.map_one _ (map_zero _) (map_one _)]⟩
 · change L (A₂*A₁) (cC k _•L B w)∈bM k _
   rw[map_smul,show -(n+2*a-(a+t))= -(a+(n-t)) by omega]
   exact z ((aE ..).mp W.2:L A₂ _∈_) (n-t) (by
    rw[←m,m A₁ B,q,s,map_smul,smul_comm,←(L A₂).map_smul])
private lemma i2 {a u : k⟦X⟧} (ha : a ≠ 0) (hu : b5 u ≠ 0) :
 a*u≠0∧psVal (a*u)=psVal a:=have h:=isUnit_iff_constantCoeff.mpr hu.isUnit
 ⟨mN ha h.ne_zero,by rw[eK ha h.ne_zero,dF h,add_zero]⟩
private lemma gI {s} {T Z : aP k⟦X⟧ s} (e : Fin s → ℕ) (p : T.det ≠ 0)
 (q : (Z.map b5).det ≠ 0) (r : ∀ i j, X ^ e j ∣ (T * Z) i j) (t : psVal T.det = ∑ j, e j)
 (n : ℤ) : aT 1 T n=(univ.filter fun j=>(e j : ℤ)=n).card := by
 choose w g using r;have f:T*Z=of w*diagonal (X^e ·):=ext fun _ _=>by simp[mul_diagonal,g,mul_comm]
 rcases i2 p (u:=Z.det) (by rwa[mP]) with⟨a,b⟩
 rw[←mU,f,mU,det_diagonal,prod_pow_eq_pow_sum] at a b
 have c:=left_ne_zero_of_mul a;rcases cV c with⟨u,d⟩
 rw[eK c (right_ne_zero_of_mul a),cB,t] at b;refine iU q ?_ f n
 rw[←mapMatrix_apply,←mP,d,show psVal _=0 by omega]
 simpa using(isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
private lemma cM {s} {T : aP k⟦X⟧ s} (a : T.det ≠ 0) (N : ℕ)
 (b : psVal T.det ≤ N) : ∑ d∈range (N+1),d*aT 1 T d=psVal T.det := by
 rcases dG T a with⟨P,Q,e,f⟩;have v:psVal T.det=∑ j,e j:=by
  rw[←gS P Q T a,f,det_diagonal,prod_pow_eq_pow_sum,cB]
 rw[v,←sum_fiberwise_of_maps_to (g:=e) fun j _=>mem_range.mpr<|Nat.lt_succ_of_le<|
  (single_le_sum (fun _ _=>zero_le _) (lM j)).trans (v▸b)];refine dY rfl fun d _=>?_
 simp only[gA f d,Nat.cast_inj,mul_comm d,←a9,←Finset.sum_const]
 exact dY rfl fun _ h=>(mem_filter.mp h).2.symm
private lemma oW {a b c : k⟦X⟧} (p : b5 a = 0) (q : b5 b = 0) (r : b5 c = 0)
 (j : iX 3) : b5 (if (j : ℤ)=1 then a else if (j : ℤ)=2 then b else c)=0:=by split_ifs<;>assumption
private lemma rG {a b c : k⟦X⟧} (p : b - a ≠ 0) (q : c - b ≠ 0) (i j : iX 3)
 (h : (j : ℤ) = i + 1) : (if (j : ℤ)=1 then a else if (j : ℤ)=2 then b else c) -
 (if (i : ℤ)=1 then a else if (i : ℤ)=2 then b else c)≠0 := by
 rcases(by have:=i.2.1;have:=j.2.2;omega:(i:ℤ)=1∨(i:ℤ)=2) with e|e<;>simp[e,h,p,q]
/-- Spectral-shift axioms for `mkSpec3`. -/
theorem mkSpec3_laws {a₁ a₂ a₃ : k⟦X⟧} (h₁ : constantCoeff a₁ = 0) (h₂ : constantCoeff a₂ = 0)
 (h₃ : constantCoeff a₃ = 0) (hδ₁ : a₂ - a₁ ≠ 0) (hδ₂ : a₃ - a₂ ≠ 0) :
 (let sh : intervalJ 3 → k⟦X⟧ := fun j =>
   if (j : ℤ) = 1 then a₁ else if (j : ℤ) = 2 then a₂ else a₃
  (∀ j, constantCoeff (sh j) = 0) ∧ ∀ i j : intervalJ 3, (j : ℤ) = i + 1 → sh j - sh i ≠ 0) :=
 ⟨oW h₁ h₂ h₃,rG hδ₁ hδ₂⟩
/-- Rank-3 spectral-shift datum on `J_3 = {1, 2, 3}`. -/
noncomputable def mkSpec3 (a₁ a₂ a₃ : k⟦X⟧) (h₁ : constantCoeff a₁ = 0) (h₂ : constantCoeff a₂ = 0)
 (h₃ : constantCoeff a₃ = 0) (hδ₁ : a₂ - a₁ ≠ 0) (hδ₂ : a₃ - a₂ ≠ 0) : DeformSpec k 3 :=
 ⟨_, (mkSpec3_laws h₁ h₂ h₃ hδ₁ hδ₂).1, (mkSpec3_laws h₁ h₂ h₃ hδ₁ hδ₂).2⟩
/-- Lower valuation exponent of `[L(0, 0, 0)]` in `[M(1, 2, 1)]_t`. -/
noncomputable def m121MinExp (S : DeformSpec k 3) : ℕ :=
 let δ₁ := S.shift (jTwo (le_succ 2)) - S.shift (jOne (le_add_left 1 2))
 let δ₂ := S.shift jThree - S.shift (jTwo (le_succ 2))
 @ite _ (δ₁ + δ₂ = 0) (Classical.propDecidable _) (psVal δ₁ + psVal δ₂)
  (min (psVal δ₁ + psVal δ₂) (psVal (δ₁ + δ₂)))
private lemma rH (n : ℕ) (h : 0 < n) : b5 (X^n:k⟦X⟧)=0:=by simp[h.ne']
private lemma qE (m : ℕ) : (X^m:k⟦X⟧) - 0≠0:=by simp[X_ne_zero]
private lemma qF (m : ℕ) (h : 0 < m) (r : Fin (m + 1)) :
 b5 (if r.1=0 then (2:k⟦X⟧)*X^m else if r.1=m then 0 else X^(m+r.1))=0:=by split_ifs<;>simp[h.ne']
private lemma nJ (c : k) : b5 (C c*X)=0:=by simp
private lemma qG {c : k} (h : c ≠ 0) : C c*X - 0≠0:=fun e=>by
 simpa[h] using zA (coeff (R:=k) 1) e
private lemma nK (a r : ℤ) : (T a:nD).coeff r=if a=r then 1 else 0:=zJ
private lemma f5 {J : Set ℤ} {q qM qP : sB J} {dTop dMid dBot : J →₀ ℕ} {v : ℕ} {b c : ℤ} (a : 0 <
 v) (h : q = (T b : nD) • qM + (T c * (T (-2 * v) - T (2 * v)) : nD) • qP) (e : q dTop = 1) (f : qM
 dTop = 1) (i : qP dTop = 0) (j : q dMid = 1) (l : qM dMid = T (4 * v)) (m : qP dMid = 1) (n : ∀ r,
 0 ≤ (q dBot).coeff r) (r : ℤ) : 0≤(qM dBot+(1 - T (4*v))*qP dBot).coeff r := by
 have g d r:=zA (fun x:sB J=>(x d).coeff r) h;have p:=g dTop 0;have s:=g dMid 0
 simp only[r1,Finsupp.sub_apply,Finsupp.smul_apply,e,f,i,j,l,m,
  a9,mul_zero,mul_one,mul_sub,add_zero,←T_add,AddMonoidAlgebra.coeff_add,
  AddMonoidAlgebra.coeff_sub,nK,show(1:nD).coeff 0=1 by rw[←T_zero,nK];rfl] at p s
 obtain⟨rfl,rfl⟩:b=0∧c=2*v:=by split_ifs at p s<;>omega
 rw[h,T_zero,one_smul,mul_sub,←T_add,←T_add,show 2*(v:ℤ)+-2*v=0 by omega,
  show 2*(v:ℤ)+2*v=4*v by omega,T_zero] at n;simpa[smul_eq_mul] using n r
private abbrev g9:=jOne (le_add_left 1 2)
private abbrev f9:=jTwo (le_succ 2)
private lemma gP : let a:=g9;let b:=f9;let s:=stdSeq;let c:=s9
 s (wt3 0 0 0)=[]∧s (wt3 1 0 0)=[a]∧s (wt3 0 1 0)=[b]∧s (wt3 0 0 1)=[c]∧
 s (wt3 1 1 0)=[b,a]∧s (wt3 0 1 1)=[c,b]∧s (wt3 1 1 1)=[c,b,a]∧
 s (wt3 0 1 2)=[c,c,b]∧s (wt3 1 1 2)=[c,c,b,a]∧s (wt3 1 2 1)=[c,b,b,a]∧
 s (wt3 1 2 2)=[c,c,b,b,a]:=by
 have f a b c:stdSeq (wt3 a b c)= .replicate c s9++ .replicate b f9++ .replicate a g9:=by
  have v:wt3 a b c g9=a∧wt3 a b c f9=b∧wt3 a b c s9=c:=by
   simp[wt3,jOne,jTwo,jThree,zT]
  let g n (x:iX 3):=if n=0 then [] else [x];let l:=g c s9++g b f9++g a g9
  have d:l.Nodup∧l.Pairwise (fun x y:iX 3=>(y:ℤ)≤x):=by
   dsimp[l,g];split_ifs<;>simp +contextual [jOne,jTwo,jThree,zT,-Subtype.coe_le_coe,or_imp]
  rw[stdSeq,((List.perm_ext_iff_of_nodup (sort_nodup ..) d.1).mpr fun x=>by
   rcases eI aB x with⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩<;>dsimp[l,g]<;>
    split_ifs<;>simp_all[jOne,jTwo,jThree,zT]).eq_of_pairwise
   (fun _ _ _ _ p q=>zH (le_antisymm q p)) (pairwise_sort ..) d.2]
  have r n x (h:wt3 a b c x=n):(g n x).flatMap (fun y=>.replicate (wt3 a b c y) y)=
    .replicate n x:=by dsimp[g];split_ifs<;>simp_all
  simp only[l,List.flatMap_append,r c _ v.2.2,r b _ v.2.1,r a _ v.1]
 simp[f]
private abbrev oQ (p : Fin 3):=if p=1 then !![(0:ℤ),1;1,0] else !![-1,-1;0,1]
private noncomputable abbrev lF {n} (Q : Fin 3 → aP ℤ n) (p : Fin 3) (d : k⟦X⟧) :=
 (1:aP k⟦X⟧ n)+d•(Q p).map (hO k⟦X⟧)
private noncomputable abbrev k0 {n} (Q : Fin 3 → aP ℤ n) (a b : k⟦X⟧) :=
 let f:=lF Q;f 2 (1+b)*f 1 (1+b)*f 0 (2+a+b)*f 1 (1+a)*f 2 (1+a)
private noncomputable abbrev pK (a b : k⟦X⟧) :=
 let p:=a*b;let s:=a+b;let w:=(2+a)*(2+b)
 !![p*(p-(2+s)^2),(2+s)*(s*(2+s)+p*(2+2*s+p));p*(w*(2+s)),w*(p-s*(2+s))]
end FieldOnly
variable (k : Type u) [Field k] [CharZero k]
private abbrev f6:=r8 k (nV k) k
private noncomputable abbrev a3 {m}:=sC (tC (m:=m) k)
private noncomputable abbrev aK {m}:=headRepJ (m:=m) k
private noncomputable abbrev a4 {m}:=yangianDeform (k:=k) (m:=m)
variable {k}
private noncomputable abbrev aV {m}:=a5 (k:=k) (m:=m)
private abbrev nL {m} (h : m ≤ 3):=yangianCat_isMonoidalSerreSubcat (k:=k) h
private abbrev i3 {m}:=gE (k:=k) (m:=m)
private noncomputable abbrev oR {A B D : f6 k} (g : Hom B D) (f : Hom A B) : Hom A D :=
 ⟨g.1.comp f.1,fun b x=>(zA g.1 (f.2 b x)).trans (g.2 b _)⟩
private noncomputable abbrev l6 {M N : f6 k} (e : Iso M N) : Hom M N:=⟨e.1.toLinearMap,e.2⟩
private noncomputable def fY (M : f6 k) (c : k) : Submodule k M.V :=
 LinearMap.ker (M.act (tMode k 0 0 1)-M.act (tMode k 1 1 1)-c• .id)
private noncomputable def k1 (M : f6 k) (c : k) : ℕ:=finrank k (fY M c)
private lemma vF {m} (a : m ≤ 3) {P : f6 k} (b : t6 k m P) [Nontrivial P.V] :
 ∃ U s,∃ d:iX m →₀ ℕ,Nonempty (Iso (P.subrep U s) (aK k d))∧0<finrank k U ∧
 ∀ x,P.jhMult (aK k x)=(if x=d then 1 else 0)+(P.quotRep U s).jhMult (aK k x) := by
 have:=b.1;obtain⟨U,s,h⟩:=eX P;have:Nontrivial U:=h.1;obtain⟨d,⟨e⟩⟩:=b.2 _ h (by
  rw[aS P _ U s h,cE h,jW ⟨.refl _⟩];omega);refine⟨U,s,d,⟨e⟩,finrank_pos,fun x=>(aS P _ U s
  (i3 x)).trans<|zA (·+_) ?_⟩;rw[bT e (.refl _),cE (i3 d)];split_ifs with p q q
 exacts[rfl,(q (bH a p).symm).elim,(p (q▸⟨.refl _⟩)).elim,rfl]
private lemma kX {m} (a : m ≤ 3) {M : f6 k} (b : t6 k m M) {c}
 {v : M.V} (f : v ≠ 0) (g : v ∈ fY M c) : ∃ d:iX m →₀ ℕ,M.jhMult (aK k d)≠0∧k1 (aK k d) c≠0 := by
 generalize i:finrank k M.V=n;induction n using Nat.strong_induction_on generalizing M with
 | h n j=>
 have:=b.1;have:Nontrivial M.V:=⟨⟨v,0,f⟩⟩;obtain⟨U,s,d,⟨e⟩,_,l⟩:=vF a b
 by_cases h:v∈U
 · have:=((yangianPBW_laws k m a).2.1 d).1.1;have:Nontrivial (fY (aK k d) c):=
    ⟨⟨⟨e.1 ⟨v,h⟩,by
     let E:U→ₗ[k](aK k d).V:=e.1.toLinearMap
     change (aK k d).act _ (e.1 _)-(aK k d).act _ (e.1 _)-c•E ⟨v,h⟩=0
     rw[←e.2 _ ⟨v,h⟩,←e.2 _ ⟨v,h⟩];change E ⟨_,s _ h⟩-E ⟨_,s _ h⟩-c•E _=0
     rw[←E.map_smul,←E.map_sub,←E.map_sub];exact e.1.map_eq_zero_iff.mpr (zH g)⟩,0,fun z=>
     f (zA Subtype.val (e.1.map_eq_zero_iff.mp (zA Subtype.val z)))⟩⟩
   exact⟨d,by simp[l],finrank_pos.ne'⟩
 · have:=U.finrank_quotient_add_finrank;obtain⟨x,_,q⟩:=j _
    (show finrank k (M.V⧸U)<n by omega)
    ((nL a).quot_closed U s b) (mt (Quotient.mk_eq_zero U).mp h) (by
     change U.mkQ (M.act _ v)-U.mkQ (M.act _ v)-c•U.mkQ v=0
     rw[←map_smul,←map_sub,←map_sub,show M.act _ v-_-c•v=0 from g,map_zero]) rfl
   exact⟨x,by rw[l];omega,q⟩
private lemma f7 {m} (q : iX m) (l : List (iX m)) (b : Fin 2) (x : (a3 k l).V)
 {c} (u : c < 2 ^ l.length) (v : aV l x = Pi.single ⟨c, u⟩ 1) :
 aV (q::l) (Pi.single b (1:k)⊗ₜ[k]x)=Pi.single ⟨b.1*2^l.length+c,by
 have:=b.2;simp only[nB,Nat.pow_succ];nlinarith⟩ 1:=funext fun i=>by
 let g (j:iX m):k:=(j.1-1:ℤ);let n:=2^l.length
 have w:i.1=b.1*n+c↔i.1 / n=b.1∧i.1 % n=c:=⟨fun e=>by
  simp[e,n,mul_comm b.1,Nat.mul_add_div (two_pow_pos _),Nat.div_eq_of_lt u,
   Nat.mod_eq_of_lt u],fun⟨p,r⟩=>by rw[←p,←r,mul_comm,Nat.div_add_mod]⟩
 change (Pi.single b 1:Fin 2→k) ⟨i.1 / 2^(l.map g).length,Nat.div_lt_of_lt_mul (by
  simpa[Nat.pow_succ,mul_comm] using i.2)⟩*aV l x ⟨i.1 % 2^(l.map g).length,by
   rw[l.length_map g];exact Nat.mod_lt _ (two_pow_pos _)⟩=_
 simp only[List.length_map,v,zI,c8,show 2^l.length=n from rfl,w,ite_mul,one_mul,zero_mul,←ite_and]
private noncomputable abbrev rJ {A B P Q : f6 k} (f : Hom A B) (g : Hom P Q) :
 Hom (A.tensor P) (B.tensor Q):=let F:=cY f.1 g.1;⟨F,bX
  (M:=A.tensor P) (N:=B.tensor Q) F fun i j n _=>DFunLike.congr_fun (TensorProduct.ext' fun x y=>by
    change F ((A.tensor P).act _ (x⊗ₜy))=(B.tensor Q).act _ (f.1 x⊗ₜg.1 y)
    simp only[F,bW,map_sum,map_tmul,f.2,g.2] :
   F.comp ((A.tensor P).act _)=((B.tensor Q).act _).comp F)⟩
private lemma e6 {m} (hm : m ≤ 3) (d : iX m →₀ ℕ) {M : f6 k}
 [d8 k M.V] (f : Hom (a3 k (stdSeq d)) M) {F1 F0} (h1 : uD M F1)
 (h0 : uD M F0) (hv : f.1 ((aV _).symm (Pi.single ⟨0, by positivity⟩ 1)) ∈ F0) :
 (jG f.1→1≤(M.subrep F0 h0).jhMult (aK k d)) ∧
 (f.1 ((aV _).symm (Pi.single ⟨0,by positivity⟩ 1))∉F1 →
 1≤(uT M F1 F0 h1 h0).jhMult (aK k d)) := by
 let g (j:iX m):{r // 1≤r} × k:=(⟨1,aB⟩,(j.1-1:ℤ))
 have u (l:List (iX m)):∃ e:Iso (a3 k l) (krRep k (l.map g)),
   aV l (e.1.symm (nQ _))=Pi.single ⟨0,by positivity⟩ 1:=by
  induction l with
  | nil=>exact⟨.refl _,funext fun i=>(eq_zero i).symm▸rfl⟩
  | cons j s ih=>
   rcases ih with⟨e,he⟩;let E:=e.1.lTensor (tC k j).V
   exact⟨⟨E,(rJ (A:=tC k j) ⟨.id,fun _ _=>rfl⟩ (l6 e)).2⟩,(zA (aV _)<|E.symm_apply_eq.mpr<|zA
     ((Pi.single 0 1:(tC k j).V)⊗ₜ[k]·) (e.1.apply_symm_apply _).symm).trans
     (by simpa using f7 j s 0 _ _ he)⟩
 let l:=stdSeq d;let S:=a3 k l;let r:=yangianPBW_laws k m hm
 let c:=f.1.codRestrict F0 fun x=>by
  rcases u l with⟨e,he⟩
  have u:gO (l.map g):=by rw[hN hm d];exact fC _ _ _
  let Q:=(F0.comap f.1).map e.1.toLinearMap
  have t:e.1 x∈Q:=(u Q (fun b _ ⟨y,p,q⟩=>⟨_,show f.1 _∈F0 from(f.2 b y).symm▸h0 b p,q▸e.2 b y⟩)
   ⟨_,(aV l).symm_apply_eq.mpr he.symm▸hv,e.1.apply_symm_apply _⟩).symm▸trivial
  rcases t with⟨_,p,q⟩;exact e.1.injective q▸p
 let J:=aK k d;have o {N P:f6 k} [d8 k P.V] (p:Hom N P) (hp:jG p.1) :
   N.jhMult J≤P.jhMult J:=by
  have r:P.IsSubrep (fT p.1):=fun b _ ⟨x,e⟩=>⟨_,e▸p.2 b x⟩
  rw[aS P _ _ r (i3 d),bT (Iso.symm
   ⟨.ofInjective p.1 hp,fun b x=>zH (p.2 b x)⟩:Iso (P.subrep _ r) N) (.refl _)]
  exact Nat.le_add_right ..
 have:d8 k (M.subrep F0 h0).V:=inferInstanceAs (d8 k F0)
 refine⟨fun i=>r.2.2.2.2.2.1 d▸o (P:=M.subrep F0 h0) ⟨c,fun b x=>zH (f.2 b x)⟩
  fun _ _ e=>i (zA Subtype.val e),fun n=>?_⟩
 let U:=F1.comap f.1;have:d8 k S.V:= .equiv (aV l).symm
 have q:S.IsSubrep U:=fun b _ h=>show f.1 _∈F1 from(f.2 b _).symm▸h1 b h
 rcases r.2.2.1 d with⟨W,_,-,z,⟨e⟩⟩;let K:=F1.comap F0.subtype
 have w:=z U q fun t=>n (show _∈U from t.symm▸trivial)
 have:d8 k (S.quotRep U q).V:=inferInstanceAs (d8 k (S.V⧸U))
 let Q:=uT M F1 F0 h1 h0;have:d8 k Q.V:=inferInstanceAs (d8 k (F0⧸K))
 exact((cE (i3 d)).trans (jW ⟨.refl _⟩)).ge.trans<|(dJ
  (M:=S.quotRep U q) (N:=J) ⟨e.1.toLinearMap.comp (factor w),fun b=>
   Quotient.ind' (e.2 b<|W.mkQ ·)⟩ (e.1.surjective.comp (factor_surjective w))
   (i3 d)).trans<|o (P:=Q) ⟨U.mapQ K c fun _=>id,
   fun b=>Quotient.ind' fun x=>zA K.mkQ (zH (f.2 b x))⟩
   (LinearMap.ker_eq_bot.mp<|(ker_mapQ U K c fun _=>id).trans<|mkQ_map_self U)
private noncomputable abbrev lG (k) [Field k] : k→ₗ[k](Fin 2→k)⊗[k](Fin 2→k) :=
 let e b:Fin 2→k:=Pi.single b 1;LinearMap.toSpanSingleton k _ (e 0⊗ₜ[k]e 1-e 1⊗ₜ[k]e 0)
private noncomputable def sJ (a : k) : Hom (unit k (nV k) k) ((sL k k (a+1)).tensor (sL k k a)) :=
 let U:=unit k (nV k) k;let A:=sL k k (a+1);let B:=sL k k a
 ⟨lG k,bX (M:=U) (N:=A.tensor B) (lG k) fun i j n c x=>by
  let _:=ratAlgOf k k;rcases n with _|r;· cases c
  let H:=normShift a*normShift (a+1);let L:=invShiftSeries (R:=k);let K:=coeff (R:=k) (r+1)
  have u:K (H*L (a+1))=K (H*L a)+K (H*(L (a+1)*L a)):=(zA (K<|H* ·)<|eq_add_of_sub_eq<|by
   simpa using cW (a+1) a).trans (by rw[kI,map_add,add_comm])
  let V:=Fin 2→k;have v (t:V⊗[k]V):K H•t+K (H*L a)•t=0:=by
   rw[←add_smul,show K H+K (H*L a)=0 by
    simpa[K,H,L,mul_add] using zA K (fS a),zero_smul]
  rw[show U.act _ x=yangianCounitAlgHom k _•x from rfl,bD,jP (by simp),
   zero_smul];dsimp only[K,L] at u v;let e b:V:=Pi.single b 1
  let w p q:(A.tensor B).V:=(e p:A.V)⊗ₜ[k](e q:B.V)
  have f p q:(A.tensor B).act _ (w p q)=_:=(bW A B i j (r+1) (e p) (e q)).trans
   (by simp only[A,B,cP];exact @cH k _ (ratAlgOf k k) 1 1 ..)
  let y:k:=x;change lG k 0=(A.tensor B).act _ (y•(w 0 1-w 1 0))
  rw[map_zero,map_smul,map_sub];refine(smul_eq_zero.mpr<|.inr<|sub_eq_zero.mpr<|(f 0 1).trans<|
   (?_:(_:_⊗[k]_)=_).trans (f 1 0).symm).symm;simp only[show spinNormSeries 1 (a+1)*
   spinNormSeries 1 a=H by simp[spinNormSeries,H,mul_comm],Nat.sub_self,Nat.cast_zero,add_zero,u]
  fin_cases i<;>fin_cases j<;>simp[e,cO,sum_univ_two,add_smul,←add_assoc,v]⟩
private noncomputable def aH : ∀ (p:List (iX 3)) (b a:iX 3),
 (b : ℤ)=a+1→∀ q,Hom (a3 k (p++q)) (a3 k (p++b::a::q))
 | [],b,a,h,q =>
  let G:=a3 k q;let z (j:iX 3):k:=((j:ℤ) - 1:ℤ);let A:=tC k a;let B:=tC k b
  let U:=unit k (nV k) k;let s:Hom U (B.tensor A):=⟨lG k,Eq.ndrec (motive:=fun u=>∀ y x,
   lG k (U.act y x)=((sL k k u).tensor A).act y (lG k x)) (sJ (z a)).2 (by simp[z,h]:z a+1=z b)⟩
  oR (l6 (cX B A G)) (oR (rJ s ⟨.id,fun _ _=>rfl⟩) (l6 (lO G).symm))
 | x::p,b,a,h,q=>rJ ⟨.id,fun _ _=>rfl⟩ (aH p b a h q)
private lemma aO (p : List (iX 3)) (b a : iX 3)
 (h : (b : ℤ) = a + 1) (q : List (iX 3)) : let f:=aH (k:=k) p b a h q
 jG f.1∧aV (p++b::a::q) (f.1 ((aV _).symm (Pi.single ⟨0,by positivity⟩ 1)))=
  Pi.single ⟨2^q.length,pow_lt_pow_right (by omega) (by simp;omega)⟩ 1 -
  Pi.single ⟨2^(q.length+1),pow_lt_pow_right (by omega) (by simp;omega)⟩ 1:=by
 let V:=Fin 2→k;induction p with
 | nil=>
  refine⟨?_,?_⟩<;>rw[aH]
  · let g:=lift (LinearMap.mk₂ k (fun u v:V=>u 0*v 1) (fun _ _ _=>kH ..)
     (fun _ _ _=>aJ ..) (fun _ _ _=>kI ..) fun _ _ _=>mL ..)
    have i:g.comp (lG k)= .id:=LinearMap.ext_ring (by simp[g,lG]);let W:=(a3 k q).V
    exact(cT k V V W).injective.comp<|(LeftInverse.injective (g:=g.rTensor W)<|zD (by
      rw[←LinearMap.rTensor_comp,i,LinearMap.rTensor_id]:(g.rTensor W).comp _= .id)).comp
     (TensorProduct.lid k W).symm.injective
  · have z:=(aV (k:=k) q).apply_symm_apply (Pi.single ⟨0,by positivity⟩ 1)
    change aV (b::a::q) (cT k V V _ (lG k 1⊗ₜ[k]_))=_
    rw[lG,LinearMap.toSpanSingleton_apply,one_smul,sub_tmul,map_sub,assoc_tmul,assoc_tmul,
     qX];dsimp only[jA];erw[map_sub]
    refine jH (· - ·) ((f7 b (a::q) 0 _ _ (f7 a q 1 _ _ z)).trans ?_)
     ((f7 b (a::q) 1 _ _ (f7 a q 0 _ _ z)).trans ?_)<;>(congr 1;ext;simp)
 | cons x p u=>
  let l:=p++b::a::q;let r:=p++q;refine⟨?_,?_⟩
  · obtain⟨g,e⟩:=(aH (k:=k) p b a h q).1.exists_leftInverse_of_injective
     (LinearMap.ker_eq_bot.mpr u.1);rw[aH]
    exact LeftInverse.injective (g:=g.lTensor V)<|zD (by
     rw[←LinearMap.lTensor_comp,e,LinearMap.lTensor_id] :
      (g.lTensor V).comp (LinearMap.lTensor V _)= .id)
  · have t (s:List _) n (c:n<2^s.length):aV (k:=k) (x::s)
     (Pi.single 0 1⊗ₜ[k](aV s).symm (Pi.single ⟨n,c⟩ 1))=
     Pi.single ⟨n,c.trans (pow_lt_pow_right (by omega) s.length.lt_succ_self)⟩ 1:=
     (f7 x s 0 _ c ((aV s).apply_symm_apply _)).trans (zA (Pi.single · 1) (kF (by simp)))
    change aV _ ((aH (x::p) ..).1 ((aV (x::r)).symm (Pi.single ⟨0,two_pow_pos _⟩ 1)))=_
    rw[(aV (x::r)).symm_apply_eq.mpr (t r 0 (two_pow_pos _)).symm,aH]
    change aV (x::l) (Pi.single 0 1⊗ₜ[k](aH p b a h q).1 _)=_;dsimp only[r]
    rw[←(aV l).symm_apply_eq.mpr u.2.symm,map_sub];erw[tmul_sub,map_sub]
    exact jH (· - ·) (t l _ _) (t l _ _)
private lemma vG {m} (a : m ≤ 3) {P : f6 k} (b : t6 k m P) : ∃ F:Finset (iX m →₀ ℕ),(∀ d,P.jhMult
 (aK k d)≠0→d∈F) ∧ ∀ G,F⊆G→finrank k P.V=∑ d∈G,P.jhMult (aK k d)*finrank k (aK k d).V := by
 generalize c:finrank k P.V=n;induction n using Nat.strong_induction_on generalizing P with
 | h n i=>
 have:=b.1;by_cases z:n=0
 · have:=Module.finrank_zero_iff.mp (c▸z)
   exact⟨∅,fun _ h=>(h (bI ..)).elim,fun _ _=>by simp[bI,z]⟩
 have:Nontrivial P.V:=Module.finrank_pos_iff.mp (fK (c▸z))
 obtain⟨U,s,d0,⟨e⟩,_,ad⟩:=vF a b;have q:=U.finrank_quotient_add_finrank
 rcases i _ (show finrank k (P.V⧸U)<n by omega) ((nL a).quot_closed U s b) rfl with
  ⟨F,o,f⟩
 refine⟨insert d0 F,fun d h=>mem_insert.mpr<|(em _).imp_right fun p=>
  o d (by simpa[ad,p] using h),fun G r=>?_⟩
 simp_rw[ad,kH,dV,←f G ((subset_insert ..).trans r),ite_mul,one_mul,
  zero_mul,lU,jW (r (mem_insert_self ..)),←e.1.finrank_eq]
 exact c.symm.trans<|q.symm.trans (add_comm ..)
private lemma nM {m} (hm : m ≤ 3) : ∀ l:List (iX m),t6 k m (a3 k l)
 | []=>(nL hm).unit_mem
 | j::s=>(nL hm).tensor_closed ((yangianPBW_laws k m hm).1 j).1 (nM hm s)
private lemma fO {m} (a : m ≤ 3) (S : hY k m) (d) {A : aP k⟦X⟧ (2 ^ (stdSeq d).length)} (b : ∀ t,
 ((a4 k a S).jantzenFil _ t).map (eG S _).toLinearMap = aD 1 A t) (n : ℤ) (F) (e : ∀ x, (a4 k a
 S).grMult (stdSeq d) n x ≠ 0 → x ∈ F) : ∑ x∈F,(a4 k a S).grMult (stdSeq d) n x*finrank k (aK k
 x).V=aT 1 A n := by
 let D:=a4 k a S;let l:=stdSeq d;let c:=eG S l
 have r:=nL (k:=k) a;have s:=aR a S l
 have:d8 k (sC D.tL l).specializeZero.V:= .equiv c.symm
 have:d8 k ((sC D.tL l).specializeZero.subrep _ (s n)).V:=inferInstanceAs (d8 k (D.jantzenFil l n))
 rcases vG a (r.quot_closed (M:=(sC D.tL l).specializeZero.subrep _ (s n)) _ _<|
  r.sub_closed _ (s n)<|r.iso_closed (nM a l) ⟨(dP S l).symm⟩)
  with⟨w,-,g⟩
 have u t:finrank k (D.jantzenFil l t)=finrank k (aD 1 A t):=
  (c.finrank_map_eq _).symm.trans (zA (fun M:Submodule k _=>finrank k M) (b t))
 have q:=((D.jantzenFil l (n+1)).comap (D.jantzenFil l n).subtype).finrank_quotient_add_finrank
 rw[(comapSubtypeEquivOfLe (d6 a S l (by omega))).finrank_eq,u (n+1),u n] at q
 exact(sum_subset subset_union_right fun x _ z=>by simp[by_contra (z<|e x ·)]).trans<|
  (dY rfl fun _ _=>zA (· *_) (cR ..)).trans<|
   (g (w∪F) subset_union_left).symm.trans (eq_tsub_of_add_eq q)
private lemma bK {a b c p q r : ℕ} : wt3 a b c=wt3 p q r↔a=p∧b=q∧c=r :=
 ⟨fun h=>by
  simpa[wt3,jOne,jTwo,jThree,zT] using zA (fun d:iX 3→₀ ℕ=>(d g9,d f9,d s9)) h,
  fun⟨rfl,rfl,rfl⟩=>rfl⟩
private lemma g4 (a b c : ℕ) :
 finrank k (aK k (wt3 a b c)).V=((krOfTriple k a b c).map (·.1.1+1)).prod := by
 have f (l:s5 k):finrank k (krRep k l).V=(l.map (·.1.1+1)).prod:=by
  rw[(iB l).finrank_eq,finrank_pi];induction l with
  | nil=>exact Fintype.card_punit
  | cons p s ih=>
   exact(@Fintype.card_prod (Fin (p.1.1+1)) _ _ (iW s)).trans (by simp[ih])
 unfold aK headRepJ;rw[f];congr 2;simp[wt3,jOne,jTwo,jThree,zT]
private lemma k2 (S : hY k 3) (d x : iX 3 →₀ ℕ) :
 let D:=a4 k aB S;let m:=(a3 k (stdSeq d)).jhMult (aK k x)
 (∀ n,D.grMult (stdSeq d) n x≤m)∧(m=1→∀ {t},D.grMult (stdSeq d) t x≠0 →
 ∀ n,D.grMult (stdSeq d) n x=if n=t then 1 else 0) := by
 intro D m;rcases bL aB S (stdSeq d) with⟨a,K,b,c⟩
 have e:=bZ aB S _ (b a aB) (c _ aB) x
 have g {y} (h:D.grMult _ y x≠0):(y-a).toNat∈range K∧a+(y-a).toNat=y:=
  have z:a≤y∧y<a+K:=by_contra fun z=>h (a6 aB S b c (by omega) x)
  ⟨mem_range.mpr (by omega),by omega⟩
 let f (i:ℕ):=D.grMult (stdSeq d) (a+i) x
 have l n:D.grMult (stdSeq d) n x≤m:=if h:D.grMult (stdSeq d) n x=0 then h.symm▸zero_le _
  else by rw[←(g h).2];exact(single_le_sum (f:=f) (fun _ _=>zero_le _) (g h).1).trans e.le
 refine⟨l,fun o {t} p n=>?_⟩;split_ifs with r
 · exact le_antisymm ((l n).trans_eq o) (fK (by rwa[r]))
 exact by_contra fun q=>by
  have k {y} (h:D.grMult (stdSeq d) y x≠0):f (y-a).toNat≠0:=by dsimp only[f];rwa[(g h).2]
  have u:=(add_sum_erase _ f (g p).1).trans (e.trans o);have v:=k p;have w:=k q
  have z:=single_le_sum (f:=f) (fun _ _=>zero_le _) (mem_erase.mpr
   ⟨fun s=>r (by rw[←(g q).2,←(g p).2,s]),(g q).1⟩)
  omega
private lemma vY (S : hY k 3) (d : iX 3 →₀ ℕ) (F : Finset _) (a : wt3 0 0 0 ∈ F) (h : 2 ^ (stdSeq
 d).length < 2 + ∑ e ∈ F, (a3 k (stdSeq d)).jhMult (aK k e) * finrank k (aK k e).V) : ∑ e∈F,(a3 k
 (stdSeq d)).jhMult (aK k e)*finrank k (aK k e).V = 2^(stdSeq d).length∧∀ x∉F,∀ n,(a4 k aB S).grMult
 (stdSeq d) n x=0 := by
 have b e (c:e≠wt3 0 0 0):2≤finrank k (aK k e).V:=by
  rw[show e=wt3 (e g9) (e f9) (e jThree) from zG fun j=>by
   rcases eI aB j with⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩<;>
    simp[wt3,jOne,jTwo,jThree,zT]] at c ⊢
  rw[g4];rcases i:krOfTriple k (e g9) (e f9) (e s9) with _|⟨p,s⟩
  · unfold krOfTriple at i;dsimp at i;rw[Ne,bK] at c;clear* - i c
    dsimp[s9] at i
    split_ifs at i<;>simp only[List.append_eq_nil_iff,List.replicate_eq_nil_iff] at i<;>omega
  have:=p.1.2;simpa using Nat.mul_le_mul (by omega) (List.one_le_prod_of_one_le (by
   simp;omega))
 let M:=a3 k (stdSeq d);obtain⟨G,l,g⟩:=vG aB (nM (k:=k) aB (stdSeq d))
 have f:=g (F∪G) subset_union_right;rw[(aV _).finrank_eq,finrank_pi,
  fZ,←union_sdiff_self_eq_union,sum_union disjoint_sdiff_self_right] at f
 have r {e} (m:e∈G \ F):M.jhMult (aK k e)=0:=by_contra fun z=>by
  have s:=(Nat.le_mul_of_pos_left _ (fK z)).trans<|single_le_sum (f:=fun x
  =>M.jhMult (aK k x)*finrank k (aK k x).V) (fun _ _=>zero_le _) m
  exact h.not_ge<|by
   rw[f,add_comm];exact Nat.add_le_add_left ((b e fun c=>(mem_sdiff.mp m).2 (c▸a)).trans s) _
 rw[eV (s:=G \ F) fun _ m=>by rw[r m,zero_mul],add_zero] at f
 refine⟨f.symm,fun x o n=>Nat.eq_zero_of_le_zero ?_⟩;have q:=(k2 S d x).1 n
 rwa[show M.jhMult _=0 from by_contra fun z=>z (r (mem_sdiff.mpr ⟨l x z,o⟩))] at q
private lemma rK (S : hY k 3) {d} {l : List (iX 3)} (b : stdSeq d = l) {A}
 (i : aN S l.length l l.reverse A) : let D:=a4 k aB S;(∀ n F,(∀ x,D.grMult (stdSeq d) n x≠0→x∈F)→
  ∑ x∈F,D.grMult (stdSeq d) n x*finrank k (aK k x).V=aT 1 A n)∧
  ∀ {x} {p:List (iX 3)} (t:ℤ),stdSeq x=p→∀ f:Hom (a3 k p) (a3 k l),
  jG f.1→aV l (f.1 ((aV p).symm (Pi.single ⟨0,by positivity⟩ 1)))∈aD 1 A t
  → ∃ n≥t,D.grMult (stdSeq d) n x≠0:=by
 subst b;let l:=stdSeq d;let D:=a4 k aB S;have w:=bB aB d
 have m:=aI aB S l (by rw[w];exact gW aB S l)
  (by rw[w];exact aW aB S i)
 refine⟨fO aB S d m,fun {x _} t r f v y=>?_⟩;subst r
 let e:=(dP S l).symm;let c:=eG S l
 let u:Hom (a3 k _) (sC D.tL l).specializeZero:=oR (l6 e) f
 rcases m t▸y with⟨z,B,E⟩;rcases bL aB S l with⟨a,K,-,G⟩
 have:d8 k (sC D.tL l).specializeZero.V:= .equiv c.symm
 by_contra o;push Not at o;have s:=aR aB S l
 let h:=(aV (k:=k) (stdSeq x)).symm (Pi.single ⟨0,by positivity⟩ 1)
 have g (j:ℕ):u.1 h∈D.jantzenFil l (t+j):=by
  induction j with
  | zero=>simpa using c.injective (E.trans (c.apply_symm_apply _).symm)▸B
  | succ j p=>
   refine by_contra fun q=>?_;have n:=(e6 aB x u (s (t+j+1)) (s (t+j)) p).2
    (by rwa[Nat.cast_succ,←kG] at q)
   rw[←cR,o (t+j) (by omega)] at n;omega
 exact(@one_ne_zero k _ _)<|by simpa using zB ((aV _).symm.injective<|
  (v<|(e.1.map_eq_zero_iff.mp<|(mem_bot k).mp<|eq_bot_iff.mp (G _ (by omega))
   (g (a+K-t).toNat)).trans (map_zero f.1).symm).trans (map_zero _).symm) ⟨0,by positivity⟩
private lemma rL (S : hY k 3) (d : iX 3 →₀ ℕ) (n : ℤ) :
 (a4 k aB S).grMult (stdSeq d) n d=if n=0 then 1 else 0 :=
 (k2 S d d).2 ((yangianPBW_laws k 3 aB).2.2.2.2.2.1 d) (by
  have h:=bR aB S (stdSeq d) d 0
  rw[(cJ aB S d).1,←T_zero,nK] at h;simp at h;dsimp[a4];omega) n
private lemma nN (t r : ℤ) :
 (if Even r then if r / 2=t then (1:ℤ) else 0 else 0)=(T (2*t)).coeff r := by
 rw[nK];rcases em (Even r) with⟨m,rfl⟩ | h
 · rw[jW ⟨m,rfl⟩];split_ifs<;>omega
 · rw[jP h,jP fun e=>h ⟨t,by omega⟩]
private lemma fU (S : hY k 3) :
 let D:=yangianDeform (m:=3) aB S;let a:=g9;let b:=f9;let z:=wt3 0 0 0
 let Y:=psVal (S.shift b - S.shift a);let Z:=psVal (S.shift s9 - S.shift b)
 let s:=Finsupp.single;D.qClass (stdSeq (wt3 1 1 0))=s (wt3 1 1 0) 1+s z (T (2*Y)) ∧
 D.qClass [a,b]=s (wt3 1 1 0) 1+s z (T (-2*Y)) ∧
 D.qClass (stdSeq (wt3 0 1 1))=s (wt3 0 1 1) 1+s z (T (2*Z)) ∧
 D.qClass [b,s9]=s (wt3 0 1 1) 1+s z (T (-2*Z)) := by
 intro D W B E _ _ F;have w:=gP
 have f (a b:iX 3) (G:(b:ℤ)=a+1) d (H:stdSeq d=[b,a]) (I:finrank k (aK k d).V=3∧d≠E) :
   let v:ℤ:=2*psVal (S.shift b-S.shift a)
   D.qClass (stdSeq d)=F d 1+F E (T v)∧D.qClass [a,b]=F d 1+F E (T (-v)):=by
  let s:=S.shift b-S.shift a;let M:=aL S 2 0 (by simp) b a
  have J:=rK S H (A:=M) (one_mul M▸ .step [] b a [] [a,b] rfl (by omega) 1 (.refl 2 _ rfl))
  obtain⟨t,K,L⟩:=J.2 0 w.1 _ (aO [] b a G []).1 (by rw[bA _ 0 aB];trivial)
  lift t to ℕ using K;have N:=(yangianPBW_laws k 3 aB).2.2.2.2.2.1 d
  have O:=(k2 S d E).1 t;have P:finrank k (aK k E).V=1:=g4 0 0 0
  rcases vY S d {d,E} (by simp[E]) (by
   rw[r2 I.2,N,I.1,P];erw[H];dsimp[E] at O ⊢;omega) with⟨e',o'⟩
  have u:=(k2 S d E).2 (by
   rw[r2 I.2,N,I.1,P,show(stdSeq d).length=2 by rw[H];rfl] at e';omega) L
  have r:M.det=s* -(2+s)^3:=by
   have p i:aG 2 0 (by omega) i=![0,2,1,3] i:=by fin_cases i<;>rfl
   rw[show M=1+_•_ from rfl,show S.param b-S.param a=1+s by
    simp[DeformSpec.param,s,G];ring,det_succ_row_zero]
   simp[sum_univ_four,det_fin_three,succAbove,aU,p,one_apply];ring
  rcases i2 (S.adj_ne a b G) (u:=-(2+s)^3) (by simp[s,S.const_zero,map_ofNat]) with⟨U,v⟩
  have m:=cM (r▸U) (max (psVal s) t) (r▸v▸le_max_left ..)
  have g (n:ℕ):n*aT 1 M n=if n=t then t else 0:=by
   rw[←J.1 n _ fun x z=>by_contra (z<|o' x · n),r2 I.2,rL,u,I.1,P];split_ifs<;>omega
  obtain rfl:t=psVal s:=by rw[r,v] at m;simpa[g,Nat.lt_succ_iff] using m
  have q:D.qClass (stdSeq d)=F d 1+F E (T (2*psVal s)):=i8 aB S fun x y=>by
    rw[bR];by_cases h:x=d∨x=E
    · rcases h with rfl|rfl
      · simpa[F,rL,I.2.symm,←T_zero] using nN 0 y
      · simpa[F,u,I.2] using nN (psVal s) y
    · push Not at h;simp[F,h.1.symm,h.2.symm,o' x (by simp[h])]
  refine⟨q,?_⟩;have z:=(yangianDeform_duality aB S (stdSeq d)).symm;erw[q] at z
  simpa[F,H,barInv,Finsupp.mapRange_add,Finsupp.mapRange_single,←T_zero] using z
 exact and_assoc.mp ⟨f W B rfl _ w.2.2.2.2.1 ⟨g4 1 1 0,by simp[E,bK]⟩,
  f B s9 rfl _ w.2.2.2.2.2.1 ⟨g4 0 1 1,by simp[E,bK]⟩⟩
private lemma e7 {m} (hm : m ≤ 3) (S : hY k m) (l) (d) (r : ℤ) :
 0≤((a4 k hm S).qClass l d).coeff r:=by rw[bR];split_ifs<;>positivity
private lemma g5 [DecidableEq k] (q : s5 k) (c : k) : k1 (krRep k q) c=(univ.filter fun i:eT q=>(aZ
 q:k) - 2*cI i=c).card ∧ (⨆ d∈univ.image (fun i:eT q=>(aZ q:k) - 2*cI i), fY (krRep k q) d)=⊤ := by
 classical let w {l:s5 k} (i:eT l):k:=(aZ l:k)-2*(cI i:k)
 let K:=krRep k;let H l:=(K l).act (tMode k 0 0 1)-(K l).act (tMode k 1 1 1)
 have f (l:s5 k):∀ i,H l (eC l i)=w i•eC l i:=by
  induction l with
  | nil=>
   intro;let c:=tT k;change c _•(1:k)-c _•1=w _•(1:k)
   simp[c,w,aZ,cI,bD]
  | cons p s o=>
   rintro⟨m,r⟩;let _:=ratAlgOf k k;let v:Fin (p.1.1+1)→k:=Pi.single m 1
   let S:=spinModeEnd k p.1.1 p.2;let R:=sM k k p.1.1 p.2
   have z i j n:R.act (tMode k i j n) v=S i j n v:=zD (cP ..) v
   let u:=eC s r;let d i:=S i i 1 v;let b i:=(K s).act (tMode k i i 1) u
   have t i:((K (p::s)).act (tMode k i i 1) (v⊗ₜu):_⊗[k](K s).V)=d i⊗ₜu+v⊗ₜb i:=
    (bW R (K s) i i 1 v u).trans<|by
     fin_cases i<;>(
      simp only[sum_univ_two,r3,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
       show ∀ a b,tMode k a b 0=if a=b then 1 else 0 from fun _ _=>rfl,apply_ite,z,S,
       gN,zero_eta,mk_one,↓reduceIte,jP (by omega:(0:Fin 2)≠1),
       jP (by omega:(1:Fin 2)≠0),LinearMap.zero_apply,map_one,map_zero]
      erw[rP,q0];simp only[add_zero,zero_add];exact add_comm ..)
   refine(jH (· - ·) (t 0) (t 1)).trans ?_;change _=_•(v⊗ₜ[k]u)
   erw[add_sub_add_comm,←sub_tmul,←tmul_sub,show d 0-d 1=((p.1.1:k)-2*(m.1:k))•v by
     ext;simp[d,S,v,spinModeEnd,coeff_one_mul,bU,invShiftSeries,
      cO,Nat.cast_sub (Nat.le_of_lt_succ m.2),zI];split_ifs<;>ring,
     show b 0-b 1=w r•u from o r,←lX,lY,←add_smul]
   exact zA (·•v⊗ₜ[k]u) (by simp only[w,aZ,cI,Nat.cast_add];ring)
 let e:=iB q;have p x:x=∑ i,e x i•eC q i:=e.injective<|by
  ext;simp[e,eD,zI]
 have m x d:x∈fY (K q) d↔ ∀ i,w i≠d→e x i=0:=by
  change H q x-d•x=0↔_;conv_lhs=>rw[p x]
  simp[map_sum,smul_sum,←e.map_eq_zero_iff,funext_iff,f,e,eD,
   zI,mul_comm d,sub_eq_zero,or_iff_not_imp_left]
 let E:fY (K q) c≃ₗ[k]({i // w i=c}→k):=⟨⟨⟨fun x i=>e x.1 i.1,
  fun _ _=>by ext;simp⟩,fun _ _=>by ext;simp⟩,fun f=>
  ⟨e.symm fun i=>if h:w i=c then f ⟨i,h⟩ else 0,
  (m _ c).mpr fun _ h=>by simp[e,h]⟩,fun x=>zH<|e.injective<|funext fun i=>
   by simpa[e,dite_eq_right_iff] using fun h=>((m _ c).mp x.2 i h).symm,
  fun _=>funext fun i=>by simp[e,i.2]⟩
 refine⟨E.finrank_eq.trans (by simp[Fintype.card_subtype,w]),eq_top_iff.mpr fun x _=>
  p x▸sum_mem fun i _=>smul_mem _ _<|le_biSup (fY (K q))
   (mem_image_of_mem w (lM i))<|(m _ _).mpr fun _ h=>by
    simp[e,eD,mt (zA w) h]⟩
/-- Minimal resonant uniform-order datum `(0, X, 0)` on `J_3`. -/
noncomputable def resonantSpec3 (k : Type u) [Field k] [CharZero k] : DeformSpec k 3 :=
 mkSpec3 0 X 0 (map_zero _) constantCoeff_X (map_zero _) ((sub_zero (X : k⟦X⟧)).symm ▸ X_ne_zero)
  ((zero_sub (X : k⟦X⟧)).symm ▸ neg_ne_zero.mpr X_ne_zero)
/-- Non-uniform datum `(0, X, X + X^2)` on `J_3`. -/
noncomputable def nonuniformSpec3 (k : Type u) [Field k] [CharZero k] : DeformSpec k 3 :=
 mkSpec3 0 X (X + X ^ 2) (map_zero _) constantCoeff_X ((map_add ..).trans ((congrArg₂ (· + ·)
  constantCoeff_X ((map_pow _ _ 2).trans ((congrArg (· ^ 2) constantCoeff_X).trans
   (zero_pow two_ne_zero)))).trans (add_zero 0)))
  ((sub_zero (X : k⟦X⟧)).symm ▸ X_ne_zero)
  ((add_sub_cancel_left (X : k⟦X⟧) _).symm ▸ pow_ne_zero 2 X_ne_zero)
private lemma qR' (m : ℕ) (_ : 0 < m) (r : Fin (m + 1)) :
 (if r.1 = 0 then (2 : k⟦X⟧) * X ^ m else if r.1 = m then 0 else X ^ (m + r.1)) - X ^ m ≠ 0 := by
 split_ifs with h<;>intro e;· exact pow_ne_zero m mO (by linear_combination e)
 · simp[X_ne_zero] at e
 · simpa[coeff_X_pow,h] using zA (coeff (R:=k) m) (sub_eq_zero.mp e).symm
/-- Spectral-shift axioms for `remark327Spec`. -/
theorem remark327Spec_laws (k : Type u) [Field k] [CharZero k] (m : ℕ) (hm : 0 < m)
 (r : Fin (m + 1)) :
 let a₃ : k⟦X⟧ := if r.1 = 0 then 2 * X ^ m else if r.1 = m then 0 else X ^ (m + r.1)
 constantCoeff (X ^ m : k⟦X⟧) = 0 ∧ constantCoeff a₃ = 0 ∧ (X ^ m : k⟦X⟧) - 0 ≠ 0 ∧
  a₃ - X ^ m ≠ 0 := ⟨rH m hm, qF m hm r, qE m, qR' m hm r⟩
/-- Rank-3 deformation family `(0, X^m, X^{m + 1})` for Remark 3.27. -/
noncomputable def remark327Spec (k : Type u) [Field k] [CharZero k] (m : ℕ) (hm : 0 < m)
 (r : Fin (m + 1)) : DeformSpec k 3 :=
 let h := remark327Spec_laws k m hm r; mkSpec3 0 _ _ (map_zero _) h.1 h.2.1 h.2.2.1 h.2.2.2
private lemma l8 {c : k} (h : c ≠ 0) : C (-c)*X - C c*X≠0:=fun e=>
 h (by have q:=zA (coeff (R:=k) 1) e;simp at q;linear_combination -q / 2)
/-- Spectral-shift axioms for `wallSpec3`. -/
theorem wallSpec3_laws (k : Type u) [Field k] [CharZero k] {c₁ : k} (hc₁ : c₁ ≠ 0) :
 constantCoeff (C c₁ * X) = 0 ∧ constantCoeff (C (-c₁) * X) = 0 ∧ C c₁ * X - 0 ≠ 0 ∧
  C (-c₁) * X - C c₁ * X ≠ 0 :=
 ⟨nJ c₁,nJ _,qG hc₁,l8 hc₁⟩
/-- Higher resonance wall datum `(0, c_1 X, -c_1 X)`. -/
noncomputable def wallSpec3 (k : Type u) [Field k] [CharZero k] (c₁ : k) (hc₁ : c₁ ≠ 0) :
 DeformSpec k 3 :=
 let h := wallSpec3_laws k hc₁; mkSpec3 0 _ _ (map_zero _) h.1 h.2.1 h.2.2.1 h.2.2.2
omit [CharZero k] in
private lemma f8 {r} {P : aP k r} (a : IsUnit P) {A B : aP k⟦X⟧ r}
 (h : A * P.map C = P.map C * B) (n : ℤ) : aD 1 A n=(aD 1 B n).map P.mulVecLin := by
 rcases a with⟨u,rfl⟩;have m {L R:aP k⟦X⟧ r} (Q:aP k r) (e:R*Q.map C=Q.map C*L) :
   (aD 1 L n).map Q.mulVecLin≤aD 1 R n:=by
  rintro _ ⟨v,d,rfl⟩;rcases le_or_gt n 0 with b | b;swap
  · lift n to ℕ using(by omega);rcases(aX ..).mp d with⟨g,rfl,f⟩
    refine(aX ..).mpr ⟨Q.map C*ᵥg,by ext;simp[aY,mulVec,dotProduct],fun _=>?_⟩
    rw[zS,e,←zS,mulVec,dotProduct];exact dvd_sum fun j _=>(f j).mul_left _
  · rw[bA R n b];trivial
 have c (U V:aP k r) (e:U*V=1):U.map C*V.map C=(1:aP _ r):=by
  simp[←dW,e,Matrix.map_one _ (map_zero _) (map_one _)]
 refine le_antisymm (fun v d=>⟨u.inv*ᵥv,m u.inv ?_ ⟨v,d,rfl⟩,by simp⟩)
  (m u.1 h);rw[←one_mul B,←c _ _ u.inv_val,aJ,aJ,←aJ (u.1.map C),←h,aJ A,c _ _ u.val_inv,mul_one]
omit [CharZero k] in
private lemma f3 {a b} (L : aP k⟦X⟧ a) (R : aP k⟦X⟧ b) (n : ℤ) :
 aT 1 ((fromBlocks L 0 0 R).reindex mY mY) n = aT 1 L n+aT 1 R n := by
 let e:=mY (m:=a) (n:=b);let B:=(fromBlocks L 0 0 R).reindex e e
 have f m:finrank k (aD 1 B m)=finrank k (aD 1 L m)+finrank k (aD 1 R m):=if d:m≤0 then by
   rw[bA B m d,bA L m d,bA R m d];simp[finrank_top]
  else by
  lift m to ℕ using(by omega);rw[←finrank_prod];let p {s} (M:aP k⟦X⟧ s):=aX M m
  have u g c:(B*ᵥg) (e c)=Sum.elim (L*ᵥ(g∘e∘ .inl)) (R*ᵥ(g∘e∘ .inr)) c:=by
   cases c<;>simp[B,mulVec,dotProduct,←e.sum_comp]
  exact(LinearEquiv.ofBijective (f:=⟨⟨fun q:aD 1 L m × aD 1 R m=>(⟨Sum.elim q.1.1 q.2.1∘ e.symm,by
    rcases(p L _).mp q.1.2 with⟨x,c,v⟩;rcases(p R _).mp q.2.2 with⟨y,l,w⟩
    exact(p B _).mpr ⟨Sum.elim x y∘e.symm,by
     rw[←c,←l];ext z;dsimp[aY];cases e.symm z<;>rfl,fun z=>by
      obtain⟨_|_,rfl⟩:=e.surjective z<;>simp[u,comp_def,v,w]⟩⟩:aD 1 B m),
   fun _ _=>by ext z;dsimp;cases e.symm z<;>rfl⟩,
   fun _ _=>by ext z;dsimp;cases e.symm z<;>rfl⟩)
   ⟨fun _ _ h=>by
    have c:=zB (zA Subtype.val h)
    ext i<;>[simpa using c (e (.inl i));simpa using c (e (.inr i))],fun⟨_,o⟩=>by
    rcases(p B _).mp o with⟨g,rfl,t⟩;exact⟨(⟨_,(p L _).mpr ⟨g∘e∘ .inl,rfl,
     fun i=>by simpa[u] using t (e (.inl i))⟩⟩,⟨_,(p R _).mpr ⟨g∘e∘ .inr,rfl,
     fun i=>by simpa[u] using t (e (.inr i))⟩⟩),
     by ext z;dsimp[aY];obtain⟨_|_,rfl⟩:=e.surjective z<;>simp⟩⟩).finrank_eq.symm
 rw[aT,f,f,←tsub_add_tsub_comm (finrank_mono (dX 1 L (by omega)))
  (finrank_mono (dX 1 R (by omega)))];rfl
private abbrev bS {R : Type*} [Zero R] {m n} (M : aP R m) (N : aP R n) :=
 (fromBlocks M 0 0 N).reindex mY mY
private abbrev rM {R : Type*} [CommRing R] (x : R) (B : aP R 3) (N : aP R 2) :
 aP R 16:=bS (x•(1:aP R 5)) (bS B (bS B (bS B N)))
private abbrev k9 : Fin 3→aP ℤ 3:= ![!![1,0,0;0,1,0;0,1,-1],
 !![1,0,0;1,-1,1;0,0,1],!![-1,1,0;0,1,0;0,0,1]]
private abbrev tD:=ℤ × ℤ × ℤ × ℤ
private abbrev tE (m : ℕ) : tD:=(m/8%2,m/4%2,m/2%2,m%2)
private def m0 (p : Fin 3) (q : tD):=let (x,y,z,v):=q;![(y,x,z,v),(x,z,y,v),(x,y,v,z)] p
private def tF (t : tD) (r : ℕ) :=
 if r=0 then t.2.2.2 - t.2.2.1 else if r=1 then t.2.2.1 - t.2.1 else t.2.1 - t.1
private def tG (t : tD) (j : Fin 16) : ℤ :=
 let p:=t.1+t.2.1+t.2.2.1+t.2.2.2;let d:=j.1;let f a b:=if p=a then tF t (d - b) else 0
 if d<5 then if p=d then 1 else 0 else if d<8 then f 1 5 else if d<11 then f 2 8 else if d<14 then
  -f 3 11 else if d=14 then (t.2.1 - t.1)*(t.2.2.2 - t.2.2.1) else (t.2.2.1 - t.1)*(t.2.2.2 - t.2.1)
private def hP : aP ℤ 16:=fun i=>tG (tE i.1)
private lemma wS (p : Fin 3) (i : Fin 16) : tE (aG 4 p.1 (by omega) i).1=m0 p (tE i.1) := by
 revert i;fin_cases p<;>exact zB (List.ofFn_inj.mp rfl)
private lemma n3 : IsUnit (hP.map (hO k)):=(jJ _).mpr<|
 Ne.isUnit fun z=>by
  let E:=!![(2:ℤ),-1,0;-1,2,-1;0,-1,2];let R:=bS (diagonal ![1,4,6,4,1])
   (bS E<|bS (2•E)<|bS E !![4,2;2,4])
  have h1:(let C:=(List.finRange 16).map fun a=>(List.finRange 16).map (hP · a)
   C.map fun u=>C.map fun v=>(u.zipWith (· * ·) v).sum)=
   (List.finRange 16).map fun a=>(List.finRange 16).map (R a):=rfl
  have e:(hP)ᵀ*hP=R:=zF fun i j=>by
   have q:=zA (fun L:List (List ℤ)=>(L.getD i.1 []).getD j.1 0) h1
   simp only[zV,nW,r5,List.length_finRange,List.getElem_finRange,i.2,j.2,mZ,zN,Fin.cast_mk] at q
   rw[mul_apply,Fin.sum_univ_def,←q,List.zipWith_map_left,List.zipWith_map_right];rfl
  have d:=zA (hO k ·.det) e
  rw[mU,det_transpose,map_mul,mP,mapMatrix_apply,z,zero_mul] at d
  simp[R,E,det_fin_three,det_fin_two,prod_univ_five] at d
private lemma wT (p : Fin 3) (i j : Fin 16) : hP (aG 4 p.1 (by omega) i) j =
 ∑ r,hP i r*rM 1 (k9 p) (oQ p) r j := by
 have s:=wS p i;rcases e:tE i.1 with⟨x,y,z,v⟩;let t:=(x,y,z,v);let u:=m0 p t
 have B {m n} (L:aP ℤ m) (N:aP ℤ n) (f:_→ℤ) :
   (∀ c,∑ r,f r*bS L N r (mY (.inl c))=∑ r,f (castAdd n r)*L r c)∧
   ∀ c,∑ r,f r*bS L N r (mY (.inr c))=∑ r,f (natAdd m r)*N r c:=by
  simp[←finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
 have P:u.1+u.2.1+u.2.2.1+u.2.2.2=x+y+z+v:=by fin_cases p<;>dsimp[u,m0,t]<;>omega
 have R c:tF u c.1=∑ r,tF t r.1*k9 p r c:=by
  fin_cases p<;>fin_cases c<;>simp[tF,u,m0,t,sum_univ_three]
 dsimp only[hP,rM];rw[one_smul,s,e];dsimp only[u,t] at P R
 let E {a n}:=(@finSumFinEquiv a n).surjective;let m:=3+(3+(3+2))
 change _=∑ r:Fin (5+m),_;rcases @E 5 m j with⟨c|j,rfl⟩;· rw[(B ..).1];simp[one_apply,tG,c.2,P]
 rw[(B ..).2];rcases E j with⟨c|j,rfl⟩<;>[skip;(rw[(B ..).2];rcases E j with⟨c|j,rfl⟩<;>
  [skip;(rw[(B ..).2];rcases E j with⟨c|c,rfl⟩<;>[skip;(rw[(B ..).2];fin_cases p<;>
   fin_cases c<;>(simp only[oQ,sum_univ_two];dsimp[tG,m0,finSumFinEquiv];ring))])])]
 all_goals rw[(B ..).1];have R':=R c;fin_cases c
 all_goals simp only[sum_univ_three] at R' ⊢;dsimp[tG,finSumFinEquiv] at R' ⊢;rw[P]
 all_goals split_ifs<;>simp only[R',zero_mul,neg_zero,add_zero,neg_mul,neg_add]
private lemma wU {a b : k⟦X⟧} (o : a ≠ 0) (q : b ≠ 0) (z : b5 a = 0 ∧ b5 b = 0) :
 let f {n} (M:aP k⟦X⟧ n):=M.det≠0∧psVal M.det=2*(psVal a+psVal b);let C:=k0 k9 a b
 let c:=(1+a)*(2+a);k0 oQ a b=pK a b∧f (pK a b)∧f C ∧
 (∀ i,a^2∣(C *ᵥ ![1+a,a,0]) i)∧∀ i,b^2∣(C *ᵥ ![0,c*b,c*(1+b) - b]) i := by
 intro _ C c
 let P:=!![-b-(1+b)^2,-(1+b)^2;(1+b)*(2+b),2+b];let Q:=!![-a,(1+a)^2;-a*(1+a),1-a-a^2]
 let f:=lF (k:=k) oQ;have h:f 2 (1+b)*f 1 (1+b)=P∧f 1 (1+a)*f 2 (1+a)=Q∧
   P*f 0 (2+a+b)*Q=pK a b:=by
  refine⟨?_,?_,?_⟩<;>refine ext fun i j=>by dsimp only[pK,P,Q];fin_cases i<;>
   fin_cases j<;>simp[f,lF,oQ,mul_apply,vecMul,dotProduct,sum_univ_two]<;>ring
 have p:=pow_ne_zero 2 o;have r:=pow_ne_zero 2 q;let s:=a+b;let w:=(2+a)*(2+b)
 let g:=lF (k:=k) k9;have G p d:lF k9 p d=g p d:=rfl
 have V {n} {M:aP k⟦X⟧ n} u (e:M.det=a^2*b^2*u) (F:b5 u≠0) :
   M.det≠0∧psVal M.det=2*(psVal a+psVal b):=
  let x:=i2 (mN p r) F
  ⟨e▸x.1,by rw[e,x.2,eK p r,sq,sq,eK o o,eK q q];omega⟩
 have E p d v:g p d*ᵥv=fun i=>v i+d*∑ j,(k9 p i j:k⟦X⟧)*v j:=
  funext fun _=>by dsimp[g];rw[lF,add_mulVec,one_mulVec,smul_mulVec];simp[mulVec,dotProduct]
 exact⟨by rw[k0,h.1,aJ,h.2.1,h.2.2],V (-(w^2*(1+s)*(3+s)))
  (by simp[pK,s,w,det_fin_two];ring) (by simp[s,w,z,map_ofNat]),V (-(1+s)*(3+s)^2*w^4) (by
   simp only[C,k0,G,mU,show ∀ p d,(g p d).det=(1-d)*(1+d)^2 from fun p _=>
    by fin_cases p<;>simp[g,det_fin_three,lF]<;>ring,s,w];ring) (by simp[s,w,z,map_ofNat]),
  fun i=>by simp only[C,k0,G,←zS,show g 1 (1+a)*ᵥ(g 2 (1+a)*ᵥ ![1+a,a,0])=
    a^2•![0,-(2+a),0] from funext fun x=>by fin_cases x<;>simp[E,sum_univ_three];ring,
   mX,bJ,a9,dvd_mul_right],fun i=>by
   simp only[C,k0,G,←zS,show g 0 (2+a+b)*ᵥ(g 1 (1+a)*ᵥ(g 2 (1+a)*ᵥ
    ![0,c*b,c*(1+b)-b]))=(c^2*(3+a+b))•![b,1+b,0]+b^2•![0,0,-a*(2+a)^2] from funext fun x=>
    by fin_cases x<;>simp[c,E,sum_univ_three]<;>ring,mulVec_add,mX,
    show g 2 (1+b)*ᵥ(g 1 (1+b)*ᵥ ![b,1+b,0])=b^2•![-(2+b),0,0] from funext fun x=>
    by fin_cases x<;>simp[E,sum_univ_three];ring,bN,bJ,a9]
   exact dvd_add ((dvd_mul_right ..).mul_left _) (dvd_mul_right ..)⟩
/-- Universal deformed class `[M(1, 2, 1)]_t` for every `S : DeformSpec k 3`. -/
theorem qClass_m121_universal (S : DeformSpec k 3) :
 let D := yangianDeform (m := 3) le_rfl S
 let j1 := jOne (le_add_left 1 2); let j2 := jTwo (le_succ 2)
 let v₁ := psVal (S.shift j2 - S.shift j1); let v₂ := psVal (S.shift jThree - S.shift j2)
 let em := m121MinExp S
 D.qClass (stdSeq (wt3 1 2 1)) = Finsupp.single (wt3 1 2 1) 1 +
  Finsupp.single (wt3 0 1 1) (T (4 * v₁)) + Finsupp.single (wt3 1 1 0) (T (4 * v₂)) +
  Finsupp.single (wt3 0 0 0) (T (2 * em) + T (2 * (2 * (v₁ + v₂) - em : ℕ))) := by
 intro D I Y H V O;let U:=wt3 1 2 1;let d1:=wt3 0 1 1;let d2:=wt3 1 1 0
 let dz:=wt3 0 0 0;let a:=S.shift Y-S.shift I;let j3:=s9
 let b:=S.shift j3-S.shift Y;let Z:=hO k⟦X⟧
 have z0:b5 a=0∧b5 b=0:=by simp[a,b,S.const_zero]
 let ik:=hO k;have j:(I:ℤ)=1∧(Y:ℤ)=2∧(j3:ℤ)=3:=⟨rfl,rfl,rfl⟩
 have w:=gP;have st:stdSeq U=[j3,Y,Y,I]:=w.2.2.2.2.2.2.2.2.2.1
 have lt:(I:ℤ)<Y∧(Y:ℤ)<j3∧(I:ℤ)<j3:=by simp[j]
 let R (p:Fin 3):=aL S 4 p.1 (by omega)
 let A:=R 2 j3 Y*R 1 j3 Y*R 0 j3 I*R 1 Y I*R 2 Y I
 have df:=rK S st (A:=A) (.step [j3,Y] _ _ [] _ rfl lt.1 _ (.step [j3] _ _ [Y] _ rfl
  lt.1 _ (.step [] _ _ [Y,Y] _ rfl lt.2.2 _ (.step [I] _ _ [Y] _ rfl lt.2.1 _
  (one_mul (R 2 j3 Y)▸ .step [I,Y] _ _ [] _ rfl lt.2.1 1 (.refl 4 _ rfl))))))
 let J:=(hP.map ik).map (C (R:=k));let C3:=k0 k9 a b;let B2:=k0 oQ a b
 let o:=(2+b)^2*(3+a+b)*(2+a)^2;let G:=rM o C3 B2
 have t:A*J=J*G:=by
  let Q p:=rM (1:ℤ) (k9 p) (oQ p)
  have r p x y d (e:t8 S x-t8 S y=d) M:R p x y*(J*M)=J*(lF Q p d*M):=by
   rw[←aJ,show R p x y=1+_•_ from rfl,e,kH,one_mul,smul_mul_assoc,
    show aU k⟦X⟧ 4 p.1 _*J=J*(Q p).map Z from ext fun i j=>by
     simpa[aU,J,ik,Z,Q,mul_apply] using zA Z (wT p i j),
    lF,←aJ J,kI,mul_one,mul_smul_comm]
  have F {m n} (d:k⟦X⟧) (L:aP _ m) (N:aP _ n):1+d•(bS L N).map Z=bS
   (1+d•L.map Z) (1+d•N.map Z):=ext fun i j=>by
   obtain⟨_|_,rfl⟩:=finSumFinEquiv.surjective i<;>
    obtain⟨_|_,rfl⟩:=finSumFinEquiv.surjective j<;>simp[one_apply,Fin.ext_iff]<;>omega
  have H {m n} (L P:aP k⟦X⟧ m) (N W:aP _ n):bS L N*bS P W=
   bS (L*P) (N*W):=by simp[fromBlocks_multiply]
  have O (d:k⟦X⟧):1+d•(1:aP ℤ 5).map Z=(1+d)•1:=by ext i j;by_cases h:i=j<;>simp[Z,one_apply,h]
  rw[show A*J=A*(J*1) by rw[mul_one]];simp only[A,aJ,
   r _ Y I (1+a) (by simp[DeformSpec.param,a,j];ring),
   r _ j3 Y (1+b) (by simp[DeformSpec.param,b,j,map_ofNat];ring),
   r _ j3 I (2+a+b) (by simp[DeformSpec.param,a,b,j,map_ofNat];ring)];congr 1
  simp only[mul_one,←aJ,Q,rM,one_smul,G,C3,B2,k0]
  dsimp only[Z] at F O;simp only[lF,show ∀ d L N,(1:aP k⟦X⟧ 16)+d•(bS L N).map _=_
   from @F 5 (3+(3+(3+2))),F,O,H,smul_mul_smul_comm,one_mul];congr 2;dsimp only[o];ring
 have ha:a≠0:=S.adj_ne I Y rfl;have hb:b≠0:=S.adj_ne Y j3 rfl
 have x f:(X:k⟦X⟧)^psVal f∣f:=(bF _).mpr (.inr aB)
 have B f:(X:k⟦X⟧)^(2*psVal f)∣f^2:=(pow_mul' (X:k⟦X⟧) 2 _).symm▸pow_dvd_pow_of_dvd (x f) 2
 rcases wU ha hb z0 with⟨p1,⟨E',F⟩,⟨K,v⟩,b1,b2⟩
 let e (n:ℤ):=(if n=O then 1 else 0)+if n=((2*(H+V) - O:ℕ):ℤ) then 1 else 0
 have g (n:ℤ):aT 1 A n=5*(if n=0 then 1 else 0)+3*aT 1 C3 n+e n:=by
  have g2:aT 1 B2 n=e n:=by
   classical
   let p:=a*b;let s:=a+b;let w:=(2+a)*(2+b);let M:=pK a b
   have G:O=if s=0 then H+V else min (H+V) (psVal s):=rfl
   have u:X^O∣p:=(pow_dvd_pow (X:k⟦X⟧) (show O≤H+V by rw[G];split_ifs<;>omega)).trans
    (pow_add (X:k⟦X⟧) _ _▸mul_dvd_mul (x a) (x b))
   have v:X^O∣s:=(bF _).mpr<|by
    rw[G];split_ifs with h;exacts[.inl h,.inr (min_le_right ..)]
   have f:∃ i j,M i j≠0∧psVal (M i j)=O:=if h:s=0∨H+V≤psVal s then
    let⟨l,r⟩:=i2 (mN ha hb) (u:=w*(2+s)) (by simp[w,s,z0,map_ofNat])
    ⟨1,0,l,by change psVal (p*(w*(2+s)))=_;rw[r,eK ha hb,G];rcases h with h|h<;>
     simp[h,H,V,a,b,j3]⟩
   else by
    push Not at h;rcases cV h.1 with⟨u,K⟩
    rcases(pow_dvd_pow _ h.2).trans (eK ha hb▸x p) with⟨q,J⟩
    let N:=psVal s;have z:=i2 (pow_ne_zero N mO) (u:=w*(X*q-(u:k⟦X⟧)*(2+s))) (by
     simp[w,s,z0,map_ofNat,(isUnit_iff_constantCoeff.mp u.isUnit).ne_zero])
    rw[pow_succ] at J;rw[show X^N*_=M 1 1 by
     change X^(psVal s)*_=w*(p-s*(2+s));linear_combination w*(2+s)*K-w*J,cB] at z
    exact⟨1,1,z.1,by rw[z.2,G,jP h.1,min_eq_right h.2.le]⟩
   rw[show B2=_ from p1,(pP E' (fun i j=>by
    fin_cases i<;>fin_cases j;exacts[u.mul_right _,(dvd_add (v.mul_right _)
     (u.mul_right _)).mul_left _,u.mul_right _,(dvd_sub u (v.mul_right _)).mul_left _]) f).2 n,
    F]
  have g0:=iU (M:=o•(1:aP k⟦X⟧ 5)) (Z:=1) (W:=o•1) (e:=0)
   (by simp[Matrix.map_one _ (map_zero _) (map_one _)])
   (by rw[show(o•(1:aP k⟦X⟧ 5)).map b5=b5 o•1 by
    ext i j;by_cases h:i=j<;>simp[one_apply,h],det_smul,det_one];simp[o,z0,map_ofNat]) (by simp) n
  have f m:finrank k (aD 1 A m)=finrank k (aD 1 G m):=by
   rw[f8 n3 t m];exact(equivMapOfInjective _ (jI n3) _).symm.finrank_eq
  let p5:=bS C3 B2;let p8:=bS C3 p5;let d {x y}:=f3 (k:=k) (a:=x) (b:=y)
  rw[aT,f,f];change aT 1 G n=_;rw[d (o•(1:aP k⟦X⟧ 5)) (bS C3 p8),d C3 p8,d C3 p5,
   d C3 B2,g0,g2];by_cases h:n=0<;>simp[h,@eq_comm ℤ 0]<;>omega
 let e' (r:Fin 3):=mY (m:=5) (.inr<|mY (n:=8) (.inl r))
 have f {w} {d:ℕ} (B:∀ i,X^d∣(C3*ᵥw) i) (q:k) {v}
   (e:q•(fun i=>∑ r,(hP i (e' r):k)*b5 (w r))=v):v∈aD 1 A d:=by
  subst e;let g:_→k⟦X⟧:=∑ r,Pi.single (e' r) (w r)
  have u (M:aP _ 16) i:(M*ᵥg) i=∑ r,M i (e' r)*w r:=by simp[g,mulVec,dotProduct_sum]
  refine smul_mem _ q<|(aX ..).mpr ⟨J*ᵥg,by ext;simp[aY,u,J,ik],fun _=>?_⟩
  rw[zS,t,←zS,mulVec,dotProduct];refine dvd_sum fun j _=>(?_:X^d∣_).mul_left _;rw[u]
  obtain⟨_|j,rfl⟩:=(@finSumFinEquiv 5 11).surjective j;· simp[G,e']
  obtain⟨j|_,rfl⟩:=(@finSumFinEquiv 3 8).surjective j
  · simpa[G,e',mulVec,dotProduct] using B j
  · simp[G,e']
 have s1:=aO (k:=k) [j3,Y] Y I rfl [];have s2:=aO (k:=k) [] j3 Y rfl
 have C a (b q:Fin 16) (h:List.ofFn (hP · a)= .ofFn (Pi.single b 1-Pi.single q 1)) :
   (fun i=>(hP i a:k))=Pi.single b 1-Pi.single q 1:=funext fun i=>by
  rw[zB (List.ofFn_inj.mp h) i];simp only[bQ,zI];split_ifs<;>simp
 obtain⟨W,Q,B'⟩:=df.2 (2*H:ℕ) w.2.2.2.2.2.1 _ s1.1<|f (fun i=>(B a).trans (b1 i)) 1<|(funext
  fun i=>by simp[sum_univ_three,z0.1]).trans<|(C (e' 0) 1 2 rfl).trans s1.2.symm
 obtain⟨n2,R,E⟩:=df.2 (2*V:ℕ) w.2.2.2.2.1 _ (s2 [Y,I]).1<|f (fun i=>(B b).trans (b2 i)) 2⁻¹ <|
  (funext fun i=>by simp[sum_univ_three,z0,map_ofNat,mul_comm _ (2:k)]).trans<|
   (C (e' 2) 4 8 rfl).trans (s2 [Y,I]).2.symm
 obtain⟨_,-,G⟩:=df.2 0 w.1 (oR (aH [j3,Y] Y I rfl []) (aH [] j3 Y rfl [])) (s1.1.comp (s2 []).1)
  (by rw[bA _ 0 aB];trivial)
 have h:let f x:=finrank k (aK k x).V;f U=8∧f d1=3∧f d2=3∧f dz=1:=
  ⟨g4 1 2 1,g4 0 1 1,g4 1 1 0,g4 0 0 0⟩
 let F:Finset _:={U,d1,d2,dz};let M x:=(a3 k (stdSeq U)).jhMult (aK (m:=3) k x)
 have p {x t} (h:D.grMult (stdSeq U) t x≠0):0<M x:=fK fun z=>h<|by
  simpa[M,z] using(k2 S U x).1 t
 have s (f:_→ℕ):∑ q∈F,f q=f U+(f d1+(f d2+f dz)):=by simp[F,U,d1,d2,dz,bK]
 have q:M U=1∧0<M d1∧0<M d2∧0<M dz:=⟨(yangianPBW_laws k 3 aB).2.2.2.2.2.1 U,p B',p E,p G⟩
 dsimp only[M] at q;have l:_=4:=zA List.length st
 rcases vY S U F (by simp[F,dz]) (by rw[s,l];simp only[h];omega) with⟨N,P⟩
 have m:M d1=1∧M d2=1∧M dz=2:=by rw[s,l] at N;simp only[h] at N;dsimp only[M];omega
 have c:=(k2 S U d1).2 m.1 B';have J:=(k2 S U d2).2 m.2.1 E
 have z n:aT 1 C3 n=(if n=0 then 1 else 0)+(if n=W then 1 else 0)+
   (if n=n2 then 1 else 0)∧D.grMult (stdSeq U) n dz=e n:=by
  have f:=(df.1 n F fun x z=>by_contra (z<|P x · n)).trans (g n)
  have r:=((k2 S U dz).1 n).trans_eq m.2.2;have:e n≤2:=by dsimp[e];split_ifs<;>omega
  simp only[s,rL,c,J,h] at f;dsimp only[D,a4,ConsistentGCDeformation.grMult,stdSeq] at f r ⊢;omega
 lift W to ℕ using(by omega);lift n2 to ℕ using(by omega)
 have t:=cM (T:=C3) K _ (v.trans_le<|le_max_left _ (max W n2))
 rw[show psVal C3.det=2*(H+V) from v] at t
 simp only[show ∀ d:ℕ,aT 1 C3 d=_ from fun d=>(z d).1,Nat.cast_eq_zero,
  Nat.cast_inj,kI,mul_ite,mul_one,mul_zero,dV,lU,mem_range] at t
 obtain⟨rfl,rfl⟩:W=2*H∧n2=2*V:=by
  norm_cast at Q R;split_ifs at t<;>omega
 refine i8 aB S fun x r=>?_;rw[bR];by_cases L:x∈F
 · rcases by simpa[F] using L with rfl|rfl|rfl|rfl<;>
    simp only[r1,zJ,U,d1,d2,dz,bK]
   · simpa[rL,←T_zero] using nN 0 r
   · rw[c (r/2)];simpa[←mul_assoc] using nN (2*H) r
   · rw[J (r/2)];simpa[←mul_assoc] using nN (2*V) r
   · have q:=jH (· + ·) (nN O r) (nN (2*(H+V)-O:ℕ) r)
     rw[(z (r/2)).2];dsimp only[e];by_cases h:Even r<;>simpa[h] using q
 · rcases by simpa[F,U,d1,d2,dz] using L with⟨p,q,u,y⟩
   rw[P x L];simp[Ne.symm p,Ne.symm q,Ne.symm u,Ne.symm y]
/-- Negative solution of Remark 3.27 across all `m >= 1`. -/
theorem remark_3_27_negative (m : ℕ) (hm : 0 < m) :
 let D := fun r : Fin (m + 1) => yangianDeform (m := 3) le_rfl (remark327Spec k m hm r)
 (∀ r, (D r).IsNormal ∧ DualityConjecture (D r) ∧
  (D r).alpha (jOne (le_add_left 1 2)) (jTwo (le_succ 2)) = m ∧
  (D r).alpha (jTwo (le_succ 2)) jThree = m ∧
  (D r).alpha (jOne (le_add_left 1 2)) jThree = 0 ∧
  (D r).klPoly (wt3 1 2 1) (wt3 0 0 0) = T (2 * (m + r.1 : ℕ)) + T (2 * (3 * m - r.1 : ℕ))) ∧
 Injective fun r => (D r).klPoly (wt3 1 2 1) (wt3 0 0 0) := by
 intro D;have x n:(X:k⟦X⟧)^n≠0:=pow_ne_zero n mO;have j:(g9:ℤ)=1∧(f9:ℤ)=2∧(s9:ℤ)=3:=⟨rfl,rfl,rfl⟩
 let p r:=(D r).klPoly (wt3 1 2 1) (wt3 0 0 0)
 refine(and_iff_left_of_imp fun B a b e=>kF<|by
  have f u y (q:p u=p y):u.1≤y.1:=by
   have c:=zA (·.coeff (2*(m+y.1:ℕ))) (((B u).2.2.2.2.2.symm.trans q).trans (B y).2.2.2.2.2)
   simp only[AddMonoidAlgebra.coeff_add,r1,nK] at c;split_ifs at c<;>omega
  exact le_antisymm (f a b e) (f b a e.symm)).mpr fun r=>?_
 let S:=remark327Spec k m hm r;have v:psVal (S.shift f9-S.shift g9)=m∧
   psVal (S.shift s9-S.shift f9)=m∧m121MinExp S=m+r.1:=by
  have e:S.shift g9=0∧S.shift f9=X^m∧S.shift s9=if r.1=0 then 2*X^m
   else if r.1=m then 0 else X^(m+r.1):=by
   simp[S,remark327Spec,mkSpec3,j,-Fin.val_eq_zero]
  classical simp only[m121MinExp,e,sub_zero,add_sub_cancel,cB,true_and];by_cases E:r.1=0
  · rcases i2 (x m) (u:=2) (by simp[map_ofNat]) with⟨p,q⟩
    rw[jW E,two_mul,qL,←mul_two];simp[E,p,q,cB]
  by_cases F:r.1=m
  · simp only[F,hm.ne',↓reduceIte,zero_sub]
    rw[show -(X^m:k⟦X⟧)=X^m* -1 by ring,(i2 (x m) (by simp)).2,cB];simp
  rw[jP E,jP F,jP (x _),show(X:k⟦X⟧)^(m+r.1)-X^m=X^m*(X^r.1-1) by
   rw[pow_add];ring,(i2 (x m) (by simp[E])).2];simp[cB];omega
 refine⟨yangianDeform_isNormal _ S,yangianDeform_duality _ S,?_⟩
 rw[show(D r).alpha=S.alpha from rfl,ConsistentGCDeformation.klPoly,qClass_m121_universal S]
 simp[DeformSpec.alpha,j,v,show 2*(m+m)-(m+r.1)=3*m-r.1 by omega,bK]
end MainCounterexamples
section ObstructionAndHigherWall
open PowerSeries Matrix Finset BialgRep Submodule TensorProduct Function Module
variable {k : Type u} [Field k] [CharZero k]
private noncomputable abbrev r9 : ℤ → nD:=LaurentPolynomial.T
private noncomputable abbrev rS:= @Finsupp.single
private noncomputable abbrev rC {R : Type*} [CommSemiring R]:=PowerSeries.C (R:=R)
private noncomputable abbrev rU {m}:=eG (k:=k) (m:=m)
private noncomputable abbrev rI {m}:=dP (k:=k) (m:=m)
private abbrev k7 (n : ℕ) {R : Type*} [Zero R] [One R] : Fin (2 ^ n) → R :=
 dD ⟨0,by positivity⟩ 1
private lemma xZ (c : ℕ) (a b : ℤ) : ((c : nD) * r9 a).coeff b = if a = b then (c : ℤ) else 0 := by
 have h:(c:nD)*r9 a=AddMonoidAlgebra.single (0:ℤ) (c:ℤ)*AddMonoidAlgebra.single a (1:ℤ):=rfl
 rw[h,AddMonoidAlgebra.single_mul_single,zero_add,mul_one];exact zJ
private lemma wV {m : ℕ} (S : hY k m) (ε : List (s6 m)) (x) :
 rU S ε ((rI S ε).symm.toLinearEquiv x) = aV ε x := by
 dsimp only[dP,Iso.symm,LinearEquiv.symm_trans_apply,LinearEquiv.symm_symm]
 exact(rU S ε).apply_symm_apply _
private lemma k4 {n : ℕ} {α : Type*} [Inhabited α] {f g : Fin n → α}
 (h : List.ofFn f = List.ofFn g) (i : Fin n) : f i = g i := by
 simpa only[zV,h5,kE i.2,zN] using zA (fun l=>l.getD i.1 default) h
private def n4 : ℕ → ℕ → ℕ | 0, _ => 0 | n + 1, c => c / 2 ^ n + n4 n (c % 2 ^ n)
private lemma yA : ∀ (l : List (iX 3)) c (hc : c < 2 ^ l.length),
 let v := (aV l).symm (dD ⟨c, hc⟩ (1 : k))
 (a3 k l).act (tMode k 0 0 1) v - (a3 k l).act (tMode k 1 1 1) v =
 ((l.length : k) - 2 * n4 l.length c) • v := by
 intro l;induction l with
 | nil=>
  intro _ _ v
  have z a:(a3 k []).act (tMode k a a 1) v=0:=by
   change tT k (tMode k a a 1)•v=0;simp[bD]
  simp[z,n4]
 | cons j l ih=>
  intro c hc;let n:=2^l.length;let M:=a3 k l;let J:=tC k j
  let b:Fin 2:=⟨c/n,Nat.div_lt_of_lt_mul (by simpa[n,Nat.pow_succ,mul_comm] using hc)⟩
  have hr:c % n<n:=Nat.mod_lt _ (by positivity)
  let p:J.V:=dD b 1;let w:M.V:=(aV l).symm (dD ⟨c % n,hr⟩ 1)
  have tm:(aV (j::l)).symm (dD ⟨c,hc⟩ (1:k))=p⊗ₜ[k]w:=(aV _).injective (by
     rw[bY,f7 j l b w hr ((aV l).apply_symm_apply _)]
     exact zA (dD · 1) (kF (by dsimp[b,n];rw[mul_comm];exact(Nat.div_add_mod c n).symm)))
  let u:k:=(((j:ℤ)-1:ℤ):k);let _:=ratAlgOf k k;let s1:k:=coeff 1 (spinNormSeries 1 u)
  have ha (a:Fin 2):(a3 k (j::l)).act (tMode k a a 1) (p⊗ₜ[k]w)=
   p⊗ₜ[k]M.act (tMode k a a 1) w+(s1+if a=b then(1:k) else 0)•(p⊗ₜ[k]w):=by
   have hf d:J.act (tMode k a d 1) p=
    ((if a=d then s1 else 0)•dD b (1:k)+(if d=b then(1:k) else 0)•dD a 1:Fin 2→k):=by
    have cm:coeff 1 (spinNormSeries 1 u*invShiftSeries u)=1:=by
     rw[coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (coeff · _*coeff · _),r3,sum_range_one]
     simp[coeff_zero_eq_constantCoeff,bU,invShiftSeries]
    rw[show J.act (tMode k a d 1) p=spinModeEnd k 1 u a d 1 (dD b 1) from
     zB (zA DFunLike.coe (cP (k:=k) (R:=k) 1 u a d 1)) p]
    change _=(if a=d then s1 else 0)•dD b (1:k)+(if d=b then(1:k) else 0)•dD a 1
    fin_cases a<;>fin_cases d<;>(rcases b with⟨_ | _ | _,hn⟩<;>[skip;skip;omega]<;>
      simp[spinModeEnd,cO,cm,s1])
   have z0 (N:f6 k) (x:N.V) q r:N.act (tMode k q r 0) x=if q=r then x else 0:=by
    dsimp[tMode];split_ifs<;>simp[map_one,map_zero]
   refine(bW J M a a 1 p w).trans ?_
   simp only[r3,range_zero,sum_empty,zero_add,Nat.sub_zero,Nat.sub_self,cZ];simp_rw[hf,z0]
   fin_cases a<;>rcases b with⟨_ | _ | _,hn⟩<;>[skip;skip;omega;skip;skip;omega]
   · simp only[pZ,Fin.isValue,↓reduceIte,one_smul,p6,rP,
      zero_smul,zR,add_zero,zero_add]
     rw[add_smul,one_smul,lX,←add_tmul]
     exact(zA (_+ ·) (q0 M.V _)).trans (add_zero _)
   · simp only[pZ,p0,Fin.isValue,↓reduceIte,one_smul,p6,
      rP,zero_smul,zR,add_zero,zero_add]
     rw[lX];exact(zA (_+ ·) (q0 M.V _)).trans (add_zero _)
   · simp only[pZ,p0,Fin.isValue,↓reduceIte,one_smul,p6,
      rP,zero_smul,zR,add_zero,zero_add]
     rw[lX];exact(zA (· +_) (q0 M.V _)).trans (zero_add _)
   · simp only[p0,Fin.isValue,↓reduceIte,one_smul,p6,rP,
      zero_smul,zR,add_zero,zero_add]
     rw[add_smul,one_smul,lX,←add_tmul]
     exact(zA (· +_) (q0 M.V _)).trans (zero_add _)
  intro v;refine(jH (· - ·) ((zA _ tm).trans (ha 0))
    ((zA _ tm).trans (ha 1))).trans ((add_sub_add_comm ..).trans ?_)
  have ts:p⊗ₜ[k]M.act (tMode k 0 0 1) w-p⊗ₜ[k]M.act (tMode k 1 1 1) w=
   p⊗ₜ[k](((l.length:k)-2*n4 l.length (c % n))•w):=
   by rw[←tmul_sub,ih _ hr]
  refine(zA (· +((s1+if(0:Fin 2)=b then(1:k) else 0)•p⊗ₜ[k]w -
    (s1+if(1:Fin 2)=b then(1:k) else 0)•p⊗ₜ[k]w:J.V⊗[k]M.V))
    (ts.trans (lY ..))).trans ?_
  rw[←sub_smul,←add_smul,←tm];congr 1;change _=((l.length+1:ℕ):k)-2*((b.1+n4 l.length (c % n):ℕ):k)
  rcases(show b.1=0∨b.1=1 by omega) with h | h
  · rw[show b=0 from kF h];simp;ring
  · rw[show b=1 from kF h];simp;ring
private lemma yB {m : ℕ} {S : hY k m} {n : ℕ} {ε₁ ε₂ : List (s6 m)}
 {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k⟦X⟧} (h : aN S n ε₁ ε₂ A) :
 ∃ u : k⟦X⟧ˣ, ∀ v, A.mulVec v ⟨0, by positivity⟩ = u.val * v ⟨0, by positivity⟩ := by
 induction h with
 | refl _ _=>exact⟨1,fun _=>by simp⟩
 | step pre i j post _ h1 hji _ _ ih=>
  rcases ih with⟨u₂,hu₂⟩
  have hu₁:IsUnit (1+(t8 S i-t8 S j)):=isUnit_iff_constantCoeff.mpr<|by
   rw[map_add,map_one,a7];exact Ne.isUnit (by exact_mod_cast (show(1:ℤ)+(i-j)≠0 by omega))
  refine⟨u₂*hu₁.unit,fun v=>?_⟩
  have hp:pre.length+1<n:=by rw[←h1];simp
  rw[←zS,hu₂,aL,add_mulVec,one_mulVec,smul_mulVec,bN,
   bJ,show(aU k⟦X⟧ n pre.length hp).mulVec v ⟨0,by positivity⟩=
    v (aG n pre.length hp ⟨0,by positivity⟩) by
    simp[aU,mulVec,dotProduct],e8,a9,
   Units.val_mul,IsUnit.unit_spec];ring
omit [CharZero k] in
private lemma yP {S : hY k 3} {n} {a b c : List (iX 3)} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n))
 k⟦X⟧} (h1 : aN S n a b A) (h2 : aN S n b c B) : aN S n a c (B * A) := by
 induction h1 with
 | refl=>simpa using h2
 | step p i j q _ e o M _ ih=>rw[←aJ];exact .step p i j q c e o _ (ih h2)
private noncomputable def wK (pre : List (iX 3)) (b a : iX 3) (h : (b : ℤ) = a + 1) (post : List (iX
 3)) {l₁ l₂} (h₁ : pre ++ post = l₁) (h₂ : pre ++ b :: a :: post = l₂) : Hom (a3 k l₁) (a3 k l₂) :=
 h₁▸h₂▸aH (k:=k) pre b a h post
private lemma yC (pre : List (iX 3)) (b a : iX 3) (h : (b : ℤ) = a + 1)
 (post : List (iX 3)) {l₁ l₂} (h₁ : pre ++ post = l₁) (h₂ : pre ++ b :: a :: post = l₂) :
 jG (wK (k := k) pre b a h post h₁ h₂).1 := by
 subst h₁ h₂;exact(aO pre b a h post).1
private lemma yQ (pre : List (iX 3)) (b a : iX 3) (h : (b : ℤ) = a + 1)
 (post : List (iX 3)) {l₁} (h₁ : pre ++ post = l₁) : aV (pre ++ b :: a :: post)
  ((wK (k := k) pre b a h post h₁ rfl).1 ((aV l₁).symm (k7 l₁.length))) =
 aV (pre ++ b :: a :: post) ((aH pre b a h post).1
 ((aV (pre ++ post)).symm (k7 (pre ++ post).length))):=by subst h₁;rfl
private lemma yD {m : ℕ} (hm : m ≤ 3) (S : hY k m) (ε : List (s6 m)) (d' : s6 m →₀ ℕ) (n₀ : ℤ) (ι :
 Hom (a3 k (stdSeq d')) (sC (yangianDeform hm S).tL ε).specializeZero) (h0 : ι.1 ((aV (stdSeq
 d')).symm (k7 _)) ∈ (yangianDeform hm S).jantzenFil ε n₀) (h1 : ι.1 ((aV (stdSeq d')).symm (k7 _))
 ∉ (yangianDeform hm S).jantzenFil ε (n₀ + 1)) : 1 ≤ (yangianDeform hm S).grMult ε n₀ d' := by
 have:d8 k (sC (yangianDeform hm S).tL ε).specializeZero.V:=Module.Finite.equiv (rU S ε).symm
 exact(cR hm S ε n₀ d').symm▸(e6 hm d' ι (aR hm S ε (n₀+1)) (aR hm S ε n₀) h0).2 h1
private lemma xA {S : hY k 3} {ε : List (iX 3)} {d' : iX 3 →₀ ℕ} (h : (a3 k (stdSeq (seqWeight
 ε))).jhMult (aK k d') = 0) (n : ℤ) : (a4 k aB S).grMult ε n d' = 0 := by
 rcases bL aB S ε with⟨a,K,ht,hb⟩
 have hs:=(bZ aB S ε (ht a aB) (hb _ aB) d').trans ((dK aB ε _ (i3 d')).trans h)
 by_cases hr:a≤n∧n<a+K
 · have h0:=sum_eq_zero_iff.mp hs (n-a).toNat (mem_range.mpr (by omega))
   rwa[show a+((n-a).toNat:ℤ)=n by omega] at h0
 · exact a6 aB S ht hb (by omega) d'
private lemma xB {S : hY k 3} {ε : List (iX 3)} {d x : iX 3 →₀ ℕ}
 (w : seqWeight ε = d) (t : ℤ) (hm : (a3 k (stdSeq d)).jhMult (aK k x) = 1)
 (hg : 1 ≤ (a4 k aB S).grMult ε t x) : (a4 k aB S).qClass ε x = r9 (2 * t) := by
 set D:=a4 k aB S;rcases bL aB S ε with⟨a,K,u,b⟩
 have hs:∑ j∈range K,D.grMult ε (a+j) x=1:=(bZ aB S ε
   (u a aB) (b _ aB) x).trans ((dK aB ε _ (i3 x)).trans (w▸hm))
 have bd {n} (h:D.grMult ε n x≠0):(n-a).toNat∈range K∧a+(n-a).toNat=n:=by
  by_contra o;exact h (a6 aB S u b (by simp[mem_range] at o;omega) x)
 have gn n:D.grMult ε n x=if n=t then 1 else 0:=by
  change 1≤D.grMult ε t x at hg;obtain⟨r0,e0⟩:=bd (Nat.pos_iff_ne_zero.mp hg);split_ifs with h
  · subst h;have l:=single_le_sum (f:=fun j:ℕ=>D.grMult ε (a+j) x)
     (fun _ _=>Nat.zero_le _) r0;rw[e0,hs] at l;omega
  · by_contra nz;change D.grMult ε n x≠0 at nz;obtain⟨g9,e1⟩:=bd nz
    have l:=sum_le_sum_of_subset (f:=fun j:ℕ=>D.grMult ε (a+j) x) (s:={(t-a).toNat,(n-a).toNat})
     (fun _ h=>(mem_insert.mp h).elim (· ▸r0) fun g=>mem_singleton.mp g▸g9)
    rw[r2 (by omega)] at l;rw[e0,e1,hs] at l;omega
 ext r:1;rw[bR,←nN t r];rw[show(a4 k aB S).grMult ε (r/2) x=_ from gn (r/2)];split_ifs<;>rfl
omit [CharZero k] in
private lemma wW {m : ℕ} (S : hY k m) (n p : ℕ) (hp : p + 1 < n) (i j : s6 m) (v : Fin (2 ^ n) →
 k⟦X⟧) (a) : (aL S n p hp i j).mulVec v a = v a + (t8 S i - t8 S j) * v (aG n p hp a) :=
 by simp[aL,aU,mulVec,dotProduct,one_apply,add_mul,sum_add_distrib]
omit [CharZero k] in
private lemma yR {m : ℕ} (S : hY k m) (n p : ℕ) (hp : p + 1 < n) (i j : s6 m) (v : Fin (2 ^ n) → k)
 (a) : ((aL S n p hp i j).map b5).mulVec v a = v a + fE (t8 S i - t8 S j) * v (aG n p hp a) := by
 simp[aL,aU,mulVec,dotProduct,one_apply,add_mul,sum_add_distrib,apply_ite b5]
private lemma yE {S : hY k 3} (n p : ℕ) (hp : p + 1 < n) (i j : iX 3) {δ : k⟦X⟧}
 (hδ : δ ≠ 0) (hd : t8 S i - t8 S j = 1 + δ) (h0 : fE δ = 0) :
 let c := -(2 + δ) * δ; c ≠ 0 ∧ psVal c = psVal δ ∧
  aL S n p hp j i * aL S n p hp i j = c • 1 ∧ aL S n p hp i j * aL S n p hp j i = c • 1 := by
 obtain⟨cn,cv⟩:=i2 hδ (u:= -(2+δ)) (by simp[h0,map_ofNat]);rw[mul_comm] at cn cv
 have h2:t8 S j-t8 S i= -(1+δ):=by linear_combination -hd
 have hm (u v:k⟦X⟧) (hu:u+v=0) :
   (1+u•aU k⟦X⟧ n p hp)*(1+v•aU k⟦X⟧ n p hp)=(1+u*v)•(1:Matrix _ _ k⟦X⟧):=by
  simp only[kH,kI,one_mul,mul_one,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
   kN,kS,e5,add_smul,one_smul]
  rw[kG 1,←kG (u•_),←add_smul,hu,zero_smul,zero_add,mul_comm v u]
 refine⟨cn,cv,(hm _ _ (by rw[h2,hd];ring)).trans (zA (· •1) (by rw[h2,hd];ring)),
  (hm _ _ (by rw[hd,h2];ring)).trans (zA (· •1) (by rw[hd,h2];ring))⟩
private def d9 (s x : ℕ) : ℕ :=
 let b0:=x/2^s % 2;let b1:=x/2^(s+1) % 2
 x+b0*2^(s+1)+b1*2^s-b0*2^s-b1*2^(s+1)
private def m6 (p : ℕ) (i : Fin 16) : Fin 16:=⟨d9 (2-p) i.1,by
 rcases i with⟨v,hv⟩;rcases(show p=0∨p=1∨p=2∨2-p=0 by omega) with
  rfl | rfl | rfl | h<;>simp only[*,d9]<;>omega⟩
private lemma xK : ∀ n (b : Fin n → Fin 2), (dE n b).1 = ∑ j : Fin n, (b j).1 * 2 ^ (n - 1 - j.1)
 | 0, _ => rfl
 | n + 1, b => by
  rw[show (dE (n+1) b).1=(b 0).1*2^n+(dE n (b∘ .succ)).1 from rfl,
   xK n,lV];simp only[Fin.val_zero,r6,tsub_zero,Function.comp_apply,Fin.val_succ,add_right_inj]
  exact dY rfl fun _ _=>by congr 2;omega
private lemma xL : ∀ n (x : Fin (2 ^ n)) (j : Fin n),
 ((dE n).symm x j).1 = x.1 / 2 ^ (n - 1 - j.1) % 2
 | 0, _, j => j.elim0
 | n + 1, x, j => by
  refine Fin.cases (lZ (Nat.div_lt_of_lt_mul (Nat.pow_succ ..▸x.2))).symm (fun i=>?_) j
  change ((dE n).symm ⟨x.1 % 2^n,Nat.mod_lt _ (Nat.two_pow_pos n)⟩ i).1= x.1 / 2^(n+1-1-(i.1+1)) % 2
  rw[xL n];dsimp only;rcases Nat.pow_dvd_pow 2 (show n-1-i.1+1≤n by omega) with⟨q,hq⟩
  rw[show n+1-1-(i.1+1)=n-1-i.1 by omega]
  have e:x.1=2^(n-1-i.1)*(2*(q*(x.1 / 2^n)))+x.1 % 2^n:=by
   have d0:=(Nat.div_add_mod x.1 (2^n)).symm
   exact d0.trans (by set m:=x.1 / 2^n;set r:=x.1 % 2^n;rw[hq,Nat.pow_succ];ring)
  conv_rhs=>rw[e,Nat.mul_add_div (by positivity),Nat.mul_add_mod]
private lemma xM {n} (p : ℕ) (hp : p + 1 < n) (i : Fin (2 ^ n)) :
 (aG n p hp i).1 = d9 (n - p - 2) i.1 := by
 let a:Fin n:=⟨p,by omega⟩;let b:Fin n:=⟨p+1,hp⟩
 let f:=(dE n).symm i;have ne:a≠b:=by simp[a,b,Fin.ext_iff]
 have sp (g:Fin n→ℕ):∑ j,g j=g a+g b+∑ j∈(univ.erase a).erase b,g j:=by
  rw[←sum_erase_add _ _ (lM a),←sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,lM b⟩)];ring
 have h1:(aG n p hp i).1=∑ j,(f (Equiv.swap a b j)).1*2^(n-1-j.1):=xK n _
 have h2:i.1=∑ j,(f j).1*2^(n-1-j.1):=(zA Fin.val ((dE n).apply_symm_apply i).symm).trans (xK n f)
 rw[h1,sp,dY rfl fun j hj=>by
  simp only[mem_erase] at hj;rw[Equiv.swap_apply_of_ne_of_ne hj.2.1 hj.1],
  Equiv.swap_apply_left,Equiv.swap_apply_right]
 rw[sp] at h2;have fa:=xL n i a;have fb:=xL n i b
 have ea:n-1-a.1=n-p-2+1:=by dsimp[a];omega
 have eb:n-1-b.1=n-p-2:=by dsimp[b];omega
 rw[ea] at fa h2 ⊢;rw[eb] at fb h2 ⊢;change(f a).1=_ at fa;change(f b).1=_ at fb
 dsimp only[d9];rw[←fa,←fb];omega
private lemma xN (p : ℕ) (hp : p + 1 < 4) (i : Fin 16) :
 aG 4 p hp i = m6 p i:=kF (by simpa[m6,Nat.sub_sub] using xM p hp i)
private def l7 (p : ℕ) (i : Fin 32) : Fin 32:=⟨d9 (3-p) i.1,by
 rcases i with⟨v,hv⟩;rcases(show p=0∨p=1∨p=2∨p=3∨3-p=0 by omega) with
  rfl | rfl | rfl | rfl | h<;>simp only[*,d9]<;>omega⟩
private lemma xC (p : ℕ) (hp : p + 1 < 5) (i : Fin 32) :
 aG 5 p hp i = l7 p i:=kF (by simpa[l7,Nat.sub_sub] using xM p hp i)
private lemma yF {S : hY k 3} {ε : List (iX 3)} {n : ℤ} {μ : k} {u : Fin (2 ^ ε.length) → k} (h0 :
 (rU S ε).symm u ∈ (a4 k aB S).jantzenFil ε n) (h1 : (rU S ε).symm u ∉ (a4 k aB S).jantzenFil ε (n +
 1)) (hu : (a3 k ε).act (tMode k 0 0 1) ((aV ε).symm u) - (a3 k ε).act (tMode k 1 1 1) ((aV ε).symm
 u) = μ • (aV ε).symm u) : ∃ x, (a4 k aB S).grMult ε n x ≠ 0 ∧ k1 (aK k x) μ ≠ 0 := by
 let D:=a4 k aB S;let s:=aR aB S ε
 let e:=(rI S ε).symm;let x:=(rU S ε).symm u
 have ex:x=e.1 ((aV ε).symm u):=(rU S ε).injective (by simp[x,e,wV])
 have hx:(sC D.tL ε).specializeZero.act (tMode k 0 0 1) x -
  (sC D.tL ε).specializeZero.act (tMode k 1 1 1) x=μ•x:=by
  change(sC (fun j=>sL k k⟦X⟧ (t8 S j)) ε).specializeZero.act _ x -
   (sC (fun j=>sL k k⟦X⟧ (t8 S j)) ε).specializeZero.act _ x=μ•x
  rw[ex,←e.2 (tMode k 0 0 1),←e.2 (tMode k 1 1 1),←map_sub,hu,map_smul]
 let Q:=(D.jantzenFil ε (n+1)).comap (D.jantzenFil ε n).subtype;have hc:=nL (k:=k) aB
 obtain⟨d,a,b⟩:=kX aB (hc.quot_closed _ _ (hc.sub_closed _ (s n)
   (hc.iso_closed (nM aB ε) ⟨e⟩))) (v:=Q.mkQ ⟨x,h0⟩)
   (mt (Quotient.mk_eq_zero Q).mp h1) (LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((Q.mkQ.map_sub ⟨_,s n
    _ h0⟩ ⟨_,s n _ h0⟩).symm.trans ((zA Q.mkQ (zH hx)).trans (Q.mkQ.map_smul _ _)))))
 exact⟨d,(cR aB S ε n d).symm▸a,b⟩
private lemma xO {S : hY k 3} {ε : List (iX 3)} {d : iX 3 →₀ ℕ} (hwt : seqWeight ε = d) {A₁ A₂ :
 Matrix (Fin (2 ^ ε.length)) (Fin (2 ^ ε.length)) k⟦X⟧} (h1 : aN S ε.length (stdSeq d) ε A₁) (h2 :
 aN S ε.length ε (costdSeq d) A₂) : (a4 k aB S).qClass ε d = 1 := by
 have hF:=aI aB S ε (hwt.symm▸aW aB S h1) (hwt.symm▸aW aB S h2)
 let i0:Fin (2^ε.length):=⟨0,by positivity⟩
 rcases yB h1 with⟨r₁,hr₁⟩;rcases yB h2 with⟨r₂,hr₂⟩
 have u1:A₁.mulVec (k7 _)=r₁.val•k7 _:=by
  rcases i1 h1 with⟨u,hu⟩
  exact(show u.val=r₁.val by simpa[k7,i0] using(zB hu i0).symm.trans (hr₁ _))▸hu
 have hi:(k7 _:_→k)∈aD A₁ A₂ 0:=⟨k7 _,mem_iSup_of_mem 0 ⟨by
  rw[iH];refine⟨aA k _ (r₁.inv•k7 _),fun _=>⟨_,rfl⟩,funext fun i=> ?_⟩
  have:A₁.mulVec (r₁.inv•k7 _) i=(k7 _:_→k⟦X⟧) i:=by
   rw[mX,u1,kS,r₁.inv_val,one_smul]
  change∑j,aF k (A₁ i j)*aF k (r₁.inv*k7 ε.length j)=_
  simp_rw[←map_mul,←map_sum];exact zA (aF k) this,by
  rw[sub_zero,iH];exact fun i=>⟨A₂.mulVec (k7 _) i,by
   change _=(A₂.map (aF k)*ᵥ_) i;simp[aA,mulVec,dotProduct]⟩⟩,
  funext fun _=>by simp[aY,k7,zI,apply_ite b5]⟩
 have ho:(k7 _:_→k)∉aD A₁ A₂ 1:=fun⟨g,hg,ge⟩=>by
  have hr:∀ (M:Matrix (Fin (2^ε.length)) (Fin (2^ε.length)) k⟦X⟧) (u:k⟦X⟧ˣ),
   (∀ v,M.mulVec v i0=u.val*v i0)→∀ w,aC M w i0=aF k u.val*w i0:=fun M u hu w=>by
    have e:∀ j,M i0 j=if j=i0 then u.val else 0:=fun j=>by
     simpa[mulVec,dotProduct,zI,eq_comm] using hu (dD j 1)
    change∑j,aF k (M i0 j)*w j=_
    rw[dZ i0 (fun j _ h=>by simp[e,h]) (fun h=>absurd (lM _) h)]
    simp[e]
  rcases(bE 1 _).mp (iSup_induction _ (motive:=(· i0∈jX k 1)) hg (fun q w ⟨w₁,w₂⟩=>if hq:1≤q then by
      rcases(aE ..).mp w₁ with⟨y,hy,yw⟩;rcases hy i0 with⟨f,hf⟩
      exact fun m hm=>((bE q _).mpr ⟨r₁.val*f,by
        have y0:aC A₁ y i0=cC k (-q)*w i0:=by
         simpa[Pi.smul_apply,smul_eq_mul] using zB yw i0
        rw[map_mul,hf,←hr A₁ r₁ hr₁,y0]⟩) m (by omega)
    else by
     rcases(aE ..).mp w₂ i0 with⟨f,hf⟩
     exact fun m hm=>((bE (1-q) _).mpr ⟨r₂.inv*f,by
       rw[map_mul,show aF k f=aC A₂ (cC k (-(1-q))•w) i0 from hf,
        hr A₂ r₂ hr₂,bJ,a9,←aJ,←map_mul,r₂.inv_val,map_one,one_mul]⟩) m (by omega))
    (jX k 1).zero_mem fun _ _=>(jX k 1).add_mem) with⟨f,hf⟩
  have:=zA b5 (cF (k:=k) (by
    rw[map_mul,←show cC k 1=aF k X by simpa using bO 1,hf,←aJ,←eY,add_neg_cancel,fV,one_mul]
    rfl):X*f=g i0)
  have g0:b5 (g i0)=k7 ε.length i0:=zB ge i0;rw[g0] at this;simp[k7,i0] at this
 rcases hF 0▸hi with⟨y,hy,yx⟩
 obtain⟨d',d1,d2⟩:=yF (S:=S) (ε:=ε) (n:=0) (μ:=(ε.length:k)) (u:=k7 ε.length)
  ((rU S ε).injective (yx.trans ((rU S ε).apply_symm_apply _).symm)▸hy)
  (fun h=>ho (hF 1▸⟨_,h,(rU S ε).apply_symm_apply _⟩))
  (by
    have z n:n4 n 0=0:=by induction n<;>simp[n4, *]
    simpa[z,k7] using yA (k:=k) ε 0 (by positivity))
 suffices d'=d by
  have q:=xB hwt 0 ((t5 k 3 aB).jh_diag d) (fK (this▸d1));rwa[mul_zero] at q
 by_contra ne;refine d2 (by
   have ed:wtDeg d=ε.length:=by
    rw[←hwt];clear* -;induction ε with
    | nil=>simp[seqWeight,wtDeg]
    | cons j t ih=>
     rw[seqWeight,List.foldr_cons,←seqWeight,nB,←ih];dsimp only[wtDeg]
     rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_single_index rfl]
   have lt:wtDeg d'<ε.length:=ed▸(t5 k 3 aB).jh_lt ne (fun z=>d1 (xA (hwt.symm▸z) 0))
   let _:=Classical.decEq k
   rw[show aK k d'=krRep k (krOfTriple k (d' g9) (d' f9) (d' jThree)) from rfl,
    (g5 _ _).1,card_eq_zero,filter_eq_empty_iff];intro idx _ he
   have ts:aZ (krOfTriple k (d' g9) (d' f9) (d' s9))=wtDeg d':=by
    have:=hG aB d';dsimp only[bG] at this
    have w3:wtDeg d'=d' g9+d' f9+d' jThree:=by
     simpa[bG,g9,f9,jThree] using hG (m:=3) aB d'
    have kr (p:{r:ℕ // 1≤r}×k) n:aZ (zQ n p)=n*p.1.1:=by
     induction n<;>simp[List.replicate_succ,aZ,Nat.succ_mul, *];omega
    have ka (a b:s5 k):aZ (a++b)=aZ a+aZ b:=by
     induction a<;>simp[aZ,Nat.add_assoc, *]
    rw[w3];dsimp only[krOfTriple,s9] at *;split_ifs<;>simp only[ka,kr]<;>omega
   have:(wtDeg d':ℤ)-2*cI idx=ε.length:=by
    exact_mod_cast (by rw[ts] at he;push_cast at he ⊢;exact he :
      (((wtDeg d':ℤ)-2*cI idx:ℤ):k)=(ε.length:ℤ))
   omega)
private lemma xP {S : hY k 3} {n p : ℕ} (hp : p + 1 < n) {ε : List (iX 3)} {d dM : iX 3 →₀ ℕ} {a b :
 iX 3} {δ : k⟦X⟧} {A₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k⟦X⟧} (x : Fin (2 ^ n) → k⟦X⟧) (hwt :
 seqWeight ε = d) (hδ : δ ≠ 0) (c0 : fE δ = 0) (hd : t8 S b - t8 S a = 1 + δ) (ab : (b : ℤ) = a + 1)
 (h1 : aN S n (stdSeq d) ε (aL S n p hp b a)) (h2 : aN S n ε (costdSeq d) A₂) (q₁ : List (iX 3)) (hx
 : (aL S n p hp b a).mulVec x = δ • fun i : Fin (2 ^ n) => if i.1 = 2 ^ q₁.length then 2 + δ else if
 i.1 = 2 * 2 ^ q₁.length then -(2 + δ) else 0) (h2y : ∀ i, δ ∣ A₂.mulVec (fun i : Fin (2 ^ n) => if
 i.1 = 2 ^ q₁.length then 2 + δ else if i.1 = 2 * 2 ^ q₁.length then -(2 + δ) else 0) i) (p₁ p₂ q₂ :
 List (iX 3)) (s₁ : p₁ ++ q₁ = stdSeq dM) (e₁ : p₁ ++ b :: a :: q₁ = ε) (s₂ : p₂ ++ q₂ = stdSeq dM)
 (e₂ : p₂ ++ b :: a :: q₂ = stdSeq d) (hBy : ∀ i : Fin (2 ^ n), (-2 : k) * ((if i.1 = 2 ^ q₂.length
 then 1 else 0) - if i.1 = 2 * 2 ^ q₂.length then 1 else 0) = (if i.1 = 2 ^ q₁.length then (2 : k)
 else if i.1 = 2 * 2 ^ q₁.length then -2 else 0) - if (aG n p hp i).1 = 2 ^ q₁.length then 2 else if
 (aG n p hp i).1 = 2 * 2 ^ q₁.length then -2 else 0) (hMd : (a4 k aB S).qClass (stdSeq d) dM = r9 (4
 * psVal δ)) (hmu : (a3 k (stdSeq d)).jhMult (aK k dM) = 1) : (a4 k aB S).qClass ε dM = 1 := by
 have sp:∀ (u v l:List (iX 3)) (su:u++v=stdSeq dM) (eu:u++b::a::v=l)
  (hl:l.length=n) (i:Fin (2^n)),aV l ((wK (k:=k) u b a ab v su eu).1
    ((aV _).symm (k7 _))) ⟨i.1,hl▸i.2⟩=
  (if i.1=2^v.length then 1 else 0) - if i.1=2*2^v.length then 1 else 0:=by
  rintro u v _ su rfl hl i;let i':Fin (2^(u++b::a::v).length):=⟨i.1,hl▸i.2⟩
  refine(zB (yQ u b a ab v su) i').trans ((zB (aO u b a ab v).2 i').trans ?_)
  simp only[bQ,zI,c8,two_mul,Nat.pow_succ'];congr 1
 let a₁:=aW aB S h1;let a₂:=aW aB S h2
 have lε:=a₁.2.1;subst lε;obtain⟨hc,vc,hBA,hAB⟩:=yE _ p hp b a hδ hd c0
 have hF:=aI aB S ε (hwt.symm▸a₁) (hwt.symm▸a₂)
 let y:Fin (2^ε.length)→k⟦X⟧:=fun i=>
  if i.1=2^q₁.length then 2+δ else if i.1=2*2^q₁.length then -(2+δ) else 0
 have ey:∀ t,fE (y t)= if t.1=2^q₁.length then 2 else if t.1=2*2^q₁.length then -2 else 0:=
  fun t=>by dsimp only[y];split_ifs<;>simp[c0,map_ofNat]
 rcases cV hδ with⟨u,hu⟩;let v:=psVal δ
 have ml:∀ (M:Matrix (Fin (2^ε.length)) (Fin (2^ε.length)) k⟦X⟧) (w:_→k⟦X⟧) i,
  aC M (aA k _ w) i=aF k (M.mulVec w i):=fun M w i=>by
  change(M.map (aF k)*ᵥ_) i=_;simp[aA,mulVec,dotProduct]
 have yi:aY k _ y∈aD (aL S _ p hp b a) A₂ 0:=⟨y,mem_iSup_of_mem (-(v:ℤ))
  ⟨(aE ..).mpr ⟨aA k _ (u.inv•x),fun _=>⟨_,rfl⟩,funext fun i=>by
   change aC _ _ i=(cC k (- -(v:ℤ))•aA k _ y) i
   rw[ml,mX,hx,bJ,bJ,a9,a9,←aJ,show u.inv*δ=(X:k⟦X⟧)^v by rw[hu,←aJ,u.inv_val,one_mul],
    map_mul,←bO (k:=k) v,neg_neg];rfl⟩,
   (aE ..).mpr fun i=>let⟨q,hq⟩:=h2y i;⟨u.val*q,by
    change aF k _=(aC A₂ (cC k (-(0 - -(v:ℤ)))•aA k _ y)) i
    rw[sub_neg_eq_add,zero_add,map_smul,bJ,a9,ml,hq,hu,
     show u.val*(X:k⟦X⟧)^v*q=(X:k⟦X⟧)^v*(u.val*q) by ring,
     RingHom.map_mul (aF k) (X^v),←bO (k:=k) v,←aJ,←eY,neg_add_cancel,fV,one_mul]⟩⟩,rfl⟩
 have yo:aY k _ y∉aD (aL S _ p hp b a) A₂ 1:=fun m1=>by
  have ld:(stdSeq d).length=ε.length:=a₁.1
  have hdM:aN S (stdSeq d).length (stdSeq d) (stdSeq d).reverse
   ((A₂*aL S _ p hp b a).reindex (kY (zA (2^·) ld.symm)) (kY (zA (2^·) ld.symm))):=by
   have rx:∀ {a b} (e:a=b) {u v} (M:Matrix (Fin (2^a)) (Fin (2^a)) k⟦X⟧),
    aN S a u v M→aN S b u v (M.reindex (kY (zA (2^·) e))
      (kY (zA (2^·) e))):=by rintro _ _ rfl _ _ _ h;simpa using h
   exact rx ld.symm _ (yP h1 h2)
  let f₂:=wK (k:=k) p₂ b a ab q₂ s₂ e₂
  have m2:(-2:k)•aV (stdSeq d) (f₂.1 ((aV _).symm (k7 _)))∈
   aD 1 ((A₂*aL S _ p hp b a).reindex (kY (zA (2^·) ld.symm))
     (kY (zA (2^·) ld.symm))) (1+2*psVal (-(2+δ)*δ)):=by
   have mb:=k6 hc hBA hAB 1 m1
   have eq:(fun i:Fin (2^ε.length)=>(-2:k)*aV (stdSeq d) (f₂.1
     ((aV _).symm (k7 _))) ⟨i.1,(zA (2^·) ld.symm)▸i.2⟩)=
     (((aL S _ p hp a b).map b5).mulVec (aY k _ y)):=
     funext fun i=>by
      rw[sp p₂ q₂ _ s₂ e₂ ld i,yR,show S.param a-S.param b= -(1+δ) by
       linear_combination -hd];dsimp only[aY,LinearMap.coe_mk,AddHom.coe_mk]
      rw[ey,ey];have b0:=hBy i
      simp only[c0,map_neg,map_add,map_one,add_zero] at *;linear_combination b0
   have rx:∀ {a b} (e:a=b) (M:Matrix (Fin (2^a)) (Fin (2^a)) k⟦X⟧) r
    (w:Fin (2^b)→k),(fun i:Fin (2^a)=>w ⟨i.1,(zA (2^·) e)▸i.2⟩)∈
    aD 1 M r→w∈aD 1 (M.reindex (kY (zA (2^·) e))
      (kY (zA (2^·) e))) r:=by rintro _ _ rfl _ _ _ h;simpa using h
   exact rx ld.symm _ _ _ (eq.symm▸mb)
  obtain⟨t,ht,gt⟩:=(rK S rfl hdM).2 _ rfl f₂ (yC p₂ b a ab q₂ s₂ e₂) (by
    have sm:=smul_mem _ (-2:k)⁻¹ m2
    rwa[kS,inv_mul_cancel₀ (neg_ne_zero.mpr mM),one_smul] at sm)
  have he:=bR aB S (stdSeq d) dM (2*t)
  rw[hMd,jW ⟨t,by omega⟩,r7 t (by omega),nK,
   jP (by have:psVal (-(2+δ)*δ)=psVal δ:=vc;omega)] at he;exact gt (Nat.cast_eq_zero.mp he.symm)
 let ι₁:=oR (l6 (rI S ε).symm) (wK p₁ b a ab q₁ s₁ e₁)
 have c1:(2:k)•rU S ε (ι₁.1 ((aV _).symm (k7 _)))=aY k _ y:=funext fun i=>by
   have:2^q₁.length≠2*2^q₁.length:=by have:=Nat.two_pow_pos q₁.length;omega
   change(2:k)*rU S ε ((rI S ε).symm.1 _) i=fE (y i);rw[wV,sp p₁ q₁ ε s₁ e₁ rfl i,ey i]
   by_cases q1:i.1=2^q₁.length
   · rw[jW q1,jW q1,jP (by omega)];norm_num
   · by_cases q2:i.1=2*2^q₁.length<;>simp[q1,q2]
 have t2:(2:k)≠0:=mM
 have y0:rU S ε (ι₁.1 ((aV _).symm (k7 _)))∈ ((a4 k aB S).jantzenFil ε 0).map (rU S ε).1:=by
  rw[hF 0];have sm:=smul_mem _ (2:k)⁻¹ yi;rwa[←c1,kS,inv_mul_cancel₀ t2,one_smul] at sm
 rcases y0 with⟨z,hz,zx⟩
 have q:=xB hwt 0 hmu (yD aB S ε dM 0 ι₁ ((rU S ε).injective zx▸hz)
   fun h=>yo (c1▸smul_mem _ (2:k) (hF 1▸mem_map_of_mem (f:=(rU S ε).1) h)))
 rwa[mul_zero] at q
private lemma xQ (S : hY k 3) : (a4 k aB S).qClass (stdSeq (wt3 0 0 0)) = rS (wt3 0 0 0) 1 :=
  by
 have ht:=cJ aB S (wt3 0 0 0);refine zG fun d'=>?_
 by_cases h:d'=wt3 0 0 0
 · subst h;exact ht.1.trans Finsupp.single_eq_same.symm
 · rw[Finsupp.single_eq_of_ne' (Ne.symm h)];by_contra hn
   have:=ht.2 d' h hn;simp[wt3,wtDeg] at this
private lemma yG {S : hY k 3} {g : (iX 3 →₀ ℕ) → (iX 3 →₀ ℕ) → ℤ} {st : sB (iX 3) →ₗ[nD] sB (iX 3)
 →ₗ[nD] sB (iX 3)} (ha : IsAssociativeJantzenProduct (a4 k aB S) g st) {dA dB dC dAB dBC dT : iX 3
 →₀ ℕ} {ε : List (iX 3)} {v : ℕ} (h1 : stdSeq dA ++ stdSeq dB = stdSeq dAB) (h2 : stdSeq dAB ++
 stdSeq dC = ε) (h3 : stdSeq dA ++ stdSeq dBC = stdSeq dT) (hp : (a4 k aB S).qClass (stdSeq dB ++
 stdSeq dC) = (a4 k aB S).qClass (stdSeq dBC) + (r9 (-2 * v) - r9 (2 * v) : nD) • (a4 k aB S).qClass
 (stdSeq (wt3 0 0 0))) : ∃ b c : ℤ, (a4 k aB S).qClass ε = (r9 b : nD) • (a4 k aB S).qClass (stdSeq
 dT) + (r9 c * (r9 (-2 * v) - r9 (2 * v)) : nD) • (a4 k aB S).qClass (stdSeq dA) := by
 let D:=a4 k aB S;let g0:= -(g dA dB+g dAB dC)
 have he:=ha.2 (D.qClass (stdSeq dA)) (D.qClass (stdSeq dB)) (D.qClass (stdSeq dC))
 rw[ha.1,h1,map_smul,zL,ha.1,h2,kS,←dL,ha.1,hp,map_smul,
  map_add,map_smul,ha.1,h3,ha.1,gP.1,List.append_nil,kN,kS,←dL] at he
 refine⟨g0+(g dB dC+g dA dBC),g0+(g dB dC+g dA (wt3 0 0 0)),?_⟩
 have h0:=zA ((r9 g0:nD)•·) he
 simp only[kN,kS,←aJ,←dL,neg_add_cancel,LaurentPolynomial.T_zero,one_smul,g0] at h0
 rw[h0];congr 2;rw[mul_right_comm,←dL,kG]
private noncomputable def xD : nD →+* ℤ:=AddMonoidAlgebra.liftNCRingHom (hO ℤ)
 ⟨⟨fun _=>1,rfl⟩,fun _ _=>(mul_one 1).symm⟩ fun _ _=> .all _ _
private lemma xE (c : ℕ) (n : ℤ) : xD ((c : nD) * r9 n) = c := by
 rw[map_mul,map_natCast];change(c:ℤ)*(AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single
  n (1:ℤ)))=c;rw[AddMonoidAlgebra.liftNCRingHom_single];simp
private lemma wX (n : ℤ) : xD (r9 n) = 1:=by simpa using xE 1 n
private lemma yH : xD 1 = 1:=wX 0
private lemma wY {ε : List (iX 3)} {S : hY k 3} (d' : iX 3 →₀ ℕ) :
 (a3 k ε).jhMult (aK k d') = (xD ((a4 k aB S).qClass ε d')).toNat := by
 rcases bL (m:=3) aB S ε with⟨a,K,ht,hb⟩
 rw[←bZ aB S ε (ht a aB) (hb _ aB) d',a8 aB S ε d' ht hb,map_sum];simp only[xE]
 rw[show(∑ n∈Ico a (a+K),((a4 k aB S).grMult ε n d':ℤ))=
  ↑(∑ j∈range K,(a4 k aB S).grMult ε (a+j) d') by
  rw[Nat.cast_sum];exact sum_bij (fun n _=>(n-a).toNat)
   (fun _ h=>mem_range.mpr (by rw[mem_Ico] at h;omega))
   (fun _ h1 _ h2 _=>by rw[mem_Ico] at h1 h2;omega)
   (fun j h=>⟨a+j,mem_Ico.mpr (by rw[mem_range] at h;omega),by omega⟩)
   (fun n h=>by rw[show a+((n-a).toNat:ℤ)=n by rw[mem_Ico] at h;omega]),
  Int.toNat_natCast]
private lemma v4 {R : Type*} [CommRing R] {l : ℕ} (hl : l = 1) (δ : R) :
  let x1 : Fin 16 → R := fun i => if i = 1 then 1 + δ else if i = 2 then -1
    else if i = 4 then -δ else 0
  let x2 : Fin 16 → R := fun i => if i = 2 then δ else if i = 4 then 1
    else if i = 8 then -(1 + δ) else 0
  let y : Fin 16 → R := fun i => if i.1 = 2 ^ l then 2 + δ
    else if i.1 = 2 * 2 ^ l then -(2 + δ) else 0
  (∀ v (hv : v < 16), x1 ⟨v, hv⟩ + (1 + δ) * x1 (m6 2 ⟨v, hv⟩) = (δ • y) ⟨v, hv⟩) ∧
  (∀ v (hv : v < 16), x2 ⟨v, hv⟩ + (1 + δ) * x2 (m6 0 ⟨v, hv⟩) = (δ • y) ⟨v, hv⟩) ∧
 (∀ v (hv : v < 16), y ⟨v, hv⟩ + (1 + δ) * y (m6 1 ⟨v, hv⟩) = ((-δ) • y) ⟨v, hv⟩) := by
 subst hl;refine⟨fun v hv=> ?_,fun v hv=> ?_,fun v hv=> ?_⟩<;>
  (interval_cases v<;>simp[m6,d9,Fin.ext_iff]<;>ring)
private lemma v5 {R : Type*} [Ring R] : (∀ v (hv : v < 16), -(2 * ((if v = 1 then (1 : R) else 0) -
 if v = 2 then 1 else 0)) = (if v = 2 then 2 else if v = 4 then -2 else 0) - if (m6 2 ⟨v, hv⟩).1 = 2
 then 2 else if (m6 2 ⟨v, hv⟩).1 = 4 then -2 else 0) ∧ (∀ v (hv : v < 16), -(2 * ((if v = 4 then (1
 : R) else 0) - if v = 8 then 1 else 0)) = (if v = 2 then 2 else if v = 4 then -2 else 0) - if (m6 0
 ⟨v, hv⟩).1 = 2 then 2 else if (m6 0 ⟨v, hv⟩).1 = 4 then -2 else 0) := by
 refine⟨fun v hv=> ?_,fun v hv=> ?_⟩<;>(interval_cases v<;>simp[m6,d9])
private lemma v6 : ∀ l : List (iX 3), l = [s9, jTwo (fP 2), jOne (fL 1 2), jTwo (fP 2)] ∨ l = [jTwo
 (fP 2), s9, jTwo (fP 2), jOne (fL 1 2)] → seqWeight l = wt3 1 2 1 := by
 rintro _ (rfl | rfl)<;>ext ⟨x,_,_⟩<;>(rcases (show x=1∨x=2∨x=3 by omega) with rfl | rfl | rfl<;>
   simp[seqWeight,wt3,jOne,jTwo,jThree,zT])
private lemma v7 (S : tS k 3) {ε dM} {va vb : ℕ} {b c : ℤ} (hv : 0 < va) (hq : (a4 k aB S).qClass ε
 = (r9 b : nD) • (a4 k aB S).qClass (stdSeq (wt3 1 2 1)) + (r9 c * (r9 (-2 * va) - r9 (2 * va)) :
 nD) • (a4 k aB S).qClass (stdSeq dM)) (ht : (a4 k aB S).qClass ε (wt3 1 2 1) = 1) (hmd : (a4 k aB
 S).qClass ε dM = 1) (htm : (a4 k aB S).qClass (stdSeq (wt3 1 2 1)) dM = r9 (4 * va)) (hpm : (a4 k
 aB S).qClass (stdSeq dM) = rS dM 1 + rS (wt3 0 0 0) (r9 (2 * vb))) (hsv : va + vb = psVal (S.shift
 (jTwo (fP 2)) - S.shift (jOne (fL 1 2))) + psVal (S.shift s9 - S.shift (jTwo (fP 2)))) (hD : dM =
 wt3 0 1 1 ∨ dM = wt3 1 1 0) : m121MinExp S = vb := by
 have hm:=qClass_m121_universal S
 have hle:m121MinExp S≤va+vb:=by
  rw[hsv];dsimp[m121MinExp];split_ifs<;>[exact aB;exact Nat.min_le_left _ _]
 have hne:dM≠wt3 0 0 0:=by rcases hD with rfl | rfl<;>simp[bK]
 have hMn:dM≠wt3 1 2 1:=by rcases hD with rfl | rfl<;>simp[bK]
 have hi:=f5 (dTop:=wt3 1 2 1) (dMid:=dM) (dBot:=wt3 0 0 0) hv hq ht
  (by rw[hm];simp[bK]) (by rw[hpm];simp[hMn,bK]) hmd htm
  (by rw[hpm];simp[hne.symm]) (e7 aB S ε _) (4*va+2*vb)
 rw[show (a4 k aB S).qClass (stdSeq (wt3 1 2 1)) (wt3 0 0 0)=r9 (2*m121MinExp S)+
   r9 (2*((2*(va+vb)-m121MinExp S:ℕ):ℤ)) by rw[hsv,hm];simp[bK],
  show (a4 k aB S).qClass (stdSeq dM) (wt3 0 0 0)=r9 (2*vb) by rw[hpm];simp[hne.symm],
  sub_mul,one_mul,←dL] at hi
 have hca (p q:nD) r:(p+q).coeff r=p.coeff r+q.coeff r∧ (p-q).coeff r=p.coeff r-q.coeff r:=⟨rfl,rfl⟩
 simp only[(hca _ _ _).1,(hca _ _ _).2,nK] at hi;split_ifs at hi<;>omega
omit [CharZero k] in
private lemma v8 (S : hY k 3) : (∀ (p : List (iX 3)) (a b : iX 3) (q : List (iX 3)) (_ :
 p.length+(q.length+2)=4), (b : ℤ)<a → aN S 4 (p++a::b::q) (p++b::a::q) (aL S 4 p.length (by omega)
 a b)) ∧
 (∀ (p : List (iX 3)) (a b : iX 3) (q : List (iX 3)) {l M} (_ : p.length+(q.length+2)=4), (b : ℤ)<a
  →
  aN S 4 (p++b::a::q) l M → aN S 4 (p++a::b::q) l (M*aL S 4 p.length (by omega) a b)) ∧
 (∀ p (hp : p+1<4) a b {δ}, t8 S a-t8 S b=1+δ → ∀ u w : Fin 16→k⟦X⟧,
  (∀ v (hv : v<16), u ⟨v,hv⟩+(1+δ)*u (m6 p ⟨v,hv⟩)=w ⟨v,hv⟩) → (aL S 4 p hp a b).mulVec u=w) ∧
 (∀ (M N : aP k⟦X⟧ 16) y δ, N.mulVec y=(-δ)•y → ∀ i, δ ∣ (M*N).mulVec y i) :=
 ⟨by intro p a b q _ o;simpa[one_mul] using aN.step (S:=S) p a b q (p++b::a::q)
      (by simp;omega) o 1 (.refl 4 _ (by simp;omega)),
  by intro p a b q l M _ o h;exact .step p a b q l (by simp;omega) o M h,
  fun p _ _ _ _ d u w h=>funext fun⟨v,hv⟩=>by rw[wW,d,xN];exact h v hv,
  fun M _ y _ h i=>by rw[←zS,h,mX];exact⟨-(M.mulVec y i),by simp[mul_neg]⟩⟩
private lemma v9 (S : hY k 3) (g : (iX 3 →₀ ℕ) → (iX 3 →₀ ℕ) → ℤ) (st : sB (iX 3) →ₗ[nD] sB (iX 3)
 →ₗ[nD] sB (iX 3)) (ha : IsAssociativeJantzenProduct (a4 k aB S) g st) : m121MinExp S = psVal
 (S.shift f9 - S.shift g9) := by
 let δ:=S.shift s9-S.shift f9;let D:=a4 k aB S;set v:=psVal δ
 rcases gP with⟨s0,_,s2,s3,s12,s23,s7,_,_,sT,_⟩;rcases v8 S with⟨s1,sp,r4,mv⟩
 have hp:=fU S;have hm:=qClass_m121_universal S
 have hd:t8 S s9-t8 S f9=1+δ:=by
  simp only[DeformSpec.param,δ,f9,jTwo,jThree,Int.reduceSub,Int.cast_one,Int.cast_ofNat,map_one,
   map_ofNat];ring1
 have l1:(g9:ℤ)<f9:=by simp[g9,f9,jOne,jTwo]
 have l2:(f9:ℤ)<jThree:=by simp[f9,jTwo,jThree]
 have l3:(g9:ℤ)<jThree:=by simp[g9,jOne,jThree]
 have a1:aN S 4 (stdSeq (wt3 1 2 1)) [f9,s9,f9,g9] (aL S 4 0 (by omega) s9 f9):=
  sT.symm▸s1 [] s9 f9 [f9,g9] rfl l2
 have a0:=sp [f9] s9 f9 [g9] rfl l2 (sp [f9,f9] s9 g9 [] rfl l3
  (sp [f9] f9 g9 [s9] rfl l1 (s1 [] f9 g9 [f9,s9] rfl l1)))
 simp only[h6,jA] at a0
 have a2:aN S 4 [f9,s9,f9,g9] (costdSeq (wt3 1 2 1)) (_*aL S 4 1 (by omega) s9 f9):=
  (show costdSeq (wt3 1 2 1)=[g9,f9,f9,s9] by simp[costdSeq,sT])▸a0
 let g0:=-(g (wt3 0 0 1) (wt3 1 1 0)+g (wt3 0 1 0) (wt3 1 1 1))
 have he:=zA ((r9 g0:nD)•·) (ha.2 (D.qClass (stdSeq (wt3 0 1 0))) (D.qClass (stdSeq (wt3 0 0 1)))
  (D.qClass (stdSeq (wt3 1 1 0)))).symm
 have h23:D.qClass [f9,s9]=D.qClass (stdSeq (wt3 0 1 1))+
  (r9 (-2*v)-r9 (2*v):nD)•D.qClass (stdSeq (wt3 0 0 0)):=by
  rw[hp.2.2.1,hp.2.2.2,xQ];ext;simp[zJ,v,δ,f9]
 dsimp only[D] at he h23
 simp only[ha.1,show stdSeq (wt3 0 0 1)++stdSeq (wt3 1 1 0)=stdSeq (wt3 1 1 1) by simp[s3,s12,s7],
  show stdSeq (wt3 0 1 0)++stdSeq (wt3 1 1 1)=[f9,jThree,f9,g9] by simp[s2,s7,f9,g9],
  show stdSeq (wt3 0 1 0)++stdSeq (wt3 0 0 1)=[f9,jThree] by simp[s2,s3,f9],h23,
  show stdSeq (wt3 0 1 1)++stdSeq (wt3 1 1 0)=stdSeq (wt3 1 2 1) by simp[s23,s12,sT],
  show stdSeq (wt3 0 0 0)++stdSeq (wt3 1 1 0)=stdSeq (wt3 1 1 0) by simp[s0],map_smul,map_add,zL,
  zK,kN,kS,←dL,mul_sub,neg_add_cancel,LaurentPolynomial.T_zero,one_smul,g0] at he
 exact v7 S (dO S (i:=f9) (j:=s9) rfl).1 (by
   let b:=g (wt3 0 1 0) (wt3 0 0 1);let c:=g (wt3 0 0 0) (wt3 1 1 0)
   exact(show r9 g0*((r9 (b+ -2*v)-r9 (b+2*v))*r9 c)=r9 (g0+(b+c))*(r9 (-2*v)-r9 (2*v)) by
    simp only[r9,mul_sub,sub_mul,←LaurentPolynomial.T_add];congr 2<;>ring)▸he)
  (xO (v6 _ (.inr rfl)) a1 a2) (xP (by omega)
   (fun i=>if i=2 then δ else if i=4 then 1 else if i=8 then -(1+δ) else 0) (v6 _ (.inr rfl))
   (S.adj_ne f9 s9 rfl) (by simp[S.const_zero]) hd rfl a1 a2 [g9]
   (r4 0 _ s9 f9 hd _ _ (v4 rfl δ).2.1) (mv _ _ _ δ (r4 1 _ s9 f9 hd _ _ (v4 rfl δ).2.2))
   [f9] [] [f9,g9] s12.symm rfl s12.symm sT.symm
   (fun⟨u,w⟩=>by rw[xN];simpa using (v5 (R:=k)).2 u w)
   (by rw[hm];simp[bK,f9]) (by rw[wY,hm];simp[bK,wX]))
  (by rw[hm];simp[bK,f9];rfl) hp.1 (add_comm _ _) (.inr rfl)

/-- Any associative Jantzen product on `C_[0, 2]` forces equal valuations `val_z(d_1) = val_z(d_2)
= val_z(d_1 + d_2)` with `d_1 + d_2 /= 0`. -/
theorem associativity_valuation_obstruction (S : DeformSpec k 3)
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ)
    (star : DeformedKGroup (intervalJ 3) →ₗ[LaurentPolynomial ℤ]
      DeformedKGroup (intervalJ 3) →ₗ[LaurentPolynomial ℤ] DeformedKGroup (intervalJ 3))
    (hassoc : IsAssociativeJantzenProduct (yangianDeform (m := 3) le_rfl S) twoGamma star) :
    let j1 : intervalJ 3 := jOne (Nat.le_add_left 1 2)
    let j2 : intervalJ 3 := jTwo (Nat.le_succ 2)
    let δ₁ := S.shift j2 - S.shift j1
    let δ₂ := S.shift jThree - S.shift j2
    psVal δ₁ = psVal δ₂ ∧ δ₁ + δ₂ ≠ 0 ∧ psVal (δ₁ + δ₂) = psVal δ₁ := by
 intro j1 j2 δ₁ δ₂;set v₁:=psVal δ₁;set v₂:=psVal δ₂;set em:=m121MinExp S
 have hv₁:0<v₁:=(dO S (i:=j1) (j:=j2) rfl).1;have hv₂:0<v₂:=(dO S (i:=j2) (j:=s9) rfl).1
 rcases gP with⟨_,s1',s2,_,s12,s23,s7,_,_,sT,_⟩;rcases v8 S with⟨s1,sp,r4,mv⟩
 have hp:=fU S;have hm:=qClass_m121_universal S
 have hd:t8 S j2-t8 S j1=1+δ₁:=by
  simp only[DeformSpec.param,δ₁,j1,j2,jOne,jTwo,Int.reduceSub,Int.cast_zero,Int.cast_one,map_zero,
   map_one];ring1
 have he2:em=v₂:=by
  have a1:aN S 4 (stdSeq (wt3 1 2 1)) [s9,j2,j1,j2] (aL S 4 2 (by omega) j2 j1):=
   sT.symm▸s1 [s9,j2] j2 j1 [] rfl (by simp[j1,j2,jOne,jTwo])
  have a0:=sp [s9] j2 j1 [j2] rfl (by simp[j1,j2,jOne,jTwo])
   (sp [] s9 j1 [j2,j2] rfl (by simp[j1,jOne,jThree])
   (sp [j1] s9 j2 [j2] rfl (by simp[j2,jTwo,jThree])
   (s1 [j1,j2] s9 j2 [] rfl (by simp[j2,jTwo,jThree]))))
  simp only[h6,jA] at a0
  have a2:aN S 4 [s9,j2,j1,j2] (costdSeq (wt3 1 2 1)) (_*aL S 4 1 (by omega) j2 j1):=
   (show costdSeq (wt3 1 2 1)=[j1,j2,j2,s9] by simp[costdSeq,sT,j1,j2])▸a0
  obtain⟨_,_,hq⟩:=yG hassoc (dA:=wt3 0 1 1) (dB:=wt3 1 0 0) (dC:=wt3 0 1 0) (dAB:=wt3 1 1 1)
   (dBC:=wt3 1 1 0) (dT:=wt3 1 2 1) (ε:=[s9,j2,j1,j2]) (v:=v₁) (by simp[s23,s1',s7])
   (by simp[s7,s2,j1,j2]) (by simp[s23,s12,sT])
   (by rw[s1',s2,pY,hp.2.1,hp.1,xQ];ext;simp[zJ,v₁,δ₁,j1,j2])
  exact v7 S hv₁ hq (xO (v6 _ (.inl rfl)) a1 a2) (xP (by omega)
   (fun i=>if i=1 then 1+δ₁ else if i=2 then -1 else if i=4 then -δ₁ else 0) (v6 _ (.inl rfl))
   (S.adj_ne j1 j2 rfl) (by simp[S.const_zero]) hd rfl a1 a2 [j2]
   (r4 2 _ j2 j1 hd _ _ (v4 rfl δ₁).1) (mv _ _ _ δ₁ (r4 1 _ j2 j1 hd _ _ (v4 rfl δ₁).2.2))
   [s9] [s9,j2] [] s23.symm rfl s23.symm sT.symm
   (fun⟨u,w⟩=>by rw[xN];simpa using (v5 (R:=k)).1 u w)
   (by rw[hm];simp[bK,j1,j2]) (by rw[wY,hm];simp[bK,wX]))
   (by rw[hm];simp[bK];rfl) hp.2.2.1 rfl (.inl rfl)
 have he1:em=v₁:=v9 S twoGamma star hassoc
 have hs:δ₁+δ₂≠0:=fun h=>by have:em=v₁+v₂:=by dsimp[em,m121MinExp,δ₁,δ₂,v₁,v₂];rw[jW h]
                            omega
 have:em=min (v₁+v₂) (psVal (δ₁+δ₂)):=by dsimp[em,m121MinExp,δ₁,δ₂,v₁,v₂];rw[jP hs]
 exact⟨he1.symm.trans he2,hs,by omega⟩

/-- Disproof of Conjecture 2.19 on the minimal uniform-order resonant deformation `resonantSpec3
k`. -/
theorem not_associativity_resonant
    (twoGamma : (intervalJ 3 →₀ ℕ) →+ (intervalJ 3 →₀ ℕ) →+ ℤ) :
    ¬ AssociativityConjecture (yangianDeform (m := 3) le_rfl (resonantSpec3 k)) twoGamma :=
  fun⟨_,st,h⟩=>(associativity_valuation_obstruction _ (fun a b=>twoGamma a b) st h).2.1
    (by simp[resonantSpec3,mkSpec3,jOne,jTwo,jThree])

/-- Disproof of Conjecture 2.20 on `resonantSpec3 k`. -/
theorem not_strong_associativity_resonant
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ) :
    ¬ StrongAssociativityConjecture (yangianDeform (m := 3) le_rfl (resonantSpec3 k)) twoGamma :=
  fun hS=>let ⟨st,h⟩:=strong_assoc_implies_assoc hS
    (associativity_valuation_obstruction _ twoGamma st h).2.1
      (by simp[resonantSpec3,mkSpec3,jOne,jTwo,jThree])

/-- Disproof of Conjecture 2.19 on the non-uniform normal deformation `nonuniformSpec3 k`. -/
theorem not_associativity_nonuniform
    (twoGamma : (intervalJ 3 →₀ ℕ) →+ (intervalJ 3 →₀ ℕ) →+ ℤ) :
    ¬ AssociativityConjecture (yangianDeform (m := 3) le_rfl (nonuniformSpec3 k)) twoGamma := by
 rintro⟨_,st,h⟩;have:=(associativity_valuation_obstruction _ (fun a b=>twoGamma a b) st h).1
 simp only[nonuniformSpec3,mkSpec3,jOne,jTwo,jThree,show(2:ℤ)≠1 by omega,
  show(3:ℤ)≠1 by omega,show(3:ℤ)≠2 by omega,↓reduceIte,sub_zero,
  qL] at this;rw[sK,cB] at this;omega

/-- Disproof of Conjecture 2.20 on `nonuniformSpec3 k`. -/
theorem not_strong_associativity_nonuniform
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ) :
    ¬ StrongAssociativityConjecture
        (yangianDeform (m := 3) le_rfl (nonuniformSpec3 k)) twoGamma := fun hS => by
  rcases strong_assoc_implies_assoc hS with⟨st,h⟩
  have:=(associativity_valuation_obstruction _ twoGamma st h).1
  simp only[nonuniformSpec3,mkSpec3,jOne,jTwo,jThree,show (2:ℤ)≠1 by omega,
    show (3:ℤ)≠1 by omega,show (3:ℤ)≠2 by omega,↓reduceIte,sub_zero,
    qL] at this;rw[sK,cB] at this;omega

end ObstructionAndHigherWall
section HigherResonanceWall
open PowerSeries Matrix Finset BialgRep Submodule TensorProduct Function Module
variable {k : Type u} [Field k] [CharZero k]
private def i9 (i : Fin 32) (j : Fin 4) : ℤ :=if i.1=2^j.1 then 1 else if i.1=2*2^j.1 then -1 else 0
private def k3 {r} (L : List (List ℤ)) : Matrix (Fin r) (Fin r) ℤ :=
 fun i j=>(L.getD i.1 []).getD j.1 0
private def k8 : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => k3 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,1,-1]]
  | 1 => k3 [[1,0,0,0],[0,1,0,0],[0,1,-1,1],[0,0,0,1]]
  | 2 => k3 [[1,0,0,0],[1,-1,1,0],[0,0,1,0],[0,0,0,1]]
  | 3 => k3 [[-1,1,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
private def l4 (i : Fin 32) (j : Fin 5) : ℤ:=match j.1,i.1 with
  | 0,5=>1 | 0,6=> -1 | 0,9=> -1 | 0,10=>1 | 1,3=>1 | 1,6=> -1 | 1,9=> -1 | 1,12=>1
  | 2,5=>1 | 2,6=> -1 | 2,17=> -1 | 2,18=>1 | 3,3=>1 | 3,6=> -1 | 3,17=> -1 | 3,20=>1
  | 4,3=>1 | 4,5=>1 | 4,6=> -1 | 4,9=> -1 | 4,17=> -1 | 4,24=>1 | _,_=>0
private def l3 : Fin 4 → Matrix (Fin 5) (Fin 5) ℤ
  | 0 => k3 [[0,0,1,0,0],[0,0,0,1,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,0,0,1]]
  | 1 => k3 [[-1,-1,-1,-1,-1],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1],[0,0,0,1,0]]
  | 2 => k3 [[0,1,0,0,0],[1,0,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1]]
  | 3 => k3 [[-1,-1,0,0,-1],[0,1,0,0,0],[0,0,-1,-1,-1],[0,0,0,1,0],[0,0,0,0,1]]
private noncomputable def l5 {s : ℕ} (Q : Fin 4 → Matrix (Fin s) (Fin s) ℤ) (p : Fin 4)
 (d : k⟦X⟧) : Matrix (Fin s) (Fin s) k⟦X⟧:=1+d•(Q p).map Int.cast
private noncomputable def l9 {s : ℕ} (Q : Fin 4 → Matrix (Fin s) (Fin s) ℤ) :
 Matrix (Fin s) (Fin s) k⟦X⟧:=l5 Q 2 (1-2*X)*(l5 Q 3 (1-2*X)*(l5 Q 1 (1-2*X)*
 (l5 Q 2 (1-2*X)*(l5 Q 0 (2-X)*(l5 Q 1 (2-X)*(l5 Q 2 (1+X)*l5 Q 3 (1+X)))))))
private abbrev m4:=ℤ×ℤ×ℤ×ℤ
private def tU (a : m4) : Fin 4 → ℤ | 0 => a.1 | 1 => a.2.1 | 2 => a.2.2.1 | 3 => a.2.2.2
private def wZ : List ℤ → List m4 → m4
  | q :: qs, v :: vs => let r:=wZ qs vs;(q * v.1 + r.1, q * v.2.1 + r.2.1, q * v.2.2.1 + r.2.2.1, q
   * v.2.2.2 + r.2.2.2)
  | _,_=>(0,0,0,0)
private def xR (rs : List (List ℤ)) (c0 c1 : ℤ) (vs : List m4) : List m4 :=
  List.zipWith (fun r v=>let s:=wZ r vs;(v.1+c0*s.1,v.2.1+c0*s.2.1+c1*s.1,
    v.2.2.1+c0*s.2.2.1+c1*s.2.1,v.2.2.2+c0*s.2.2.2+c1*s.2.2.1)) rs vs
private def l0 : List (Fin 4 × ℤ × ℤ) → (Fin 4 → List (List ℤ)) → List m4 → List m4
  | [], _, vs => vs | (p,c0,c1)::sc,QL,vs=>l0 sc QL (xR (QL p) c0 c1 vs)
private def tV : List (Fin 4 × ℤ × ℤ):=[(3,1,1),(2,1,1),(1,2,-1),(0,2,-1)]
private def m8 : List (Fin 4 × ℤ × ℤ):=[(2,1,-2),(1,1,-2),(3,1,-2),(2,1,-2)]
omit [CharZero k] in
private lemma yS {s} (Q : Fin 4 → Matrix (Fin s) (Fin s) ℤ) : ∀ (c : List (Fin 4 × ℤ × ℤ)) (v : List
 m4) (g : Fin s → k⟦X⟧), v.length = s → (∀ a (d : Fin 4), coeff d.1 (g a) = (tU (v.getD a.1
 (0,0,0,0)) d : k)) → ∀ a (d : Fin 4), coeff d.1 ((c.foldl (fun M (t : Fin 4 × ℤ × ℤ) => l5 (k := k)
 Q t.1 (PowerSeries.C (t.2.1 : k) + PowerSeries.C (t.2.2 : k) * X) * M) 1).mulVec g a) = (tU ((l0 c
 (fun p => .ofFn fun i => .ofFn (Q p i)) v).getD a.1 (0,0,0,0)) d : k) := by
 intro c;induction c with
 | nil=>intro _ _ _ hg a d;simpa[l0] using hg a d
 | cons t0 c ihc=>
  rcases t0 with⟨p,c0,c1⟩;intro v g hl hg a d
  have hd n:∀ (f:Fin n→ℤ) (u:List m4),u.length=n→∀ e,
   tU (wZ (.ofFn f) u) e=∑ j,f j*tU (u.getD j.1 (0,0,0,0)) e:=by
   induction n with
   | zero=>intro _ _ _ e;fin_cases e<;>rfl
   | succ n ih=>
    rintro f (_ | ⟨x,u⟩) h e;· cases h
    have q:=ih (f∘Fin.succ) u (Nat.succ.inj h) e
    have fe:List.ofFn (fun i=>f i.succ)= .ofFn (f∘ .succ):=rfl;dsimp only[Function.comp_apply] at q
    fin_cases e<;>(dsimp only[tU] at q ⊢;simp[List.ofFn_succ,fe,wZ,Fin.sum_univ_succ,q])
  have fm (l:List (Fin 4×ℤ×ℤ)):∀ M:aP k⟦X⟧ s,l.foldl (fun N (t:Fin 4×ℤ×ℤ)=>
    l5 (k:=k) Q t.1 (rC (t.2.1:k)+rC (t.2.2:k)*X)*N) M=
    l.foldl (fun N (t:Fin 4×ℤ×ℤ)=>l5 Q t.1 (rC (t.2.1:k)+rC (t.2.2:k)*X)*N) 1*M:=by
    induction l with
    | nil=>simp
    | cons t l ih=>
     intro M;simp only[List.foldl_cons,mul_one];rw[ih,ih (l5 Q t.1 _),aJ]
  simp only[List.foldl_cons,mul_one,l0];rw[fm,←zS]
  refine ihc _ _ (by simp[xR,hl]) (fun b e=>?_) a d
  let S:=∑ j,(Q p b j:k⟦X⟧)*g j;have bv:b.1<v.length:=hl▸b.2
  have hS (r:Fin 4):coeff r.1 S=(tU (wZ (.ofFn (Q p b)) v) r:k):=by
   rw[hd s (Q p b) v hl r,Int.cast_sum];simp only[S,map_sum,Int.cast_mul,←hg]
   refine dY rfl fun j _=>?_
   rw[show(Q p b j:k⟦X⟧)=rC (Q p b j:k) by simp,fF]
  rw[show(l5 Q p _).mulVec g b=g b+(rC (c0:k)+rC (c1:k)*X)*S by
    simp[l5,S,mulVec,dotProduct,one_apply,add_mul,sum_add_distrib,mul_sum,mul_assoc],
    map_add,hg b e,kH,map_add,fF,aJ,fF]
  simp only[zV,xR,List.getElem?_zipWith,h5,kE b.2,r5 bv,zN]
  have h0:=hS 0;have h1:=hS 1;have h2:=hS 2;have h3:=hS 3
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,kV,tU] at h0 h1 h2 h3
  rcases e with⟨_ | _ | _ | _ | _,he⟩<;>[simp[coeff_zero_X_mul,h0,tU];
   simp[coeff_succ_X_mul,h0,h1,tU,add_assoc];simp[coeff_succ_X_mul,h1,h2,tU,add_assoc];
   simp[coeff_succ_X_mul,show coeff 3 S=_ from h3,h2,tU,add_assoc];omega]
private def nC (m : ℕ) (t : m4) : m4:=(if 0<m then t.1 else 0,if 1<m then t.2.1 else 0,
 if 2<m then t.2.2.1 else 0,if 3<m then t.2.2.2 else 0)
private lemma n6 {s : ℕ} (Q : Fin 4 → aP ℤ s) (Z : Fin s → Fin 4 → ℤ) (vm : List m4) (m : ℕ) (hm : m
 ≤ 4) (h1 : l0 tV (fun p => .ofFn fun i => .ofFn (Q p i)) (.ofFn fun a => (Z a 0, Z a 1, 0, 0)) =
 vm) (hz : (l0 m8 (fun p => .ofFn fun i => .ofFn (Q p i)) vm).map (nC m) = zQ s (0, 0, 0, 0)) (i :
 Fin s) : (X : k⟦X⟧) ^ m ∣ (l9 (k := k) Q).mulVec (fun a => rC (Z a 0 : k) + rC (Z a 1 : k) * X) i
 := by
 rw[X_pow_dvd_iff];intro d hd;have d4:d<4:=by omega
 have he:(tV++m8).foldl (fun M (t:Fin 4×ℤ×ℤ)=>l5 (k:=k) Q t.1
   (rC (t.2.1:k)+rC (t.2.2:k)*X)*M) 1=l9 Q:=by
   simp[tV,m8,l9,sub_eq_add_neg]
 let v0:List m4:= .ofFn fun a=>(Z a 0,Z a 1,0,0)
 have tr a b q u:l0 (a++b) q u=l0 b q (l0 a q u):=by
  induction a generalizing u<;>simp[l0, *]
 rw[←he,yS (k:=k) Q (tV++m8) v0 _ (List.length_ofFn) (fun a e=>by
   simp only[v0,zV,h5,kE a.2,zN]
   rcases e with⟨_ | _ | _ | _ | _,_⟩<;>[skip;skip;skip;skip;omega]<;>
    (dsimp only[tU];rw[map_add,coeff_C,fF];simp[coeff_X])) i ⟨d,d4⟩]
 let ql (p:Fin 4):List (List ℤ):= .ofFn fun r=> .ofFn (Q p r)
 rw[tr,show l0 tV ql v0=vm from h1];set wf:=l0 m8 ql vm
 have hi:i.1<wf.length:=by
  have lw:=zA List.length hz;simp at lw;omega
 have h0:nC m wf[i.1]=(0,0,0,0):=by
  simpa[List.getElem?_eq_getElem hi] using zA (·[i.1]?) hz
 simp only[zV,r5 hi,zN]
 simp only[nC,Prod.mk.injEq] at h0;rcases h0 with⟨z0,z1,z2,z3⟩
 rcases d with _ | _ | _ | _ | _<;>[have z:=z0;have z:=z1;have z:=z2;have z:=z3;
  omega]<;>(simp only[hd,↓reduceIte] at z;simpa[tU] using zA (Int.cast:ℤ→k) z)
private def xF {r} (A B : Matrix (Fin r) (Fin r) ℤ) : List (List ℤ) :=
 .ofFn fun i=> .ofFn fun j=>((List.finRange r).map fun x=>A i x*B x j).sum
private lemma yI {r} {Q E : Matrix (Fin r) (Fin r) ℤ} {ev : Fin r → ℤ}
 (h : xF Q E = .ofFn fun i => .ofFn fun j => E i j * ev j) : Q * E = E * diagonal ev :=
 zF fun i j=>by
  simpa[xF,Matrix.mul_apply,Fin.sum_univ_def,diagonal_apply] using k4 (k4 h i) j
private lemma xG {s : ℕ} {A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ}
 (B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ)
 (h : xF A B = .ofFn fun i : Fin (s + 1) => .ofFn fun j : Fin (s + 1) =>
 if i = j then (2 : ℤ) else 0) : A.det ≠ 0:=fun z=>by
 have e:A*B=(2:ℤ)•1:=zF fun i j=>by
  simpa[xF,Matrix.mul_apply,Fin.sum_univ_def,Matrix.one_apply] using k4 (k4 h i) j
 have:=zA det e
 rw[mU,z,zero_mul,det_smul,fZ,det_one,mul_one] at this;exact pow_ne_zero (s+1) mM this.symm
private lemma yJ {s : ℕ} (Q E : aP ℤ s) (ev : Fin s → ℤ) (hE : E.det ≠ 0)
 (hQE : Q * E = E * diagonal ev) (d : k⟦X⟧) :
 (1 + d • Q.map (Int.cast : ℤ → k⟦X⟧)).det = ∏ i, (1 + (ev i : k⟦X⟧) * d) := by
 let φ:=hO k⟦X⟧;let Ek:=E.map φ
 have hEk:Ek.det≠0:=fun h=>hE<|(Int.cast_eq_zero (α:=k)).mp<|by
  simpa using zA b5 ((mP φ E).trans h)
 have hm:(1+d•Q.map (Int.cast:ℤ→k⟦X⟧))*Ek= Ek*diagonal fun i=>1+(ev i:k⟦X⟧)*d:=by
  have h1:Q.map (Int.cast:ℤ→k⟦X⟧)*Ek=Ek*diagonal fun i=>(ev i:k⟦X⟧):=
   (Matrix.map_mul.symm.trans (zA (Matrix.map · φ) hQE)).trans
    (by rw[Matrix.map_mul];congr 1;ext i j;by_cases h:i=j<;>simp[h,diagonal,φ])
  rw[kH,one_mul,Algebra.smul_mul_assoc,h1,←Algebra.mul_smul_comm]
  conv_lhs=>arg 1;rw[←mul_one Ek]
  rw[←kI];congr 1;ext i j;by_cases h:i=j<;>simp[h,diagonal,mul_comm]
 exact mul_right_cancel₀ hEk (by rw[←mU,hm,mU,det_diagonal,mul_comm])
private lemma yK {s : ℕ} (Q : Fin 4 → aP ℤ s) (a : ℕ) (hd : ∀ p d, (l5 (k := k) Q p d).det = (1 - d)
 ^ a * (1 + d) ^ 3) : (l9 (k := k) Q).det ≠ 0 ∧ psVal (l9 (k := k) Q).det = 6 * a := by
 have he:(l9 (k:=k) Q).det=X^(6*a)*((-1)^(2*a)*2^(4*a)* (2+X)^6*(-1+X)^(2*a)*(3-X)^6*(2-2*X)^12):=by
   simp only[l9,mU,hd];ring
 rw[he];obtain⟨p,q⟩:=i2 (pow_ne_zero (6*a) (mO (R:=k))) (u:=(-1)^(2*a)*
   2^(4*a)*(2+X)^6*(-1+X)^(2*a)*(3-X)^6*(2-2*X)^12) (by
   simp only[map_mul,map_pow,map_add,map_sub,map_neg,map_one,map_ofNat,constantCoeff_X];norm_num)
 exact⟨p,q.trans (cB (6*a))⟩
private def m5 : Fin 4 → Fin 4 → Fin 4 → ℤ
 | 1,0,0 => 1 | 0,2,0=>2 | 1,1,0 => -1 | 1,3,1=>1
 | 2,2,0 => 1 | 2,3,0 => -1 | 3,1,0=>1 | 3,3,1=>1 | _,_,_=>0
private def m3 : Fin 5 → Fin 5 → Fin 4 → ℤ
 | 0,2,0 => 1 | 0,3,0=>1 | 0,4,0 => -1 | 0,4,1 => -2 | 1,1,0=>1 | 1,2,1=>2 | 1,3,0 => -1
 | 2,1,0 => 1 | 2,3,0=>1 | 2,4,1=>4 | 3,0,0=>1 | 3,3,0 => -1 | 3,4,0 => -1 | 3,4,1 => -2
 | 4,3,0 => 1 | 4,4,0=>1 | _,_,_=>0
private def m7 {s} (Q : Fin 4 → aP ℤ s) (p : Fin 4) : List (List ℤ):= .ofFn fun i=> .ofFn (Q p i)
private def n1 : Fin 3 → List m4
 | 0 => [(-18,-15,7,3),(-9,6,-1,0),(18,9,-11,-1),(0,8,0,0)]
 | 1 => [(0,-36,6,8),(18,-3,-13,7),(0,0,0,6),(0,0,0,4)]
 | 2 => [(0,18,15,-7),(-18,-6,1,4),(0,18,-3,-7),(0,0,0,4)]
private lemma yT : l0 tV (m7 k8) (.ofFn fun a => (m5 a 1 0, m5 a 1 1, 0, 0)) = n1 0:=rfl
private lemma yU : l0 tV (m7 k8) (.ofFn fun a => (m5 a 2 0, m5 a 2 1, 0, 0)) = n1 1:=rfl
private lemma yV : l0 tV (m7 k8) (.ofFn fun a => (m5 a 3 0, m5 a 3 1, 0, 0)) = n1 2:=rfl
private lemma yW : (l0 m8 (m7 k8) (n1 0)).map (nC 1) = zQ 4 (0, 0, 0, 0):=rfl
private lemma yX : (l0 m8 (m7 k8) (n1 1)).map (nC 2) = zQ 4 (0, 0, 0, 0):=rfl
private lemma yY : (l0 m8 (m7 k8) (n1 2)).map (nC 3) = zQ 4 (0, 0, 0, 0):=rfl
private def m9 : Fin 4 → List m4
 | 0 => [(-3,0,7,-2),(3,-6,-3,2),(-6,12,-1,-4),(6,-12,-1,4),(0,-6,-1,4)]
 | 1 => [(0,-3,4,3),(0,3,-10,-3),(0,-6,11,2),(0,6,-23,4),(0,0,0,0)]
 | 2 => [(-6,-6,9,-2),(6,-6,-9,2),(6,0,-13,-2),(-6,0,-1,2),(0,6,1,2)]
 | 3 => [(-9,-12,-22,26),(9,-6,-2,2),(0,0,-12,-10),(0,0,12,-2),(0,0,0,-6)]
private lemma yZ : l0 tV (m7 l3) (.ofFn fun a => (m3 a 1 0, m3 a 1 1, 0, 0)) = m9 0:=rfl
private lemma j0 : l0 tV (m7 l3) (.ofFn fun a => (m3 a 2 0, m3 a 2 1, 0, 0)) = m9 1:=rfl
private lemma j4 : l0 tV (m7 l3) (.ofFn fun a => (m3 a 3 0, m3 a 3 1, 0, 0)) = m9 2:=rfl
private lemma j5 : l0 tV (m7 l3) (.ofFn fun a => (m3 a 4 0, m3 a 4 1, 0, 0)) = m9 3:=rfl
private lemma j6 : (l0 m8 (m7 l3) (m9 0)).map (nC 2) = zQ 5 (0, 0, 0, 0):=rfl
private lemma j7 : (l0 m8 (m7 l3) (m9 1)).map (nC 3) = zQ 5 (0, 0, 0, 0):=rfl
private lemma j8 : (l0 m8 (m7 l3) (m9 2)).map (nC 3) = zQ 5 (0, 0, 0, 0):=rfl
private lemma j9 : (l0 m8 (m7 l3) (m9 3)).map (nC 4) = zQ 5 (0, 0, 0, 0):=rfl
private lemma yL : (∀ n : ℤ, aT 1 (l9 (k := k) k8) n = if 0 ≤ n ∧ n ≤ 3 then 1 else 0) ∧ ![(0 : k),
 -1, 0, 1] ∈ aD 1 (l9 (k := k) k8) 1 ∧ ![(2 : k), 0, 1, 0] ∈ aD 1 (l9 (k := k) k8) 2 ∧ ![(0 : k), 0,
 -1, 0] ∈ aD 1 (l9 (k := k) k8) 3 := by
 let Z:aP k⟦X⟧ 4:=of fun a j=>rC (m5 a j 0:k)+rC (m5 a j 1:k)*X
 have hZ:(Z.map b5).det≠0:=by
  rw[show Z.map b5=(Int.castRingHom k).mapMatrix (of (m5 · · 0)) from zF fun _ _=>by simp[Z],←mP]
  exact Int.cast_ne_zero.mpr (xG (k3 [[0,2,0,2],[0,0,0,2],[1,0,0,0],[1,0,-2,0]]) rfl)
 have hdt:=yK (k:=k) k8 1 fun p d=>by
  let E:Fin 4→aP ℤ 4
   | 0=>k3 [[0,1,0,0],[0,0,1,0],[0,0,0,2],[1,0,0,1]]
   | 1=>k3 [[0,1,0,0],[0,0,2,-1],[1,0,1,0],[0,0,0,1]]
   | 2=>k3 [[0,2,-1,0],[1,1,0,0],[0,0,1,0],[0,0,0,1]]
   | 3=>k3 [[1,1,0,0],[0,2,0,0],[0,0,1,0],[0,0,0,1]]
  let B:Fin 4→aP ℤ 4
   | 0=>k3 [[0,0,-1,2],[2,0,0,0],[0,2,0,0],[0,0,1,0]]
   | 1=>k3 [[0,-1,2,-1],[2,0,0,0],[0,1,0,1],[0,0,0,2]]
   | 2=>k3 [[-1,2,-1,0],[1,0,1,0],[0,0,2,0],[0,0,0,2]]
   | 3=>k3 [[2,-1,0,0],[0,1,0,0],[0,0,2,0],[0,0,0,2]]
  rw[l5,yJ (k8 p) (E p) ![-1,1,1,1] (xG (B p) (by fin_cases p<;>rfl))
   (yI (by fin_cases p<;>rfl)) d,Fin.prod_univ_four];dsimp;ring
 have hdvd (i j:Fin 4):(X:k⟦X⟧)^(![0,1,2,3] j)∣(l9 (k:=k) k8*Z) i j:=by
  fin_cases j;· simp
  exacts[n6 k8 (m5 · 1) (n1 0) 1 (by omega) yT yW i,n6 k8 (m5 · 2) (n1 1) 2 (by omega) yU yX i,
   n6 k8 (m5 · 3) (n1 2) 3 (by omega) yV yY i]
 have hm:∀ (d:Fin 4) (v:Fin 4→k),(∀ a,fE (Z a d)=v a)→ v∈aD 1 (l9 (k:=k) k8) d.1:=fun d v hv=>
  (aX _ d.1 v).mpr ⟨(Z · d),funext hv,fun i=>by
   have:=hdvd i d;rwa[show(![0,1,2,3]:Fin 4→ℕ) d=d.1 by fin_cases d<;>rfl]
    at this⟩
 refine⟨fun n=>?_,hm 1 _ fun a=>by fin_cases a<;>simp[Z,m5],
  hm 2 _ fun a=>by fin_cases a<;>simp[Z,m5,map_ofNat],
  hm 3 _ fun a=>by fin_cases a<;>simp[Z,m5]⟩
 have hs:(∑ j:Fin 4,(![0,1,2,3]:Fin 4→ℕ) j)=6:=by simp[Fin.sum_univ_four]
 rw[gI ![0,1,2,3] hdt.1 hZ hdvd (hdt.2.trans hs.symm) n,card_filter,Fin.sum_univ_four]
 change(if(0:ℤ)=n then 1 else 0)+(if(1:ℤ)=n then 1 else 0)+
  (if(2:ℤ)=n then 1 else 0)+(if(3:ℤ)=n then 1 else 0)=_;split_ifs<;>omega
private lemma yM : (∀ n : ℤ, aT 1 (l9 (k := k) l3) n = if n = 0 ∨ n = 2 ∨ n = 4 then 1 else if n = 3
 then 2 else 0) ∧ ![(-1 : k), 0, 0, -1, 1] ∈ aD 1 (l9 (k := k) l3) 4 := by
 let Z:aP k⟦X⟧ 5:=of fun a j=>rC (m3 a j 0:k)+rC (m3 a j 1:k)*X
 have hZ:(Z.map b5).det≠0:=by
  rw[show Z.map b5=(Int.castRingHom k).mapMatrix (of (m3 · · 0)) from zF fun _ _=>by simp[Z],←mP]
  exact Int.cast_ne_zero.mpr
   (xG (k3 [[0,0,0,2,2],[0,1,1,0,0],[2,2,-2,0,2],[0,-1,1,0,0],[0,1,-1,0,2]]) rfl)
 have hdt:=yK (k:=k) l3 2 fun p d=>by
  let E:Fin 4→aP ℤ 5
   | 0=>k3 [[-1,0,1,0,0],[0,-1,0,1,0],[1,0,1,0,0],[0,1,0,1,0],[0,0,0,0,1]]
   | 1=>k3 [[1,0,-1,-1,-1],[0,0,2,0,0],[0,0,0,2,0],[0,-1,0,0,1],[0,1,0,0,1]]
   | 2=>k3 [[-1,0,1,0,0],[1,0,1,0,0],[0,-1,0,1,0],[0,1,0,1,0],[0,0,0,0,1]]
   | 3=>k3 [[1,0,-1,0,-1],[0,0,2,0,0],[0,1,0,-1,-1],[0,0,0,2,0],[0,0,0,0,2]]
  let B:Fin 4→aP ℤ 5
   | 0=>k3 [[-1,0,1,0,0],[0,-1,0,1,0],[1,0,1,0,0],[0,1,0,1,0],[0,0,0,0,2]]
   | 1=>k3 [[2,1,1,1,1],[0,0,0,-1,1],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,1]]
   | 2=>k3 [[-1,1,0,0,0],[0,0,-1,1,0],[1,1,0,0,0],[0,0,1,1,0],[0,0,0,0,2]]
   | 3=>k3 [[2,1,0,0,1],[0,0,2,1,1],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]]
  rw[l5,yJ (l3 p) (E p) ![-1,-1,1,1,1] (xG (B p) (by fin_cases p<;>rfl))
   (yI (by fin_cases p<;>rfl)) d,Fin.prod_univ_five];dsimp;ring
 have hdvd (i j:Fin 5):(X:k⟦X⟧)^(![0,2,3,3,4] j)∣(l9 (k:=k) l3*Z) i j:=by
  fin_cases j;· simp
  exacts[n6 l3 (m3 · 1) (m9 0) 2 (by omega) yZ j6 i,n6 l3 (m3 · 2) (m9 1) 3 (by omega) j0 j7 i,
   n6 l3 (m3 · 3) (m9 2) 3 (by omega) j4 j8 i,
   n6 l3 (m3 · 4) (m9 3) 4 (by omega) j5 j9 i]
 refine⟨fun n=>?_,(aX _ 4 _).mpr
  ⟨(Z · 4),funext fun a=>by fin_cases a<;>simp[aY,Z,m3],fun i=>hdvd i 4⟩⟩
 have hs:(∑ j:Fin 5,(![0,2,3,3,4]:Fin 5→ℕ) j)=12:=by simp[Fin.sum_univ_five]
 rw[gI ![0,2,3,3,4] hdt.1 hZ hdvd (hdt.2.trans hs.symm) n,card_filter,Fin.sum_univ_five]
 change(if(0:ℤ)=n then 1 else 0)+(if(2:ℤ)=n then 1 else 0)+(if(3:ℤ)=n then 1 else 0)
  +(if(3:ℤ)=n then 1 else 0)+(if(4:ℤ)=n then 1 else 0)=_;split_ifs<;>omega
private lemma q4 (P M : f6 k) [d8 k P.V] [d8 k M.V] (W : Submodule k M.V) (hW : uD M W) (d : iX 3 →₀
 ℕ) : (P.tensor M).jhMult (aK k d) = (P.tensor (M.subrep W hW)).jhMult (aK k d) + (P.tensor
 (M.quotRep W hW)).jhMult (aK k d) := by
 let idP:Hom P P:=⟨.id,fun _ _=>rfl⟩
 let ι:=rJ idP (⟨W.subtype,fun _ _=>rfl⟩:Hom (M.subrep W hW) M)
 let π:=rJ idP (⟨W.mkQ,fun _ _=>rfl⟩:Hom M (M.quotRep W hW))
 obtain⟨C,hC⟩:=Submodule.exists_isCompl W
 have hι : jG ι.1:=Function.LeftInverse.injective (g:=LinearMap.lTensor P.V
   (W.projectionOnto C hC)) fun z=>by
   change(LinearMap.lTensor P.V _∘ₗLinearMap.lTensor P.V W.subtype) z=z
   rw[←LinearMap.lTensor_comp,projectionOnto_comp_subtype,LinearMap.lTensor_id];rfl
 have hπ:=LinearMap.lTensor_surjective P.V W.mkQ_surjective
 have hk:fT ι.1=LinearMap.ker π.1:=
  (lTensor_exact P.V (LinearMap.exact_subtype_mkQ W) W.mkQ_surjective).linearMap_ker_eq.symm
 rw[aS _ _ (LinearMap.range ι.1) (by rintro a _ ⟨x,rfl⟩;exact⟨_,ι.2 a x⟩)
  (i3 d),bT (Iso.symm ⟨.ofInjective _ hι,fun a x=>zH (ι.2 a x)⟩) (.refl _),
  bT (M:=(P.tensor M).quotRep (LinearMap.range ι.1)
    fun a _ ⟨x,hx⟩=>hx▸⟨_,ι.2 a x⟩) (N:=P.tensor (M.quotRep W hW))
    ⟨(quotEquivOfEq _ _ hk).trans (π.1.quotKerEquivOfSurjective hπ),
    fun a q=>Submodule.Quotient.induction_on _ q fun x=>by exact π.2 a x⟩ (.refl _)]
private lemma xS (a b : iX 3 →₀ ℕ) : (aK k a).jhMult (aK k b) = if b = a then 1 else 0 := by
 rw[cE (i3 a)];by_cases h:b=a
 · subst h;exact(jW ⟨Iso.refl _⟩).trans (jW rfl).symm
 · rw[jP h];exact jP fun⟨e⟩=>h (bH (m:=3) aB ⟨e.symm⟩)
private lemma xT (P M : f6 k) [d8 k P.V] (hM : t6 k 3 M) (F : Finset (iX 3 →₀ ℕ))
 (hF : ∀ x, M.jhMult (aK k x) ≠ 0 → x ∈ F) (y : iX 3 →₀ ℕ) : (P.tensor M).jhMult (aK k y) =
 ∑ x ∈ F, M.jhMult (aK k x) * (P.tensor (aK k x)).jhMult (aK k y) := by
 generalize hn:finrank k M.V=n
 induction n using Nat.strong_induction_on generalizing M with | h n ih=>
 have:=hM.1;by_cases h0:n=0
 · have:=Module.finrank_zero_iff.mp (hn.trans h0)
   have:Subsingleton (P.tensor M).V:= .intro fun a b=>by
    have z (w:P.V⊗[k]M.V):w=0:=TensorProduct.induction_on w rfl
     (fun _ q=>by rw[Subsingleton.elim q 0,q0]) fun _ _ u v=>by simp[u,v]
    exact(z a).trans (z b).symm
   simp[bI _ (aK k y),fun x=>bI M (aK k x)]
 · have:=Module.nontrivial_of_finrank_pos (R:=k) (M:=M.V) (by omega)
   obtain⟨W,s,d,⟨e⟩,fp,ha⟩:=vF aB hM;have:=W.finrank_quotient_add_finrank
   rw[q4 P M W s y,bT (Iso.tensor (.refl P) e) (.refl _),
    ih _ (show finrank k (M.V⧸W)<n by omega) _ ((nL aB).quot_closed W s hM)
     (fun x hx=>hF x (by rw[ha x];omega)) rfl]
   simp_rw[ha,kH,dV,ite_mul,one_mul,zero_mul,lU F d,jW (hF d (by simp[ha]))]
private lemma n5 (a b c : ℕ) : aK k (wt3 a b c) = krRep k (krOfTriple k a b c) := by
 simp only[headRepJ];congr 1;simp[wt3,jOne,jTwo,jThree,zT]
private lemma q6 (G : Finset (iX 3 →₀ ℕ)) (Q : f6 k) (hQ : t6 k 3 Q) :
 ∑ d ∈ G, Q.jhMult (aK k d) * finrank k (aK k d).V ≤ finrank k Q.V := by
 classical obtain⟨F,_,hF⟩:=vG aB hQ
 rw[hF (F ∪ G) subset_union_left];exact sum_le_sum_of_subset subset_union_right
private lemma n9 (p q l : List (iX 3)) (b a : iX 3) (h : (b : ℤ) = a + 1) {d : iX 3 →₀ ℕ} (h1 : p ++
 q = stdSeq d) (h2 : p ++ b :: a :: q = l) : 1 ≤ (a3 k l).jhMult (aK k d) := by
 let ι:=wK (k:=k) p b a h q h1 h2;have:=Module.Finite.equiv (aV (k:=k) l).symm
 rw[aS _ _ (LinearMap.range ι.1) (by rintro x _ ⟨y,rfl⟩;exact⟨_,ι.2 x y⟩)
  (i3 d),bT (Iso.symm ⟨LinearEquiv.ofInjective _ (yC p b a h q
  h1 h2),fun x y=>zH (ι.2 x y)⟩) (Iso.refl _),show(a3 k (stdSeq d)).jhMult (aK k d)=1 from
   (yangianPBW k 3 aB).jh_diag d]
 omega
private lemma yN (d : iX 3 →₀ ℕ) (n : ℕ) (hn : (stdSeq d).length = n) (F : Finset (iX 3 →₀ ℕ)) (hm :
 ∀ x ∈ F, 1 ≤ (a3 k (stdSeq d)).jhMult (aK k x)) (hs : ∑ x ∈ F, finrank k (aK k x).V = 2 ^ n) (y :
 iX 3 →₀ ℕ) : (a3 k (stdSeq d)).jhMult (aK k y) = if y ∈ F then 1 else 0 := by
 let M:=a3 k (stdSeq d);have hf:finrank k M.V=2^n:=by simp[M,(aV _).finrank_eq,hn]
 have fp (x:iX 3→₀ ℕ):0<finrank k (aK k x).V:=by
  have:d8 k (aK k x).V:=(nL (k:=k) aB).1 _ ((t5 k 3 aB).head_in_C x).1
  have:Nontrivial (aK k x).V:=(i3 x).1;exact finrank_pos
 have lb {x} (h:x∈F):=by simpa using Nat.mul_le_mul_right (finrank k (aK k x).V) (hm x h)
 have ub:=hf▸q6 (insert y F) M (nM aB _);have:=fp y;split_ifs with h
 · rw[insert_eq_of_mem h,←add_sum_erase _ _ h] at ub;rw[←add_sum_erase _ _ h] at hs
   have:=sum_le_sum (s:=F.erase y) fun x hx=>lb (mem_of_mem_erase hx);nlinarith[hm y h]
 · rw[lP h] at ub;have:=sum_le_sum fun x hx=>lb hx;nlinarith
private lemma xH (d' : iX 3 →₀ ℕ) : (a3 k (stdSeq (wt3 0 1 2))).jhMult (aK k d') =
 if d' = wt3 0 1 2 ∨ d' = wt3 0 0 1 then 1 else 0 := by
 have sb:=gP;dsimp only at sb
 simpa using yN (wt3 0 1 2) 3 (by simp[sb.2.2.2.2.2.2.2.1]) {wt3 0 1 2,wt3 0 0 1}
  (fun x hx=>by
    simp only[lH,lI] at hx;rcases hx with rfl | rfl
    · exact((t5 k 3 aB).jh_diag _).ge
    · exact n9 [s9] [] _ s9 f9 rfl sb.2.2.2.1.symm sb.2.2.2.2.2.2.2.1.symm)
  (by rw[r2 (by simp[bK]),g4,g4];rfl) d'
private lemma n7 (y : iX 3 →₀ ℕ) : (a3 k (stdSeq (wt3 1 2 2))).jhMult (aK k y) = if y = wt3 1 2 2 ∨
 y = wt3 0 1 2 ∨ y = wt3 1 0 0 then 1 else if y = wt3 1 1 1 ∨ y = wt3 0 0 1 then 2 else 0 := by
 let S0:=resonantSpec3 k;let J3:=yangianGen k s9;have:d8 k J3.V:= .pi
 have sb:=gP;dsimp only at sb;have v3:J3=sM k k 1 2:=by simp[J3,yangianGen,fundRep,jThree]
 have pr {a n} (h:(a4 k aB S0).qClass (stdSeq a)=rS a 1+rS (wt3 0 0 0) (r9 n)) (z:a≠wt3 0 0 0)
  x:(a3 k (stdSeq a)).jhMult (aK k x)=if x=a∨x=wt3 0 0 0 then 1 else 0:=by
  rw[wY (S:=S0),h];by_cases u:x=a;· subst u;simp[z.symm,yH]
  by_cases v:x=wt3 0 0 0;· subst v;simp[z,wX]
  simp[u,v,rS]
 have j1:=pr (fU S0).1 (by simp[bK]);have j2:=pr (fU S0).2.2.1 (by simp[bK])
 have j4 x:(a3 k (stdSeq (wt3 1 2 1))).jhMult (aK k x)=
  if x=wt3 1 2 1∨x=wt3 0 1 1∨x=wt3 1 1 0 then 1 else if x=wt3 0 0 0 then 2 else 0:=by
  rw[wY (S:=S0),qClass_m121_universal S0]
  by_cases h:x∈({wt3 1 2 1,wt3 0 1 1,wt3 1 1 0,wt3 0 0 0}:Finset _)
  · simp only[lH,lI] at h;rcases h with rfl|rfl|rfl|rfl<;>simp[bK,yH,wX]
  · simp only[lH,lI,not_or] at h;rcases h with⟨a,b,c,e⟩
    simp[a,b,c,e]
 have t4 x:(J3.tensor (aK k (wt3 0 0 0))).jhMult (aK k x)=if x=wt3 0 0 1 then 1 else 0:=by
  rw[←xS (k:=k) (wt3 0 0 1) x,n5 0 0 0,n5 0 0 1,v3];rfl
 have sp d a b (hd:stdSeq d=s9::stdSeq a) (na:a≠wt3 0 0 0)
  (ha:∀ x,(a3 k (stdSeq a)).jhMult (aK k x)=if x=a∨x=wt3 0 0 0 then 1 else 0) (nb:b≠wt3 0 0 1)
  (nd:d≠wt3 0 0 1) (hm:(a3 k (stdSeq d)).jhMult (aK k y)=if y=d∨y=b∨y=wt3 0 0 1 then 1 else 0):
  (J3.tensor (aK k a)).jhMult (aK k y)=if y=d∨y=b then 1 else 0:=by
  rw[show a3 k (stdSeq d)=J3.tensor (a3 k (stdSeq a)) by rw[hd];rfl,
   xT J3 _ (nM aB _) {a,wt3 0 0 0} (fun x h=>by by_contra o;simp_all) y,r2 na,ha,ha,t4]
   at hm
  by_cases c:y=wt3 0 0 1;· subst c;simp[nd.symm,nb.symm] at hm ⊢;omega
  simpa[c] using hm
 have t2:(J3.tensor (aK k (wt3 0 1 1))).jhMult (aK k y)=if y=wt3 0 1 2 then 1 else 0:=by
  simpa using sp (wt3 0 1 2) (wt3 0 1 1) (wt3 0 1 2) (by rw[sb.2.2.2.2.2.2.2.1,sb.2.2.2.2.2.1])
   (by simp[bK]) j2 (by simp[bK]) (by simp[bK]) (by simpa using xH (k:=k) y)
 have t3:=sp (wt3 1 1 1) (wt3 1 1 0) (wt3 1 0 0) (by rw[sb.2.2.2.2.2.2.1,sb.2.2.2.2.1])
  (by simp[bK]) j1 (by simp[bK]) (by simp[bK]) (by
   simpa[or_assoc] using yN (k:=k) (wt3 1 1 1) 3 (by simp[sb.2.2.2.2.2.2.1])
    {wt3 1 1 1,wt3 1 0 0,wt3 0 0 1} (fun x h=>by
     simp only[lH,lI] at h;rcases h with rfl|rfl|rfl
     · exact((t5 k 3 aB).jh_diag _).ge
     · exact n9 [] [g9] _ s9 f9 rfl sb.2.1.symm sb.2.2.2.2.2.2.1.symm
     · exact n9 [s9] [] _ f9 g9 rfl sb.2.2.2.1.symm sb.2.2.2.2.2.2.1.symm)
    (by simp[bK,g4];rfl) y)
 have t1:(J3.tensor (aK k (wt3 1 2 1))).jhMult (aK k y)=if y=wt3 1 2 2∨y=wt3 1 1 1 then 1 else 0:=by
  let w3:=sM k k 3 (0:k);have:d8 k w3.V:= .pi
  obtain⟨ec⟩:=jM (k:=k) 1 1 2 (⟨1,aB⟩,2) (by simp[krOfTriple]) (⟨3,by omega⟩,0)
   (by simp[krOfTriple])
  rw[bT (N:=w3.tensor (a3 k (stdSeq (wt3 0 1 1)))) (by
    rw[n5 1 2 1,show krOfTriple k 1 2 1=[(⟨3,by omega⟩,0),(⟨1,aB⟩,1)] from rfl,
     sb.2.2.2.2.2.1,v3];dsimp only[a3,sC,tC,ofList,krRep,s9]
    rw[show yangianGen k jThree=sM k k 1 2 from v3,
     show yangianGen k f9=spinRep k k 1 1 by simp[yangianGen,fundRep,f9,jTwo]]
    exact((cX _ w3 _).symm.trans (.tensor ec (.refl _))).trans (cX w3 _ _)) (.refl _),
   xT w3 _ (nM aB _) {wt3 0 1 1,wt3 0 0 0} (fun x h=>by by_contra o;simp_all) y,
   r2 (by simp[bK]),j2,j2,n5 0 1 1,n5 0 0 0,
   show w3.tensor (krRep k (krOfTriple k 0 1 1))=aK k (wt3 1 2 2) from (n5 1 2 2).symm,
   show w3.tensor (krRep k (krOfTriple k 0 0 0))=aK k (wt3 1 1 1) from (n5 1 1 1).symm,xS,xS]
  by_cases a:y=wt3 1 2 2<;>by_cases b:y=wt3 1 1 1<;>simp_all[bK]
 rw[show a3 k (stdSeq (wt3 1 2 2))=J3.tensor (a3 k (stdSeq (wt3 1 2 1))) by
   rw[sb.2.2.2.2.2.2.2.2.2.2,sb.2.2.2.2.2.2.2.2.2.1];rfl,
  xT _ _ (nM aB _) {wt3 1 2 1,wt3 0 1 1,wt3 1 1 0,wt3 0 0 0} (fun x h=>by
   by_contra o;simp only[lH,lI,not_or] at o;rcases o with⟨a,b,c,e⟩
   simp[j4,a,b,c,e] at h) y,lP (by simp[bK]),lP (by simp[bK]),
  r2 (by simp[bK])]
 simp only[j4,bK,↓reduceIte,t1,t2,t3,t4]
 by_cases h:y∈({wt3 1 2 2,wt3 0 1 2,wt3 1 0 0,wt3 1 1 1,wt3 0 0 1}:Finset _)
 · simp only[lH,lI] at h;rcases h with rfl|rfl|rfl|rfl|rfl<;>simp[bK]
 · simp only[lH,lI,not_or] at h;rcases h with⟨a,b,c,e,f⟩;simp[a,b,c,e,f]
private lemma q7 (S : hY k 3) (d : iX 3 →₀ ℕ) {r : ℕ} (hl : (stdSeq d).length = r) {A : Matrix (Fin
 (2 ^ r)) (Fin (2 ^ r)) k⟦X⟧} (hA : aN S r (stdSeq d) (costdSeq d) A) (n : ℤ) : ((a4 k aB
 S).jantzenFil (stdSeq d) n).map (rU S (stdSeq d)).1 = aD 1 (A.reindex (kY (zA (2 ^ ·) hl.symm)) (kY
 (zA (2 ^ ·) hl.symm))) n :=
 aI aB S _ (by rw[bB aB];exact gW aB S _) (by
    rw[bB aB];generalize (stdSeq d).length=L at hl;subst hl
    simpa using aW aB S hA) n
omit [Field k] [CharZero k] in
private lemma wG {R : Type*} [Zero R] {x y : ℕ} (U : aP R x) (V : aP R y) (r c : Fin (x + y)) :
 bS U V r c = if h : r.1 < x ∧ c.1 < x then U ⟨r.1, h.1⟩ ⟨c.1, h.2⟩
 else if h : x ≤ r.1 ∧ x ≤ c.1 then V ⟨r.1 - x, by omega⟩ ⟨c.1 - x, by omega⟩ else 0 := by
 have e {z} (i:Fin (x+z)):finSumFinEquiv.symm i=if h:i.1<x then .inl ⟨i.1,h⟩
  else .inr ⟨i.1-x,by omega⟩:=finSumFinEquiv.injective
   (if h:i.1<x then by rw[kE h];ext;simp else by rw[kD h];ext;simp;omega)
 dsimp only[bS,reindex_apply,submatrix_apply];rw[e r,e c];split_ifs<;>simp_all<;>omega
omit [Field k] [CharZero k] in
private lemma wH {T : Type*} [CommRing T] (d : T) (q : Bool) : (of fun i j:Fin 8=>(if i=j then 1
 else 0)+(1+d)* if (if q then (![0,1,4,5,2,3,6,7]:Fin 8→Fin 8) i else (![0,2,1,3,4,6,5,7]:Fin 8→Fin
 8) i)=j then 1 else 0).det=d^2*(2+d)^6 := by
 let b2:aP T 2:=!![1,1+d;1+d,1];let b8:=bS (bS b2 b2) ((2+d)•(1:aP T 4))
 let f:Fin 8→Fin 8:=if q then ![2,4,3,5,0,1,6,7] else ![1,2,5,6,0,3,4,7]
 let g:Fin 8→Fin 8:=if q then ![4,5,0,2,1,3,6,7] else ![4,0,1,5,6,2,3,7]
 let s:Fin 8→Fin 8:=if q then ![0,1,4,5,2,3,6,7] else ![0,2,1,3,4,6,5,7]
 let e:Equiv.Perm (Fin 8):=⟨f,g,fun i=>by cases q<;>fin_cases i<;>rfl,
  fun i=>by cases q<;>fin_cases i<;>rfl⟩
 let M0:=of fun i j:Fin 8=>(if i=j then 1 else 0)+(1+d)*if s i=j then 1 else 0
 refine(zA Matrix.det (zF fun _ _=>by cases q<;>rfl)).trans<|
  (det_reindex_self e.symm M0).symm.trans ?_
 rw[show reindex e.symm e.symm M0=b8 from zF fun i j=>by
   have e2:=zA (fun p:ℤ×ℤ=>(p.1:T)+p.2*d) (k4 (k4 (f:=fun x:Fin 8=>List.ofFn fun y:Fin 8=>
    if x.1<4∧y.1<4 then if x.1<2∧y.1<2∨2≤x.1∧2≤y.1 then if x.1=y.1 then ((1,0):ℤ×ℤ) else (1,1)
     else (0,0) else if 4≤x.1∧4≤y.1∧x.1=y.1 then (2,1) else (0,0))
    (g:=fun x=>List.ofFn fun y=>let c:ℤ:=if s (f x)=f y then 1 else 0
     ((if f x=f y then 1 else 0)+c,c)) (by cases q<;>rfl) i) j)
   have b2v (u w:Fin 2):b2 u w=if u.1=w.1 then 1 else 1+d:=by fin_cases u<;>fin_cases w<;>rfl
   symm;refine((wG (bS b2 b2) ((2+d)•(1:aP T 4)) i j).trans ?_).trans (e2.trans (by
    change _=(if f i=f j then 1 else 0)+(1+d)*if s (f i)=f j then 1 else 0
    split_ifs<;>push_cast<;>ring1))
   by_cases h1:i.1<4∧j.1<4
   · rw[kE h1,jW h1,wG];dsimp only
     by_cases h2:i.1<2∧j.1<2
     · rw[kE h2,jW (.inl h2),b2v];by_cases a:i.1=j.1<;>simp[a]
     · rw[kD h2];by_cases h3 : 2 ≤ i.1∧2 ≤ j.1
       · rw[kE h3,jW (.inr h3),b2v];dsimp only
         by_cases a:i.1=j.1
         · rw[jW (by omega),jW a];simp
         · rw[jP (by omega),jP a];simp
       · rw[kD h3,jP (by omega)];simp
   · rw[kD h1,jP h1];by_cases h4 : 4 ≤ i.1∧4 ≤ j.1
     · rw[kE h4,kZ,one_apply,a9];simp only[c8]
       by_cases a:i.1=j.1
       · rw[jW (by omega),jW ⟨h4.1,h4.2,a⟩];push_cast;ring1
       · rw[jP (by omega),jP fun w=>a w.2.2];simp
     · rw[kD h4,jP fun w=>h4 ⟨w.1,w.2.1⟩];simp]
 simp only[b8,bS,b2,det_reindex_self,det_fromBlocks_zero₁₂,det_fin_two_of,det_smul,det_one,fZ];ring1
private lemma q8 (S : hY k 3) : (a4 k aB S).qClass (stdSeq (wt3 0 1 2)) = rS (wt3 0 1 2) 1 +
 rS (wt3 0 0 1) (r9 (4 * psVal (S.shift s9 - S.shift f9))) := by
 let δ:=S.shift s9-S.shift f9;set v:=psVal δ;have hδ:=S.adj_ne f9 s9 rfl
 have hs:=gP.2.2.2.2.2.2.2.1
 have hd:t8 S s9-t8 S f9=1+δ:=by
  simp[DeformSpec.param,δ,f9,jTwo,jThree,map_ofNat];ring
 let R p (hp:p+1<3):=aL S 3 p hp s9 f9;let A:aP k⟦X⟧ 8:=R 0 (by omega)*R 1 (by omega)
 have hL:=rK S hs (A:=A) (by
   simpa[one_mul,A,R] using aN.step [s9] s9 f9 [] _ rfl (by simp[f9,jTwo,
     jThree]) _ (aN.step [] s9 f9 [s9] _ rfl (by simp[f9,jTwo,jThree]) (1:aP k⟦X⟧ 8)
      (.refl 3 _ rfl)))
 have sw p (hp:p+1<3) (i:Fin 8):aG 3 p hp i=
  if p=0 then ![0,1,4,5,2,3,6,7] i else ![0,2,1,3,4,6,5,7] i:=by
  refine kF ((xM p hp i).trans ?_)
  rcases(show p=0∨p=1 by omega) with rfl | rfl<;>fin_cases i<;>rfl
 let f:=aH (k:=k) [s9] s9 f9 rfl []
 obtain⟨fi,fh⟩:=aO (k:=k) [s9] s9 f9 rfl []
 obtain⟨t,ht,gn⟩:=hL.2 (2*v) gP.2.2.2.1 f fi (by
   let x:Fin 8→k⟦X⟧:=![0,1+δ,-1,0,-δ,0,0,0]
   rw[show(2*(v:ℤ))=(2*v:ℕ) by omega,aX]
   have d2:(X:k⟦X⟧)^(2*v)∣δ*δ:=by
    rw[two_mul,pow_add];exact mul_dvd_mul ((bF v).mpr (.inr aB)) ((bF v).mpr (.inr aB))
   refine⟨x,funext fun i=>by
    have e:=zB fh i;dsimp only[List.cons_append,List.nil_append] at e
    change fE (x i)=_;rw[e];fin_cases i<;>simp[x,δ,S.const_zero],fun i=>dvd_trans d2 ?_⟩
   rw[←zS,show(R 1 _).mulVec x= ![0,0,δ*(2+δ),0,-(δ*(2+δ)),0,0,0] from
    funext fun a=>by rw[wW,hd];fin_cases a<;>simp[x,sw]<;>ring,wW,hd]
   fin_cases i<;>(simp only[sw,↓reduceIte];dsimp)
   exacts[⟨0,by ring⟩,⟨0,by ring⟩,⟨-(2+δ),by ring⟩,⟨0,by ring⟩,⟨2+δ,by ring⟩,⟨0,by ring⟩,
    ⟨0,by ring⟩,⟨0,by ring⟩])
 have dr p (hp:p+1<3):(R p hp).det=δ^2*(2+δ)^6:=(zA Matrix.det (zF fun i j=>by
  rcases(show p=0∨p=1 by omega) with rfl|rfl<;>simp[R,aL,hd,one_apply,aU,sw,eq_comm])).trans
  (wH δ (p==0))
 have da:A.det=δ^4*(2+δ)^12:=by simp only[A,mU,dr];ring1
 obtain⟨an,av⟩:=i2 (pow_ne_zero 4 hδ) (u:=(2+δ)^12) (by simp[δ,S.const_zero,map_ofNat])
 rw[←da] at an av;rw[show psVal (δ^4)=4*v by
  have:psVal (δ^2)=2*v:=by rw[sq,eK hδ hδ];change v+v=2*v;omega
  rw[show 4=2+2 from rfl,pow_add,eK (pow_ne_zero 2 hδ) (pow_ne_zero 2 hδ),this];omega] at av
 lift t to ℕ using by omega
 cases(show t=2*v by
  have m1:t*aT 1 A t≤4*v:=av▸cM an (max t (4*v)) (by omega)▸single_le_sum
   (f:=fun r:ℕ=>r*aT 1 A r) (fun _ _=>Nat.zero_le _) (mem_range.mpr (by omega))
  have fr:=hL.1 t {wt3 0 1 2,wt3 0 0 1} fun x h=>Classical.byContradiction fun o=>
   h (xA (by rw[bB aB];simp[xH,not_or.mp (by simpa using o)]) t)
  have:=fK gn;rw[r2 (by simp[bK]),show finrank k (aK k (wt3 0 0 1)).V=2
   from g4 0 0 1] at fr;have:=Nat.mul_le_mul_left t (show 2≤aT 1 A t by omega);omega)
 refine zG fun x=>?_;rcases eq_or_ne x (wt3 0 1 2) with rfl|c1;· exact(cJ aB S _).1.trans (by
  simp[bK])
 rcases eq_or_ne x (wt3 0 0 1) with rfl|c2
 · simpa[bK,Nat.cast_mul,←mul_assoc] using xB (bB aB _) ((2*v:ℕ):ℤ) (by simp[xH]) (by omega)
 rcases bL aB S (stdSeq (wt3 0 1 2)) with⟨_,K,u,b⟩
 rw[a8 aB S _ x u b,eV fun n _=>by
  simp[xA (S:=S) (d':=x) (by rw[bB aB,xH (k:=k)];simp[c1,c2]) n]]
 simp[rS,Ne.symm c1,Ne.symm c2]
private def n8 (i : Fin 32) : ℕ:=i.1 % 2+i.1/2 % 2+i.1/4 % 2+i.1/8 % 2+i.1/16 % 2
private def nE (i : Fin 32) (j : Fin 4) : ℤ:=if n8 i=2 then(if i.1 % 2=1 then i9 1 j else 0)+
 (if i.1/2 % 2=1 then i9 2 j else 0)+(if i.1/4 % 2=1 then i9 4 j else 0)+
 (if i.1/8 % 2=1 then i9 8 j else 0)+(if i.1/16 % 2=1 then i9 16 j else 0) else 0
private def jO : aP ℤ 32:=fun i j=>
 let x:=i.1;let y:=j.1
 if y<6 then if n8 i=y then 1 else 0 else if y<10 then i9 i (Fin.ofNat 4 (y-6))
 else if y<14 then nE i (Fin.ofNat 4 (y-10))
 else if y<18 then nE (Fin.ofNat 32 (31-x)) (Fin.ofNat 4 (y-14))
 else if y<22 then i9 (Fin.ofNat 32 (31-x)) (Fin.ofNat 4 (y-18))
 else if y<27 then l4 i (Fin.ofNat 5 (y-22))
 else l4 (Fin.ofNat 32 (31-x)) (Fin.ofNat 5 (y-27))
omit [Field k] [CharZero k] in
private lemma wP :
 let g {r} (rs cs:Fin r→Fin 32) (A:List (List ℤ)) (c:ℤ):=
  jG cs ∧ ((List.ofFn fun a=>List.ofFn fun j:Fin 32=>
   if ((List.ofFn fun d=>(cs d).1).any (· == j.1)) then 0 else jO (rs a) j)=zQ r (zQ 32 0)) ∧
  ∃ B, (List.ofFn fun d=>List.ofFn fun a=>jO (rs a) (cs d))=B ∧
   (A.map fun u=>B.map fun w=>(u.zipWith (· * ·) w).sum)=
    (List.range r).map fun i=>(List.range r).map fun j=>if i=j then c else 0
 let A1:=[[1,1,1,1,1],[4,-1,-1,-1,-1],[3,3,-2,-2,-2],[2,2,2,-3,-3],[1,1,1,1,-4]]
 let A2:=[[3,3,3,3,3,3,3,3,3,3],[6,6,-4,6,-4,-4,6,-4,-4,-4],[12,2,2,2,2,-8,2,2,-8,-8],
  [8,8,8,-2,-2,-2,-2,-2,-2,-12],[4,4,4,4,4,4,-6,-6,-6,-6],[-5,5,-5,-5,15,-5,5,-5,5,-5],
  [5,-5,-5,-5,-5,15,5,5,-5,-5],[-5,5,-5,5,-5,5,-5,15,-5,-5],[5,-5,-5,5,5,-5,-5,-5,15,-5],
  [5,5,5,-5,-5,-5,-5,-5,-5,15]]
 g (![1,2,4,8,16]:Fin 5→_) ![1,6,7,8,9] A1 5 ∧ g (![30,29,27,23,15]:Fin 5→_) ![4,18,19,20,21] A1 5 ∧
 g (![3,5,6,9,10,12,17,18,20,24]:Fin 10→_) ![2,10,11,12,13,22,23,24,25,26] A2 30 ∧
 g (![28,26,25,22,21,19,14,13,11,7]:Fin 10→_) ![3,14,15,16,17,27,28,29,30,31] A2 30 := by
 let B1:=[[1,1,1,1,1],[1,-1,0,0,0],[0,1,-1,0,0],[0,0,1,-1,0],[0,0,0,1,-1]]
 let B2:=[[1,1,1,1,1,1,1,1,1,1],[0,1,-1,1,-1,0,1,-1,0,0],[1,-1,0,0,1,-1,0,1,-1,0],
  [0,1,1,-1,-1,0,0,0,1,-1],[0,0,0,1,1,1,-1,-1,-1,0],[0,1,-1,-1,1,0,0,0,0,0],
  [1,0,-1,-1,0,1,0,0,0,0],[0,1,-1,0,0,0,-1,1,0,0],[1,0,-1,0,0,0,-1,0,1,0],[1,1,-1,-1,0,0,-1,0,0,1]]
 have ci {r} (cs:Fin r→Fin 32) (h:(List.ofFn fun a=>List.ofFn fun b=>
  if (cs a).1=(cs b).1 then a.1-b.1+(b.1-a.1) else 0)=
  List.ofFn fun _=>List.ofFn fun _=>0):jG cs:=fun x y e=>
  kF (by have:=k4 (k4 h x) y;rw[jW (zA Fin.val e)] at this;omega)
 exact⟨⟨ci _ rfl,rfl,B1,rfl,rfl⟩,⟨ci _ rfl,rfl,B1,rfl,rfl⟩,⟨ci _ rfl,rfl,B2,rfl,rfl⟩,
  ⟨ci _ rfl,rfl,B2,rfl,rfl⟩⟩
private lemma oH : IsUnit (jO.map (Int.cast : ℤ → k)) := by
 refine(jJ _).mpr (Ne.isUnit fun d0=>?_)
 obtain⟨v,v0,hv⟩:=exists_mulVec_eq_zero_iff.mpr d0
 have zr i:∑ j,(jO i j:k)*v j=0:=by simpa[mulVec,dotProduct] using zB hv i
 have bk {r} {rs cs:Fin r→Fin 32} {A:List (List ℤ)} {c:ℤ} (hc:(c:k)≠0)
  (w:jG cs∧((List.ofFn fun a=>List.ofFn fun j:Fin 32=>
   if ((List.ofFn fun d=>(cs d).1).any (· == j.1)) then 0 else jO (rs a) j)=zQ r (zQ 32 0))∧
   ∃ B,(List.ofFn fun d=>List.ofFn fun a=>jO (rs a) (cs d))=B∧
   (A.map fun u=>B.map fun w=>(u.zipWith (· * ·) w).sum)=
    (List.range r).map fun i=>(List.range r).map fun j=>if i=j then c else 0) (b:Fin r):v (cs b)=0:=
  by
  rcases w with⟨ci,hz,BT,hB,hm⟩
  have hs a:∑ d,(jO (rs a) (cs d):k)*v (cs d)=0:=by
   rw[←sum_image (f:=fun j=>(jO (rs a) j:k)*v j) (fun _ _ _ _ e=>ci e),
    sum_subset (subset_univ _) fun j _ h=>by
     have e:=zA (fun M:List (List ℤ)=>(M.getD a.1 []).getD j.1 0) hz
     simp only[zV,h5,List.getElem?_replicate,a.2,j.2,↓reduceIte,dite_true,zN] at e
     rw[jP fun q=>let⟨_,h1,h2⟩:=List.any_eq_true.mp q;let⟨d,hd⟩:=List.mem_ofFn.mp h1
      h (mem_image.mpr ⟨d,lM _,kF (hd.trans (beq_iff_eq.mp h2))⟩)] at e;simp[e]]
   exact zr (rs a)
  have zf:∀ (u:List ℤ) n (f:Fin n→ℤ),(u.zipWith (· * ·) (.ofFn f)).sum=∑ a,u.getD a.1 0*f a:=by
   intro u n;induction n generalizing u with | zero=>simp | succ _ ih=>
    intro _;cases u<;>simp[List.ofFn_succ,Fin.sum_univ_succ,ih]
  have ed d:∑ a,(((A.getD b.1 []).getD a.1 0:ℤ):k)*(jO (rs a) (cs d):k)=if b=d then c else 0:=by
   have e:=zA (fun M:List (List ℤ)=>(M.getD b.1 []).getD d.1 0) hm;rw[←hB] at e
   simp only[zV,nW,List.getElem?_range b.2,List.getElem?_range d.2,mZ,zN] at e
   cases ha:A[b.1]? with
   | none=>
    have h0:(0:ℤ)=c:=by
     simpa only[zV,nW,List.getElem?_range b.2,ha,Option.map_none,Option.getD_none,
      List.getElem?_nil,mZ,zN,↓reduceIte] using
      zA (fun M:List (List ℤ)=>(M.getD b.1 []).getD b.1 0) hm
    exact absurd (by exact_mod_cast h0.symm) hc
   | some u=>simp only[ha,mZ,zN,nW,h5,kE d.2,zf,←c8] at e ⊢
             rw[show A.getD b.1 []=u by simp[ha]];exact_mod_cast e
  have h1:∑ a,(((A.getD b.1 []).getD a.1 0:ℤ):k)*∑ d,(jO (rs a) (cs d):k)*v (cs d)=(c:k)*v (cs b):=
   by simp_rw[mul_sum,←aJ];rw[lT];simp_rw[←sum_mul,ed];simp
  exact(mul_eq_zero.mp (by simpa[hs] using h1.symm)).resolve_left hc
 have sg i c (e:jO i c=1) (h:(List.ofFn fun y:Fin 32=>if y=c then 0 else jO i y)=zQ 32 0):v c=0:=by
  have z:=zr i;rw[dZ c (fun j _ w=>by
   have:=k4 (h.trans (List.ofFn_const 32 0).symm) j;simp[if_neg w] at this
   simp[this]) (by simp)] at z
  simpa[e] using z
 rcases wP with⟨g1,g4,g2,g3⟩
 have z1:=bk (by norm_num) g1;have z4:=bk (by norm_num) g4
 have z2:=bk (by norm_num) g2;have z3:=bk (by norm_num) g3
 refine v0 (funext fun⟨n,hn⟩=>?_);interval_cases n
 exacts[sg 0 0 rfl rfl,z1 0,z2 0,z3 0,z4 0,sg 31 5 rfl rfl,z1 1,z1 2,z1 3,z1 4,z2 1,z2 2,z2 3,z2 4,
  z3 1,z3 2,z3 3,z3 4,z4 1,z4 2,z4 3,z4 4,z2 5,z2 6,z2 7,z2 8,z2 9,z3 5,z3 6,z3 7,z3 8,z3 9]
private lemma q9 {m : ℕ} (hm : m ≤ 3) (S₀ S : hY k m) {w : k⟦X⟧} (hw : w ≠ 0)
 (hv : psVal w = 1) (hd : ∀ i j, t8 S i - t8 S j = subst w (t8 S₀ i - t8 S₀ j))
 (ε : List (s6 m)) : (yangianDeform hm S).qClass ε = (yangianDeform hm S₀).qClass ε := by
 have hs:HasSubst w:=HasSubst.of_constantCoeff_zero' (by
   obtain⟨u,hu⟩:=cV hw;rw[hu,hv,pow_one,map_mul,constantCoeff_X,mul_zero])
 have hdm:∀ {n l₁ l₂} {A:Matrix (Fin (2^n)) (Fin (2^n)) k⟦X⟧},
  aN S₀ n l₁ l₂ A→aN S n l₁ l₂ (A.map (subst w)):=by
  intro n l₁ l₂ A h;induction h with
  | refl l hl=>
   rw[show(1:Matrix _ _ k⟦X⟧).map (subst w)=1 from
    zF fun a b=>by by_cases e:a=b<;>simp[e,one_apply,←coe_substAlgHom hs]]
   exact aN.refl (S:=S) n l hl
  | step pre i j post l₃ h1 hji A' _ ih=>
   have hR:(aL S₀ n pre.length (by rw[←h1];simp) i j).map (subst w)=
    aL S n pre.length (by rw[←h1];simp) i j:=zF fun a b=>by
    rw[lA,←n0 hs];simp only[aL,aU,Matrix.add_apply,kZ,of_apply,one_apply,a9,map_add,map_mul,
     n0 hs,hd i j];split_ifs<;>simp[←coe_substAlgHom hs]
   rw[←n0 hs,Matrix.map_mul,n0 hs,hR];exact aN.step (S:=S) pre i j post l₃ h1 hji _ ih
 rcases d7 hm S₀ ε with⟨A₁,A₂,d₁,d₂,_,_⟩
 have h1:=aI hm S ε (aW hm S (hdm d₁)) (aW hm S (hdm d₂))
 have h2:=aI hm S₀ ε (aW hm S₀ d₁) (aW hm S₀ d₂)
 have hms:∀ n,aD (A₁.map (subst w)) (A₂.map (subst w)) n=aD A₁ A₂ n:=fun n=>by
  rcases aW hm S₀ d₁ with⟨_,_,_,_,u1,_⟩
  rcases aW hm S₀ d₂ with⟨_,_,_,_,u2,_⟩
  simpa[hv,cG,Int.ediv_one] using lJ hw (hv▸Nat.one_pos) u1 u2 n
 let e:=(rI S ε).trans (rI S₀ ε).symm
 have hce:∀ x,rU S₀ ε (e.1 x)=rU S ε x:=fun x=>by
  dsimp only[e,Iso.trans,LinearEquiv.trans_apply]
  rw[wV,←wV S ε ((rI S ε).1 x),show(rI S ε).symm.1 ((rI S ε).1 x)=x from
    (rI S ε).1.symm_apply_apply x]
 have hFe n:(yangianDeform hm S₀).jantzenFil ε n=
  ((yangianDeform hm S).jantzenFil ε n).map e.1.toLinearMap:=by
  ext y;refine⟨fun hy=>?_,fun⟨x,hx,xy⟩=>?_⟩
  · have:rU S₀ ε y∈((yangianDeform hm S).jantzenFil ε n).map (rU S ε).1:=by
     rw[h1,hms n,←h2];exact⟨y,hy,rfl⟩
    rcases this with⟨x,hx,xy⟩;exact⟨x,hx,(rU S₀ ε).injective ((hce x).trans xy)⟩
  · have:rU S ε x∈((yangianDeform hm S₀).jantzenFil ε n).map (rU S₀ ε).1:=by
     rw[h2,←hms n,←h1];exact⟨x,hx,rfl⟩
    rcases this with⟨z,hz,zx⟩;exact xy▸(rU S₀ ε).injective (zx.trans (hce x).symm)▸hz
 ext d' r:2
 refine(bR hm S ε d' r).trans ((if_congr .rfl (zA Nat.cast ?_) rfl).trans (bR hm S₀ ε d' r).symm)
 rw[cR,cR];let M:=(sC (fun j=>sL k k⟦X⟧ (t8 S j)) ε).specializeZero
 let M₀:=(sC (fun j=>sL k k⟦X⟧ (t8 S₀ j)) ε).specializeZero
 let F (n:ℤ):Submodule k M.V:=(yangianDeform hm S).jantzenFil ε n
 let F₀ (n:ℤ):Submodule k M₀.V:=(yangianDeform hm S₀).jantzenFil ε n
 let f0:F (r/2)≃ₗ[k]F₀ (r/2):=(e.1.submoduleMap _).trans (.ofEq _ _ (hFe _).symm)
 refine bT ⟨Quotient.equiv _ _ f0 (Submodule.ext fun y=>⟨fun⟨x,hx,xy⟩=>by
   change y.1∈(yangianDeform hm S₀).jantzenFil ε (r/2+1)
   rw[←show e.1 x.1=y.1 from zA Subtype.val xy,hFe];exact⟨x.1,hx,rfl⟩,
  fun hy=>⟨f0.symm y,by
   have h:y.1∈F₀ (r/2+1):=hy;dsimp only[F₀] at h
   rw[hFe] at h;rcases h with⟨z,hz,zx⟩;change(f0.symm y).1∈F (r/2+1)
   exact(e.1.injective (zx.trans (zA Subtype.val (f0.apply_symm_apply y)).symm):z=(f0.symm y).1)▸hz,
   f0.apply_symm_apply y⟩⟩),
  fun b z=>Quotient.inductionOn' z fun x=>zA (mkQ _) (zH (e.2 b x.1))⟩ (.refl _)
private def xI (p : Fin 4) (j : Fin 32) : List (Fin 32 × ℤ) :=
 let f {s} (o:ℕ) (Q:Matrix (Fin (s+1)) (Fin (s+1)) ℤ) (c:ℕ):=
  (List.finRange (s+1)).map fun r=>(Fin.ofNat 32 (r.1+o),Q r (Fin.ofNat (s+1) c))
 let n:=j.1
 if n<6 then [(j,1)] else if n<10 then f 6 (k8 p) (n-6)
 else if n<14 then f 10 (k8 p) (n-10) else if n<18 then f 14 (k8 p) (n-14)
 else if n<22 then f 18 (k8 p) (n-18) else if n<27 then f 22 (l3 p) (n-22)
 else f 27 (l3 p) (n-27)
omit [Field k] [CharZero k] in
private lemma wQ {s} (F : Fin 32 → Fin s → ℤ) (Q : Fin 4 → aP ℤ s)
 (h : (let T := (List.finRange 32).map fun y => (List.finRange s).map (F y)
  (List.finRange 4).map fun q => (let M := (List.finRange s).map fun a => (List.finRange s).map (Q
   q a)
   (List.finRange 32).map fun y => (let r := T.getD y.1 []; let u := T.getD (d9 (3 - q.1) y.1) []
    (List.finRange s).map fun d => u.getD d.1 0 - (r.zipWith (fun v m => v * m.getD d.1 0)
     M).sum))) =
  zQ 4 (zQ 32 (zQ s 0))) (p : Fin 4) (x : Fin 32) (c : Fin s) :
 F (.ofNat 32 (d9 (3 - p.1) x.1)) c = ((List.finRange s).map fun a => F x a * Q p a c).sum := by
 have du:d9 (3-p.1) x.1<32:=by have:=x.2;fin_cases p<;>simp only[d9]<;>omega
 have e:=zA (fun L:List (List (List ℤ))=>((L.getD p.1 []).getD x.1 []).getD c.1 0) h
 simp only[zV,nW,r5,List.length_finRange,List.getElem_finRange,
  List.getElem?_replicate,p.2,x.2,c.2,du,↓reduceIte,mZ,zN,Fin.cast_mk] at e
 rw[show(Fin.ofNat 32 (d9 (3-p.1) x.1):Fin 32)=⟨_,du⟩ from kF (lZ du),
  sub_eq_zero.mp e];congr 1;refine List.ext_getElem (by simp) fun i h1 h2=>?_
 simp[Fin.eta,c.2]
private lemma x3 (p : Fin 4) (x : Fin 32) (c : Fin 4) : i9 (.ofNat 32 (d9 (3 - p.1) x.1)) c =
 ((List.finRange 4).map fun a => i9 x a * k8 p a c).sum:=wQ i9 k8 rfl p x c
private lemma x4 (p : Fin 4) (x : Fin 32) (c : Fin 4) : nE (.ofNat 32 (d9 (3 - p.1) x.1)) c =
 ((List.finRange 4).map fun a => nE x a * k8 p a c).sum:=wQ nE k8 rfl p x c
private lemma x5 (p : Fin 4) (x : Fin 32) (c : Fin 5) : l4 (.ofNat 32 (d9 (3 - p.1) x.1)) c =
 ((List.finRange 5).map fun a => l4 x a * l3 p a c).sum:=wQ l4 l3 rfl p x c
private lemma x6 (p : Fin 4) (i j : Fin 32) :
 jO (l7 p.1 i) j = ((xI p j).map fun r => jO i r.1 * r.2).sum := by
 have sn (x:Fin 32):(Fin.ofNat 32 (d9 (3-p.1) x.1):Fin 32)=l7 p.1 x:=kF (lZ (l7 p.1 x).2)
 have ep:n8 (l7 p.1 i)=n8 i:=sn i▸k4 (f:=fun x:Fin 32=>n8 (.ofNat 32 (d9 (3-p.1) x.1))) (g:=n8)
   (by fin_cases p<;>rfl) i
 have ef:(Fin.ofNat 32 (31-(l7 p.1 i).1):Fin 32)=l7 p.1 (.ofNat 32 (31-i.1)):=
  (k4 (f:=fun x:Fin 32=>(Fin.ofNat 32 (31-d9 (3-p.1) x.1):Fin 32))
    (g:=fun x=> .ofNat 32 (d9 (3-p.1) (31-x.1))) (by fin_cases p<;>rfl) i).trans
    (by rw[←sn (.ofNat 32 (31-i.1))];congr 2;exact(lZ (by omega)).symm)
 have e1 (x:Fin 32) c:=sn x▸x3 p x c;have eF (x:Fin 32) c:=sn x▸x4 p x c
 have e2 (x:Fin 32) c:=sn x▸x5 p x c
 have sm {r} o (F:Fin 32→Fin (r+1)→ℤ) (x:Fin 32) (Q:Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
  c (hk:∀ a:Fin (r+1),jO i (.ofNat 32 (a.1+o))=F x a) :
  ((List.finRange (r+1)).map fun a=>jO i (.ofNat 32 (a.1+o))*Q a (.ofNat (r+1) c)).sum=
  ((List.finRange (r+1)).map fun a=>F x a*Q a (.ofNat (r+1) c)).sum:=
  zA List.sum (List.map_congr_left fun a _=>by rw[hk a])
 have md {r} (a:Fin (r+1)) (o:ℕ) (h:o+(r+1)≤32) :
  (Fin.ofNat 32 (a.1+o)).1=a.1+o∧Fin.ofNat (r+1) (a.1+o-o)=a:=
  ⟨lZ (by omega),kF (by dsimp;rw[r6,lZ a.2])⟩
 have h2:=j.2;dsimp only[xI];split_ifs with c0 c1 c2 c3 c4 c5
 · simp[jO,c0,ep]
 · simp only[jO,c0,c1,↓reduceIte,e1,nA]
   refine(sm 6 i9 i _ _ fun a=>?_).symm
   obtain⟨u,v⟩:=md a 6 (by omega);simp only[jO,u]
   split_ifs<;>first | omega | exact zA (i9 _) v
 · simp only[jO,c0,c1,c2,↓reduceIte,eF,nA]
   refine(sm 10 nE i _ _ fun a=>?_).symm
   obtain⟨u,v⟩:=md a 10 (by omega);simp only[jO,u]
   split_ifs<;>first | omega | exact zA (nE _) v
 · simp only[jO,c0,c1,c2,c3,↓reduceIte,ef,eF,nA]
   refine(sm 14 (fun x=>nE x) (.ofNat 32 (31-i.1)) _ _ fun a=>?_).symm
   obtain⟨u,v⟩:=md a 14 (by omega);simp only[jO,u]
   split_ifs<;>first | omega | exact zA (nE _) v
 · simp only[jO,c0,c1,c2,c3,c4,↓reduceIte,ef,e1,nA]
   refine(sm 18 (fun x=>i9 x) (.ofNat 32 (31-i.1)) _ _ fun a=>?_).symm
   obtain⟨u,v⟩:=md a 18 (by omega);simp only[jO,u]
   split_ifs<;>first | omega | exact zA (i9 _) v
 · simp only[jO,c0,c1,c2,c3,c4,c5,↓reduceIte,e2,nA]
   refine(sm 22 l4 i _ _ fun a=>?_).symm
   obtain⟨u,v⟩:=md a 22 (by omega);simp only[jO,u]
   split_ifs<;>first | omega | exact zA (l4 _) v
 · simp only[jO,c0,c1,c2,c3,c4,c5,↓reduceIte,ef,e2,nA]
   refine(sm 27 (fun x=>l4 x) (.ofNat 32 (31-i.1)) _ _ fun a=>?_).symm
   obtain⟨u,v⟩:=md a 27 (by omega);simp only[jO,u]
   split_ifs<;>first | omega | exact zA (l4 _) v
omit [Field k] [CharZero k] in
private lemma wR {R : Type*} [Zero R] (U₀ : aP R 6) (U₁ U₂ U₃ U₄ : aP R 4) (U₅ U₆ : aP R 5) (r c :
 Fin 32) : bS U₀ (bS U₁ (bS U₂ (bS U₃ (bS U₄ (bS U₅ U₆))))) r c = if h:r.1<6∧c.1<6 then U₀ ⟨r.1,h.1⟩
 ⟨c.1,h.2⟩ else if h:6≤r.1∧r.1<10∧6≤c.1∧c.1<10 then U₁ ⟨r.1-6,by omega⟩ ⟨c.1-6,by omega⟩
  else if h:10≤r.1∧r.1<14∧10≤c.1∧c.1<14 then U₂ ⟨r.1-10,by omega⟩ ⟨c.1-10,by omega⟩
  else if h:14≤r.1∧r.1<18∧14≤c.1∧c.1<18 then U₃ ⟨r.1-14,by omega⟩ ⟨c.1-14,by omega⟩
  else if h:18≤r.1∧r.1<22∧18≤c.1∧c.1<22 then U₄ ⟨r.1-18,by omega⟩ ⟨c.1-18,by omega⟩
  else if h:22≤r.1∧r.1<27∧22≤c.1∧c.1<27 then U₅ ⟨r.1-22,by omega⟩ ⟨c.1-22,by omega⟩
 else if h:27≤r.1∧27≤c.1 then U₆ ⟨r.1-27,by omega⟩ ⟨c.1-27,by omega⟩ else 0 := by
 have s {x y} (o) (U:aP R x) (V:aP R y) (a b) (u:a<x+y) (v:b<x+y) {Q:R} (g:o≤r.1∧o≤c.1) (t:(w:x≤a∧
  x≤b)→V ⟨a-x,by omega⟩ ⟨b-x,by omega⟩=Q) (f:¬(o+x≤r.1∧o+x≤c.1)→0=Q) (_:a=r.1-o:=by omega) (_:b=
  c.1-o:=by omega):bS U V ⟨a,u⟩ ⟨b,v⟩=if h:o≤r.1∧r.1<o+x∧o≤c.1∧c.1<o+x then U ⟨r.1-o,by omega⟩
  ⟨c.1-o,by omega⟩ else Q:=by
  rw[wG];dsimp only;split_ifs<;>first | omega | exact t (by omega) | exact f (by omega) | congr 2
 rw[wG];by_cases h:r.1<6∧c.1<6;· rw[kE h,kE h]
 rw[kD h,kD h];by_cases g:6≤r.1∧6≤c.1;swap;· rw[kD g];repeat rw[kD (by omega)]
 rw[kE g];refine s 6 U₁ _ _ _ _ _ g (fun _=>s 10 U₂ _ _ _ _ _ (by omega) (fun _=>s 14 U₃ _ _ _ _ _
  (by omega) (fun _=>s 18 U₄ _ _ _ _ _ (by omega) (fun _=>s 22 U₅ U₆ _ _ _ _ (by omega) (fun _=>by
  rw[kE (by omega)];congr 2) ?_) ?_) ?_) ?_) ?_<;>(intro;repeat rw[kD (by omega)])
private noncomputable def w0 (p : Fin 4) (d : k⟦X⟧) : aP k⟦X⟧ 32 :=
 let s1:=l5 k8 p d;let s2:=l5 l3 p d;bS ((1+d)•1) (bS s1 (bS s1 (bS s1 (bS s1 (bS s2 s2)))))
omit [Field k] [CharZero k] in
private lemma w2 {R : Type*} [CommRing R] (p : Fin 4) (d : R) (r j : Fin 32) :
 bS ((1+d)•(1:aP R 6)) (let m1:aP R 4:=1+d•(k8 p).map Int.cast
  let m2:aP R 5:=1+d•(l3 p).map Int.cast;bS m1 (bS m1 (bS m1 (bS m1 (bS m2 m2))))) r j =
 (if r=j then 1 else 0)+d*((((xI p j).map fun t=>if r=t.1 then t.2 else 0).sum:ℤ):R) := by
 have bk {o s} (ho:o+(s+1)≤32) (Q:aP ℤ (s+1)) (hl:o≤j.1) (hu:j.1<o+(s+1)):
  (if w:o≤r.1∧r.1<o+(s+1) then (1+d•Q.map (Int.cast:ℤ→R)) ⟨r.1-o,by omega⟩ ⟨j.1-o,by omega⟩
   else 0)=(if r=j then 1 else 0)+d*((((List.map (fun t:Fin 32×ℤ=>if r=t.1 then t.2 else 0)
   ((List.finRange (s+1)).map fun x=>(Fin.ofNat 32 (x.1+o),Q x (.ofNat (s+1)
    (j.1-o)))))).sum:ℤ):R):=
  by
  rw[nA,comp_def,←Fin.sum_univ_def,show (Fin.ofNat (s+1) (j.1-o):Fin (s+1))=
   ⟨j.1-o,by omega⟩ from kF (lZ (by omega))]
  by_cases w:o≤r.1∧r.1<o+(s+1)
  · rw[kE w,dZ ⟨r.1-o,by omega⟩ (fun _ _ e=>jP fun q=>e (kF
     (by simp only[c8,Fin.val_ofNat] at q ⊢;omega))) (by simp),
     if_pos (c:=r=Fin.ofNat 32 (r.1-o+o)) (kF (by change r.1=(r.1-o+o)%32;omega))]
    simp only[Matrix.add_apply,kZ,lA,a9,one_apply,c8]
    by_cases e:r=j;· subst e;simp
    · have n1:r.1≠j.1:=e∘kF;have n:r.1-o≠j.1-o:=by omega
      simp[n,n1]
  · rw[kD w,eV fun _ _=>jP fun q=>w
     (by simp only[c8,Fin.val_ofNat] at q;omega),
     jP fun q=>w (by cases q;omega)];simp
 have:=j.2;have:=r.2;rw[wR];dsimp only[xI]
 by_cases c0:j.1<6
 · rw[jW c0];by_cases r0:r.1<6
   · rw[kE ⟨r0,c0⟩];change(1+d)*(if (⟨r.1,r0⟩:Fin 6)=⟨j.1,c0⟩ then 1 else 0)=
      (if r=j then 1 else 0)+d*↑((if r=j then (1:ℤ) else 0)+0)
     by_cases e:r=j;· subst e;simp
     · have n:r.1≠j.1:=fun q=>e (kF q);simp[e,n,Fin.ext_iff]
   · have ne:r≠j:=fun e=>r0 (e▸c0);split_ifs<;>first | omega | simp[ne]
 · rw[jP c0,kD (by omega)]
   by_cases c1:j.1<10
   · rw[jW c1,←bk (by omega) _ (by omega) c1];by_cases w:6≤r.1∧r.1<10
     · rw[kE ⟨w.1,w.2,by omega,c1⟩,kE w]
     · repeat rw[dif_neg (by omega)]
   · rw[jP c1,kD (by omega)];by_cases c2:j.1<14
     · rw[jW c2,←bk (by omega) _ (by omega) c2];by_cases w:10≤r.1∧r.1<14
       · rw[kE ⟨w.1,w.2,by omega,c2⟩,kE w]
       · repeat rw[dif_neg (by omega)]
     · rw[jP c2,kD (by omega)];by_cases c3:j.1<18
       · rw[jW c3,←bk (by omega) _ (by omega) c3];by_cases w:14≤r.1∧r.1<18
         · rw[kE ⟨w.1,w.2,by omega,c3⟩,kE w]
         · repeat rw[dif_neg (by omega)]
       · rw[jP c3,kD (by omega)];by_cases c4:j.1<22
         · rw[jW c4,←bk (by omega) _ (by omega) c4];by_cases w:18≤r.1∧r.1<22
           · rw[kE ⟨w.1,w.2,by omega,c4⟩,kE w]
           · repeat rw[dif_neg (by omega)]
         · rw[jP c4,kD (by omega)];by_cases c5:j.1<27
           · rw[jW c5,←bk (by omega) _ (by omega) c5];by_cases w:22≤r.1∧r.1<27
             · rw[kE ⟨w.1,w.2,by omega,c5⟩,kE w]
             · repeat rw[dif_neg (by omega)]
           · rw[jP c5,kD (by omega),←bk (o:=27) (s:=4) (by omega) _ (by omega) (by omega)]
             by_cases w : 27≤r.1<;>[rw[kE ⟨w,by omega⟩,kE ⟨w,by omega⟩];
              rw[kD (by omega),kD (by omega)]]
omit [CharZero k] in
private lemma w4 (S : hY k 3) (p : Fin 4) (hp : p.1 + 1 < 5) (a b : iX 3) (d : k⟦X⟧)
 (hd : t8 S a - t8 S b = d) : aL S 5 p.1 hp a b * (jO.map (Int.cast : ℤ → k)).map rC =
 (jO.map (Int.cast : ℤ → k)).map rC * w0 p d:=zF fun i j=>by
 have ls (l:List (Fin 32×ℤ)):∑ r,(jO i r:k⟦X⟧)*(((l.map fun t=>if r=t.1 then t.2 else 0).sum:ℤ):
  k⟦X⟧)=(((l.map fun t=>jO i t.1*t.2).sum:ℤ):k⟦X⟧):=by
  induction l with | nil=>simp | cons _ _ ih=>
   simp only[List.map_cons,List.sum_cons,Int.cast_add,kI,dV,ih];congr 1
   simp[apply_ite (Int.cast:ℤ→k⟦X⟧),mul_ite,Int.cast_mul]
 refine Eq.trans (b:=(jO i j:k⟦X⟧)+d*
  (((xI p j).map fun r=>jO i r.1*r.2).sum:ℤ)) ?_ (Eq.symm ?_)
 · rw[show aL S 5 p.1 hp a b=1+d•aU k⟦X⟧ 5 p.1 hp from hd▸rfl,kH,one_mul,Matrix.smul_mul,
    Matrix.add_apply,kZ,a9,mul_apply]
   simp[aU,xC p.1 hp i,x6 p i j]
 · rw[mul_apply];simp_rw[show ∀ r,w0 p d r j=_ from fun r=>w2 p d r j,lA,
    map_intCast,kI];rw[dV];congr 1;· simp
   simp only[mL _ d,←mul_sum,ls]
private lemma w5 {A B : aP k⟦X⟧ 32} (fe : ∀ m, aD 1 A m = (aD 1 B m).map (mulVecLin (jO.map
 (Int.cast : ℤ → k)))) {s} (o : ℕ) (ho : o + s ≤ 32) (T : aP k⟦X⟧ s) (F : Fin 32 → Fin s → ℤ) (hB :
 ∀ r c : Fin 32, (o≤r.1∧r.1<o+s∨o≤c.1∧c.1<o+s) → B r c = if h:o≤r.1∧r.1<o+s∧o≤c.1∧c.1<o+s then T
 ⟨r.1-o,by omega⟩ ⟨c.1-o,by omega⟩ else 0)
 (hK : ∀ i (a : Fin s), jO i ⟨a.1 + o, by omega⟩ = F i a) (v : Fin s → k) (d : ℕ) :
 ((of F).map (Int.cast : ℤ → k)).mulVec v ∈ aD 1 A d ↔ v ∈ aD 1 T d := by
 let em {α} [Zero α] (u:Fin s→α) (j:Fin 32):=if h:o≤j.1∧j.1<o+s then u ⟨j.1-o,by omega⟩ else 0
 have sS {α} [AddCommMonoid α] (f:Fin 32→α) (h:∀ r,¬(o≤r.1∧r.1<o+s)→f r=0):
  ∑ r,f r=∑ a:Fin s,f ⟨a.1+o,by omega⟩:=(sum_subset (subset_univ _) fun r _ w=>h r fun q=>w
   (mem_image.mpr ⟨⟨r.1-o,by omega⟩,lM _,kF (by dsimp;omega)⟩)).symm.trans
   (sum_image fun _ _ _ _ q=>kF (by simpa[Fin.ext_iff] using q))
 have rg (a:Fin s):o≤a.1+o∧a.1+o<o+s:=by omega
 have hm:(jO.map (Int.cast:ℤ→k)).mulVec (em v)=((of F).map Int.cast).mulVec v:=funext fun i=>by
  simp only[mulVec,dotProduct];exact(sS _ fun _ h=>by simp[em,h]).trans (by simp[em,hK,rg])
 rw[fe];refine⟨fun⟨_,hw,wv⟩=>?_,fun hv=>⟨em v,?_,hm⟩⟩
 · cases jI oH (wv.trans hm.symm);rcases(aX _ d _).mp hw with⟨g,ge,hg⟩
   refine(aX _ d _).mpr ⟨fun a=>g ⟨a.1+o,by omega⟩,funext fun a=>by
    simpa[aY,em,rg a] using zB ge ⟨a.1+o,by omega⟩,fun a=>?_⟩
   convert hg ⟨a.1+o,by omega⟩ using 1
   refine((sS (fun r=>B ⟨a.1+o,by omega⟩ r*g r) fun r w=>by rw[hB _ r (.inl (rg a)),
    kD (by omega),zero_mul]).trans (dY rfl fun b _=>?_)).symm
   rw[hB _ _ (.inl (rg a)),kE ⟨(rg a).1,(rg a).2,(rg b).1,(rg b).2⟩];congr 2<;>ext<;>dsimp<;>omega
 · rcases(aX _ d _).mp hv with⟨g,ge,hg⟩
   refine(aX _ d _).mpr ⟨em g,funext fun r=>by
    change b5 (em g r)=em v r;dsimp[em];split_ifs;exacts[zB ge _,map_zero _],fun j=>?_⟩
   change X^d∣∑ r,B j r*em g r;rw[sS _ fun _ h=>by simp[em,h]]
   by_cases w:o≤j.1∧j.1<o+s
   · convert hg ⟨j.1-o,by omega⟩ using 1;exact dY rfl fun a _=>by
      rw[hB _ _ (.inl w),kE ⟨w.1,w.2,(rg a).1,(rg a).2⟩];simp[em,rg a]
   · rw[eV fun a _=>by rw[hB j _ (.inr (rg a)),kD (by omega),zero_mul]];exact dvd_zero _
private lemma w6 (b : Fin 2) (c : ℕ) (hc : c < 4) : aV [s9, s9, f9, f9, g9] ((aH (k := k) [s9] s9 f9
 rfl [f9, g9]).1 ((aV [s9, f9, g9]).symm (dD ⟨b.1 * 4 + c, by change _ < 8; omega⟩ (1 : k)))) =
 dD ⟨b.1 * 16 + (4 + c), by change _ < 32; omega⟩ (1 : k) -
 dD ⟨b.1 * 16 + (8 + c), by change _ < 32; omega⟩ (1 : k) := by
 let w:=(aV [f9,g9]).symm (dD ⟨c,hc⟩ (1:k));have cw:=(aV [f9,g9]).apply_symm_apply (dD ⟨c,hc⟩ (1:k))
 have dc {n x y} (u:x<n) (v:y<n) (e:x=y):(dD (⟨x,u⟩:Fin n) (1:k):Fin n→k)=dD ⟨y,v⟩ 1:=by subst e;rfl
 have fs (u v:Fin 2) (p:v.1*2 ^ [f9,g9].length+c<2 ^ [f9,f9,g9].length) {t} (ht:t<16)
  (et:u.1*8+(v.1*4+c)=t):aV [s9,f9,f9,g9] ((dD u 1:(tC k s9).V)⊗ₜ[k]
   ((dD v 1:(tC k f9).V)⊗ₜ[k]w))=dD ⟨t,ht⟩ 1:=
  (f7 s9 [f9,f9,g9] u _ p (f7 f9 [f9,g9] v w hc cw)).trans (dc _ _ et)
 have h0:aV [s9,f9,f9,g9] ((aH (k:=k) [] s9 f9 rfl [f9,g9]).1 w)=
  dD ⟨4+c,by change _<16;omega⟩ 1-dD ⟨8+c,by change _<16;omega⟩ 1:=by
  rw[show (aH (k:=k) [] jThree f9 rfl [f9,g9]).1 w=(dD (0:Fin 2) 1:(yangianGen k jThree).V)⊗ₜ[k]
   ((dD (1:Fin 2) 1:(yangianGen k f9).V)⊗ₜ[k]w)-(dD (1:Fin 2) 1)⊗ₜ[k]((dD (0:Fin 2) 1)⊗ₜ[k]w) by
   change(TensorProduct.assoc k (Fin 2→k) (Fin 2→k) _) (lG k 1⊗ₜ[k]w)=_
   rw[lG,LinearMap.toSpanSingleton_apply,one_smul,sub_tmul,map_sub];rfl]
  exact(_root_.map_sub (aV _) _ _).trans (jH (· - ·)
   (fs 0 1 (by change 1*4+c<8;omega) _ (by change 0*8+(1*4+c)=4+c;omega))
   (fs 1 0 (by change 0*4+c<8;omega) _ (by change 1*8+(0*4+c)=8+c;omega)))
 rw[show (aV [jThree,f9,g9]).symm (dD ⟨b.1*4+c,by change _<8;omega⟩ (1:k))=
  (dD b 1:(yangianGen k jThree).V)⊗ₜ[k]w from (aV [jThree,f9,g9]).injective
   ((bY _ _).trans (f7 jThree [f9,g9] b w hc cw).symm)]
 let e4:=aV (k:=k) [s9,f9,f9,g9];let vb:(tC k s9).V:=dD b 1
 have gs t (q:t<2 ^ [s9,f9,f9,g9].length):aV [s9,s9,f9,f9,g9]
  (vb⊗ₜ[k]e4.symm (dD ⟨t,q⟩ (1:k)))=dD ⟨b.1*16+t,by change t<16 at q;change _<32;omega⟩ 1:=
  f7 s9 [s9,f9,f9,g9] b _ q (e4.apply_symm_apply _)
 change aV [s9,s9,f9,f9,g9] (vb⊗ₜ[k](aH [] s9 f9 rfl [f9,g9]).1 w)=_
 rw[show (aH [] jThree f9 rfl [f9,g9]).1 w=e4.symm (dD ⟨4+c,by change _<16;omega⟩ 1)-
  e4.symm (dD ⟨8+c,by change _<16;omega⟩ 1) by rw[←map_sub,←h0,e4.symm_apply_apply],tmul_sub]
 exact(_root_.map_sub (aV _) _ _).trans (jH (· - ·) (gs _ _) (gs _ _))
omit [Field k] [CharZero k] in
private lemma w7 {R : Type*} [CommRing R] (r : Fin 32) : ((of i9).map (Int.cast : ℤ → R)).mulVec
 ![0, -1, 0, 1] r = ((-dD 2 1 + dD 4 1 + dD 8 1 - dD 16 1 : Fin 32 → R)) r := by
 have e:=zA (Int.cast (R:=R)) (k4 (f:=fun z:Fin 32=>-i9 z 1+i9 z 3)
  (g:=fun z=>(if z.1=4 then 1 else if z.1=2 then -1 else 0)+
   if z.1=8 then 1 else if z.1=16 then -1 else 0) rfl r)
 rw[show ((of i9).map (Int.cast:ℤ→R)).mulVec ![0,-1,0,1] r=-(i9 r 1:R)+i9 r 3 by
  simp[mulVec,dotProduct,Fin.sum_univ_four],show (-(i9 r 1:R)+i9 r 3)=↑(-i9 r 1+i9 r 3) by
  push_cast;rfl,e];simp only[Int.cast_add,bQ,bN,Pi.neg_apply,zI,c8]
 rcases eq_or_ne r.1 2 with h|h1;· simp[h]
 rcases eq_or_ne r.1 4 with h|h2;· simp[h]
 rcases eq_or_ne r.1 8 with h|h3;· simp[h]
 rcases eq_or_ne r.1 16 with h|h4;· simp[h]
 simp[h1,h2,h3,h4]
omit [Field k] [CharZero k] in
private lemma w8 {R : Type*} [CommRing R] (r : Fin 32) : ((dD 6 1 - dD 10 1 - (dD 20 1 - dD 24 1) :
 Fin 32 → R)) r = ((of l4).map (Int.cast : ℤ → R)).mulVec ![-1, 0, 0, -1, 1] r := by
 have e:=zA (Int.cast (R:=R)) (k4 (f:=fun z:Fin 32=>-l4 z 0-l4 z 3+l4 z 4)
  (g:=fun z=>(if z.1=6 then 1 else if z.1=10 then -1 else 0)+
   ((if z.1=24 then 1 else 0)-if z.1=20 then 1 else 0)) rfl r)
 rw[show ((of l4).map (Int.cast:ℤ→R)).mulVec ![-1,0,0,-1,1] r=↑(-l4 r 0-l4 r 3+l4 r 4) by
  simp[mulVec,dotProduct,Fin.sum_univ_five];ring1,e]
 simp only[Int.cast_add,Int.cast_sub,bQ,zI,c8]
 rcases eq_or_ne r.1 6 with h|h1;· simp[h]
 rcases eq_or_ne r.1 10 with h|h2;· simp[h]
 rcases eq_or_ne r.1 20 with h|h3;· simp[h]
 rcases eq_or_ne r.1 24 with h|h4;· simp[h]
 simp[h1,h2,h3,h4]
private lemma w9 (S : hY k 3) (A : aP k⟦X⟧ 32) (hs : stdSeq (wt3 1 2 2) = [s9, s9, f9, f9, g9]) (hA
 : aN S 5 (stdSeq (wt3 1 2 2)) (costdSeq (wt3 1 2 2)) A) (hK : ((of l4).map (Int.cast : ℤ →
 k)).mulVec ![-1, 0, 0, -1, 1] ∈ aD 1 A 4) : ∃ n ≥ (4 : ℤ), (a4 k aB S).grMult (stdSeq (wt3 1 2 2))
 n (wt3 1 0 0) ≠ 0 := by
 let f1:=aH (k:=k) [] s9 f9 rfl [g9];let f2:=aH (k:=k) [s9] s9 f9 rfl [f9,g9]
 obtain⟨i1,e1⟩:=aO (k:=k) [] s9 f9 rfl [g9];obtain⟨i2,_⟩:=aO (k:=k) [s9] s9 f9 rfl [f9,g9]
 refine(rK S hs (A:=A) (by rwa[hs,show costdSeq (wt3 1 2 2)=[g9,f9,f9,jThree,jThree] by
  simp[costdSeq,hs]] at hA)).2 4 gP.2.1 (oR f2 f1) (i2.comp i1) ?_
 let e3:=aV (k:=k) [s9,f9,g9]
 let u c (h:c<2 ^ [s9,f9,g9].length):=e3.symm (dD ⟨c,h⟩ (1:k))
 have d1:f1.1 ((aV [g9]).symm (dD 0 1))=u 2 (by change 2<8;omega)-u 4 (by change 4<8;omega):=
  e3.injective (by rw[map_sub,e3.apply_symm_apply,e3.apply_symm_apply];exact e1)
 exact(((zA (aV _) ((zA f2.1 d1).trans (f2.1.map_sub ..))).trans (map_sub ..)).trans
  ((jH (· - ·) (w6 0 2 (by omega)) (w6 1 0 (by omega))).trans (funext (w8 (R:=k))))).symm▸hK
private lemma xJ (S : hY k 3) (A : aP k⟦X⟧ 32) (d1 : t8 S f9 - t8 S g9 = 1 + X)
 (d2 : t8 S s9 - t8 S g9 = 2 - X) (d3 : t8 S s9 - t8 S f9 = 1 - 2 * X)
 (hA : A = aL S 5 2 (by omega) s9 f9 * (aL S 5 3 (by omega) s9 f9 *
  (aL S 5 1 (by omega) s9 f9 * (aL S 5 2 (by omega) s9 f9 * (aL S 5 0 (by omega) s9 g9 *
   (aL S 5 1 (by omega) s9 g9 * (aL S 5 2 (by omega) f9 g9 * aL S 5 3 (by omega) f9 g9))))))) :
 (let T0:aP k⟦X⟧ 6:=((2-2*X:k⟦X⟧)^4*(3-X)^2*(2+X)^2)•1;let T1:=l9 k8;let T2:=l9 l3
  ∀ m,aD 1 A m=(aD 1 (bS T0 (bS T1 (bS T1 (bS T1 (bS T1 (bS T2 T2)))))) m).map
   (mulVecLin (jO.map (Int.cast:ℤ→k)))) ∧
 (∀ n:ℤ,aT 1 A n=if n=0 then 12 else if n=1 then 4 else if n=2 then 6 else if n=3 then 8
 else if n=4 then 2 else 0) := by
 let K:=(jO.map (Int.cast:ℤ→k)).map rC;let q:=w4 S;let T1:=l9 (k:=k) k8;let T2:=l9 (k:=k) l3
 let p:k⟦X⟧:=(2-2*X)^4*(3-X)^2*(2+X)^2;let T0:aP k⟦X⟧ 6:=p•1
 let B:=bS T0 (bS T1 (bS T1 (bS T1 (bS T1 (bS T2 T2)))))
 have hm {U V W Z:aP k⟦X⟧ 32} (a:U*K=K*W) (b:V*K=K*Z):U*V*K=K*(W*Z):=by rw[aJ,b,←aJ,a,aJ]
 have hb {a b} (U V:aP k⟦X⟧ a) (W Z:aP k⟦X⟧ b):bS U W*bS V Z=bS (U*V) (W*Z):=by
  simp[bS,submatrix_mul_equiv,fromBlocks_multiply]
 let mk (u:k⟦X⟧) (W:aP k⟦X⟧ 4) (P:aP k⟦X⟧ 5):=
  bS (u•(1:aP k⟦X⟧ 6)) (bS W (bS W (bS W (bS W (bS P P)))))
 have sp {U V} (j:Fin 4) {d u W P} (a:U*K=K*w0 j d) (b:V*K=K*mk u W P):
  U*V*K=K*mk ((1+d)*u) (l5 k8 j d*W) (l5 l3 j d*P):=(hm a b).trans (zA (K * ·) (by
   dsimp only[w0,mk];rw[hb,hb,hb,hb,hb,hb,smul_mul_smul_comm,one_mul]))
 have h8:=sp 2 (q 2 (by omega) _ _ _ d3) (sp 3 (q 3 (by omega) _ _ _ d3)
  (sp 1 (q 1 (by omega) _ _ _ d3) (sp 2 (q 2 (by omega) _ _ _ d3)
  (sp 0 (q 0 (by omega) _ _ _ d2) (sp 1 (q 1 (by omega) _ _ _ d2)
  (sp 2 (q 2 (by omega) _ _ _ d1) (q 3 (by omega) _ _ _ d1)))))))
 have e:∀ m,aD 1 A m=(aD 1 B m).map (mulVecLin (jO.map (Int.cast:ℤ→k))):=
  f8 (k:=k) oH (by rw[hA];exact h8.trans (zA (K * ·) (zA (mk · T1 T2) (by dsimp only[p];ring1))))
 refine⟨e,fun n=>?_⟩
 have c m:finrank k (aD 1 A m)=finrank k (aD 1 B m):=by
  rw[e m];exact((aD 1 B m).equivMapOfInjective _ (jI oH)).finrank_eq.symm
 have u:IsUnit T0.det:=by
  rw[show T0.det=p^6 by simp[T0]]
  exact(isUnit_iff_constantCoeff.mpr (Ne.isUnit (by simp[p,map_ofNat]))).pow 6
 have h0:aT 1 T0 n=if n=0 then 6 else 0:=by
  rw[gI (Z:=1) (fun _=>0) u.ne_zero (by rw[show(1:aP k⟦X⟧ 6).map b5=1 from zF fun x y=>by
   by_cases h:x=y<;>simp[h,one_apply],det_one];exact zR) (fun _ _=>by simp) (by simp[dF u]) n,
   card_filter];by_cases h:n=0<;>simp[h,eq_comm]
 rw[show aT 1 A n=aT 1 B n by unfold aT;rw[c n,c (n+1)]]
 dsimp only[B];rw[f3,f3,f3,f3,f3,f3,h0,(yL (k:=k)).1,(yM (k:=k)).1];split_ifs<;>omega
private lemma xX {S : hY k 3} {w : List (iX 3)} (hl : w.length = 5) (lt : ∀ {r}, r < 2 ^ w.length →
 r < 32) {f : Fin (2 ^ w.length) → k} (h0 : (rU S w).symm f ∈ (a4 k aB S).jantzenFil w 1) (h1 : (rU
 S w).symm f ∉ (a4 k aB S).jantzenFil w (1 + 1)) (hf : ∀ r (h : r < 2 ^ w.length), f ⟨r, h⟩ = ((of
 i9).map (Int.cast : ℤ → k)).mulVec ![0, -1, 0, 1] ⟨r, lt h⟩) : ∃ d, (a4 k aB S).grMult w 1 d ≠ 0 ∧
 k1 (aK k d) 3 ≠ 0 := by
 refine yF h0 h1 ?_;let b c (h:c<32):=(aV w).symm (dD ⟨c,hl.symm▸h⟩ (1:k))
 let H:Module.End k (a3 k w).V:=(a3 k w).act (tMode k 0 0 1)-(a3 k w).act (tMode k 1 1 1)
 have hb c (h:c<32) (e:n4 5 c=1):H (b c h)=(3:k)•b c h:=by
  have hc:(w.length:k)-2*↑(n4 w.length c)=3:=by
   rw[show n4 w.length c=1 from hl.symm▸e,hl];norm_num
  simpa[H,b,hc,dD] using yA (k:=k) w c (hl.symm▸h)
 change H ((aV w).symm f)=(3:k)•(aV w).symm f
 rw[show (aV w).symm f=-b 2 (by omega)+b 4 (by omega)+b 8 (by omega)-b 16 (by omega) by
  simp only[b,←map_neg,←map_add,←map_sub];exact zA _ (funext fun⟨r,h⟩=>(hf r h).trans
   ((w7 ⟨r,lt h⟩).trans (by simp only[bQ,bN,Pi.neg_apply,zI,c8];rfl))),
  map_sub,map_add,map_add,map_neg,hb 2 (by omega) rfl,hb 4 (by omega) rfl,
  hb 8 (by omega) rfl,hb 16 (by omega) rfl,smul_sub,kN,
  kN,smul_neg]
omit [CharZero k] in
private lemma xY {L : ℕ} (M : aP k⟦X⟧ 32) (hl : L = 5) (e : 2 ^ L = 32) {f : Fin 32 → k} {d : ℤ} (lt
 : ∀ {r}, r < 2 ^ L → r < 32) : ((fun i : Fin (2 ^ L) => f ⟨i.1, lt i.2⟩) ∈ aD 1 (M.reindex (kY
 e.symm) (kY e.symm)) d) = (f ∈ aD 1 M d) := by
 subst hl;rfl
omit [CharZero k] in
private lemma x9 {L : ℕ} (M : aP k⟦X⟧ 32) (hl : L = 5) (e : 2 ^ L = 32) (n : ℤ) :
 aT 1 (M.reindex (kY e.symm) (kY e.symm)) n = aT 1 M n := by
 subst hl;rfl
private lemma yO {l₁ l₂ : List (iX 3)} (e₁ : [s9, s9, f9] ++ [] = l₁) (e₂ : [s9, s9, f9] ++ f9 :: g9
 :: [] = l₂) (r : ℕ) (h : r < 2 ^ l₂.length) : aV (k:=k) l₂ ((wK [s9,s9,f9] f9 g9 rfl [] e₁ e₂).1
 ((aV l₁).symm (k7 l₁.length))) ⟨r,h⟩ = if r=1 then 1 else if r=2 then -1 else 0 := by
 subst e₁ e₂;refine(zB (aO [s9,s9,f9] f9 g9 rfl []).2 ⟨r,h⟩).trans ?_
 rcases eq_or_ne r 1 with rfl|a;· simp
 rcases eq_or_ne r 2 with rfl|b;· simp
 simp[Fin.ext_iff,a,b]
private lemma y1 (S : hY k 3)
 (hg : ∀ n : ℤ, (if n=0 then 12 else if n=1 then 4 else if n=2 then 6 else if n=3 then 8
 else if n=4 then 2 else 0) = let g d m:=(a4 k aB S).grMult (stdSeq (wt3 1 2 2)) m d
  12*g (wt3 1 2 2) n+4*g (wt3 1 1 1) n+6*g (wt3 0 1 2) n+2*g (wt3 0 0 1) n+2*g (wt3 1 0 0) n)
 (g2 : 1≤(a4 k aB S).grMult (stdSeq (wt3 1 2 2)) 2 (wt3 0 1 2))
 (g4':∃ n≥(4:ℤ),(a4 k aB S).grMult (stdSeq (wt3 1 2 2)) n (wt3 1 0 0)≠0)
 (w1:∃ d,(a4 k aB S).grMult (stdSeq (wt3 1 2 2)) 1 d≠0∧k1 (aK k d) 3≠0) :
 (a4 k aB S).qClass (stdSeq (wt3 1 2 2))=rS (wt3 1 2 2) 1+rS (wt3 1 1 1) (r9 2+r9 6)+
  rS (wt3 0 1 2) (r9 4)+rS (wt3 0 0 1) (2*r9 6)+rS (wt3 1 0 0) (r9 8):=by
 let D:=a4 k aB S;let s:=stdSeq (wt3 1 2 2);let F:Finset _:={wt3 1 2 2,wt3 1 1 1,wt3 0 1 2,
  wt3 0 0 1,wt3 1 0 0}
 have ho d (h:d∉F) n:D.grMult s n d=0:=xA (by
  rw[bB aB,n7];simp only[F,lH,lI,not_or] at h
  rcases h with⟨a,b,c,e,f⟩;simp[a,b,c,e,f]) n
 have h1 {x t} (m:(a3 k s).jhMult (aK k x)=1) (p:1≤D.grMult s t x):D.qClass s x=r9 (2*t)∧
  ∀ n,D.grMult s n x=if n=t then 1 else 0:=⟨xB (bB aB _) t m p,(k2 S _ x).2 m
   (by dsimp only[D,s,a4] at p ⊢;omega)⟩
 have q1:=h1 (x:=wt3 1 2 2) (t:=0) (by simp[s,n7]) (by dsimp[D,s];rw[rL S _ 0];simp)
 have q3:=h1 (by simp[s,n7,bK]) g2;obtain⟨n₄,_,z₄⟩:=g4'
 cases(show n₄=4 by have:=hg n₄;dsimp only at this;split_ifs at this<;>omega)
 have q5:=h1 (by simp[s,n7,bK]) (fK z₄)
 have g11:1≤D.grMult s 1 (wt3 1 1 1):=by
  obtain⟨x,a,b⟩:=w1;by_cases c:x=wt3 1 1 1;· subst c;dsimp only[D,s,a4] at a ⊢;omega
  rcases eq_or_ne x (wt3 0 0 1) with rfl|o
  · refine(b ?_).elim;let _:=Classical.decEq k
    rw[n5,(g5 _ _).1,card_eq_zero,filter_eq_empty_iff];intro i _ e
    have h1:((1-2*(cI i:ℤ):ℤ):k)=((3:ℤ):k):=by
     rw[show aZ (krOfTriple k 0 0 1)=1 from rfl] at e;push_cast at e ⊢;exact e
    have:=Int.cast_injective h1;omega
  · exact(a (ho x (by simp only[F,lH,lI,not_or];refine⟨?_,c,?_,o,?_⟩<;>
     (rintro rfl;exact a (by simp[q1.2 1,q3.2 1,q5.2 1,D,s]))) 1)).elim
 have h3 {x} (hx:x=wt3 1 1 1∨x=wt3 0 0 1):
  D.qClass s x=(D.grMult s 1 x:nD)*r9 2+(D.grMult s 3 x:nD)*r9 6∧D.grMult s 1 x+D.grMult s 3 x=2:=by
  have hq:D.qClass s x=(D.grMult s 1 x:nD)*r9 2+(D.grMult s 3 x:nD)*r9 6:=by
   ext r;rw[bR,show ∀ u v:nD,(u+v).coeff r=u.coeff r+v.coeff r from fun _ _=>rfl,xZ,xZ]
   by_cases e2:r=2;· subst e2;simp;rfl
   by_cases e6:r=6;· subst e6;simp[show(6:ℤ)/2=3 by omega];rfl
   simp only[jP (Ne.symm e2),jP (Ne.symm e6),add_zero]
   split_ifs with e<;>[rcases e with⟨m,rfl⟩;rfl]
   have h:=hg ((m+m)/2);dsimp only at h;rw[q1.2,q3.2,q5.2] at h
   suffices (yangianDeform aB S).grMult s ((m+m)/2) x=0 by simp[this]
   dsimp only[D,s,a4] at h ⊢;rcases hx with rfl|rfl<;>(split_ifs at h<;>omega)
  refine⟨hq,?_⟩;have j:=wY (S:=S) (ε:=s) x
  rw[n7,hq,map_add,xE,xE] at j;rcases hx with rfl|rfl<;>simp[bK] at j<;>omega
 have d1:=hg 1;have d3:=hg 3;dsimp only at d1 d3
 rw[q1.2 1,q3.2 1,q5.2 1] at d1;rw[q1.2 3,q3.2 3,q5.2 3] at d3;norm_num at d1 d3
 dsimp only[D,s] at q1 q3 q5 g11 h3 ⊢;obtain⟨e2,s2⟩:=h3 (.inl rfl);obtain⟨e4,s4⟩:=h3 (.inr rfl)
 have v:D.grMult s 1 (wt3 1 1 1)=1∧D.grMult s 3 (wt3 1 1 1)=1∧D.grMult s 1 (wt3 0 0 1)=0∧
  D.grMult s 3 (wt3 0 0 1)=2:=by dsimp only[D,s];omega
 dsimp only[D,s] at v;ext x;by_cases h:x∈F
 · simp only[F,lH,lI] at h
   rcases h with rfl|rfl|rfl|rfl|rfl<;>simp[q1.1,q3.1,q5.1,e2,e4,v,bK]
 · rcases bL aB S s with⟨_,K,u,b⟩
   rw[a8 aB S s x u b,eV fun n _=>by simp[show (yangianDeform aB S).grMult s n x=0 from ho x h n]]
   simp only[F,lH,lI,not_or] at h;rcases h with⟨a,b,c,e,f⟩
   simp[Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm e,Ne.symm f]
private lemma x7 : (a4 k aB (wallSpec3 k 1 zR)).qClass (stdSeq (wt3 1 2 2)) = rS (wt3 1 2 2) 1 + rS
 (wt3 1 1 1) (r9 2 + r9 6) + Finsupp.single (wt3 0 1 2) (r9 4) + rS (wt3 0 0 1) (2 * r9 6) + rS (wt3
 1 0 0) (r9 8) := by
 let S:=wallSpec3 k 1 zR;let D:=a4 k aB S
 let R p (hp:p+1<5) a b:=aL S 5 p hp a b
 have hd21:t8 S f9-t8 S g9=1+X:=by
  simp[DeformSpec.param,S,wallSpec3,mkSpec3,g9,f9,jOne,jTwo]
 have hd31:t8 S s9-t8 S g9=2-X:=by
  simp[DeformSpec.param,S,wallSpec3,mkSpec3,g9,jOne,jThree,map_ofNat];ring1
 have hd32:t8 S s9-t8 S f9=1-2*X:=by
  simp[DeformSpec.param,S,wallSpec3,mkSpec3,f9,jTwo,jThree,map_ofNat];ring1
 have hs:=gP.2.2.2.2.2.2.2.2.2.2;have hl:(stdSeq (wt3 1 2 2)).length=5:=by simp[hs]
 have l32:(f9:ℤ)<jThree:=by simp[f9,jTwo,jThree]
 have l31:(g9:ℤ)<jThree:=by simp[g9,jOne,jThree]
 have l21:(g9:ℤ)<f9:=by simp[g9,f9,jOne,jTwo]
 let A:aP k⟦X⟧ 32:=R 2 (by omega) s9 f9*
  (R 3 (by omega) s9 f9*(R 1 (by omega) s9 f9*(R 2 (by omega) s9 f9*
   (R 0 (by omega) s9 g9*(R 1 (by omega) s9 g9*
    (R 2 (by omega) f9 g9*R 3 (by omega) f9 g9))))))
 have hA:aN S 5 (stdSeq (wt3 1 2 2)) (costdSeq (wt3 1 2 2)) A:=by
  rw[hs,show costdSeq (wt3 1 2 2)=[g9,f9,f9,jThree,jThree] by simp[costdSeq,hs]]
  have st (p:List (iX 3)) (a b:iX 3) q {l M} (w:p.length+(q.length+2)=5) (o:(b:ℤ)<a)
   (h:aN S 5 (p++b::a::q) l M):=aN.step (S:=S) (n:=5) p a b q l (by simp;omega) o M h
  have s8:=st [g9,f9] s9 f9 [s9] rfl l32 (.refl 5 _ rfl);rw[one_mul] at s8
  have h:=st [s9,s9,f9] f9 g9 [] rfl l21 (st [s9,s9] f9 g9 [f9] rfl l21
   (st [s9] s9 g9 [f9,f9] rfl l31 (st [] s9 g9 [s9,f9,f9] rfl l31
   (st [g9,s9] s9 f9 [f9] rfl l32 (st [g9] s9 f9 [s9,f9] rfl l32
   (st [g9,f9,s9] s9 f9 [] rfl l32 s8))))))
  simpa only[A,R,List.cons_append,List.nil_append,List.length_cons,List.length_nil,aJ] using h
 have hF:=q7 S (wt3 1 2 2) hl hA;obtain⟨hfe,hgrA⟩:=xJ S A hd21 hd31 hd32 rfl
 let T1:=l9 (k:=k) k8;let T2:=l9 (k:=k) l3
 let T0:aP k⟦X⟧ 6:=((2-2*X:k⟦X⟧)^4*(3-X)^2*(2+X)^2)•1
 have d0 {P:Prop} [Decidable P] {t:P→k⟦X⟧} {e:k⟦X⟧} (np:¬P) (q:e=0):dite P t (fun _=>e)=0:=
  (kD np).trans q
 have dS {P:Prop} [Decidable P] {t:P→k⟦X⟧} {e x:k⟦X⟧} (np:¬P) (q:e=x):dite P t (fun _=>e)=x:=
  (kD np).trans q
 have hK1:=w5 hfe 6 (by omega) T1 i9 (fun r c _=>by
   have:=r.2;have:=c.2;refine(wR T0 T1 T1 T1 T1 T2 T2 r c).trans ?_
   by_cases w : 6≤r.1∧r.1<6+4∧6≤c.1∧c.1<6+4
   · exact dS (by omega) ((kE (by omega)).trans (by rw[kE w]))
   · refine Eq.trans ?_ (by rw[kD w])
     exact d0 (by omega) (d0 (by omega) (d0 (by omega) (d0 (by omega) (d0 (by omega)
      (d0 (by omega) (d0 (by omega) rfl)))))))
  (fun r c=>by have:=c.2;dsimp only[jO];rw[jP (by omega),jW (by omega)]
               exact zA (i9 r) (kF (show (c.1+6-6)%4=c.1 by omega)))
 have hK2:=(w5 hfe 22 (by omega) T2 l4 (fun r c _=>by
   have:=r.2;have:=c.2;refine(wR T0 T1 T1 T1 T1 T2 T2 r c).trans ?_
   by_cases w : 22≤r.1∧r.1<22+5∧22≤c.1∧c.1<22+5
   · exact dS (by omega) (dS (by omega) (dS (by omega) (dS (by omega) (dS (by omega)
      ((kE (by omega)).trans (by rw[kE w]))))))
   · refine Eq.trans ?_ (by rw[kD w])
     exact d0 (by omega) (d0 (by omega) (d0 (by omega) (d0 (by omega) (d0 (by omega)
      (d0 (by omega) (d0 (by omega) rfl)))))))
  (fun r c=>by have:=c.2;dsimp only[jO];repeat rw[jP (by omega)]
               rw[jW (by omega)];exact zA (l4 r) (kF (show (c.1+22-22)%5=c.1 by omega)))
  ![-1,0,0,-1,1] 4).mpr yM.2
 obtain⟨hT1,z1,z2,z3⟩:=yL (k:=k)
 have hfr1:finrank k (aD 1 T1 2)=2∧finrank k (aD 1 T1 3)=1:=by
  have f0:finrank k (aD 1 (l9 (k:=k) k8) 0)=4:=by rw[bA _ 0 aB];simp
  have g0:=hT1 0;have g1:=hT1 1;have g2:=hT1 2;have g3:=hT1 3
  have m a b (h:(a:ℤ)≤b):=Submodule.finrank_mono (dX 1 (l9 (k:=k) k8) h)
  have:=m 0 1 (by omega);have:=m 1 2 (by omega);have:=m 2 3 (by omega)
  have:=m 3 4 (by omega);dsimp only[aT,T1] at g0 g1 g2 g3 ⊢
  rw[show(0:ℤ)+1=1 from rfl] at g0;rw[show(1:ℤ)+1=2 from rfl] at g1
  rw[show(2:ℤ)+1=3 from rfl] at g2;rw[show(3:ℤ)+1=4 from rfl] at g3;norm_num at g0 g1 g2 g3;omega
 have lt5 {r:ℕ} (w:r<2^(stdSeq (wt3 1 2 2)).length):r<32:=by rw[hl] at w;exact w
 have e32:2^(stdSeq (wt3 1 2 2)).length=32:=by rw[hl];norm_num
 have mJ (v:Fin 4→k) (d:ℕ):(rU S _).symm (fun i=>
   ((of i9).map Int.cast).mulVec v ⟨i.1,lt5 i.2⟩)∈D.jantzenFil _ d↔v∈aD 1 T1 d:=by
  have hf:=hF d
  have m1:((rU S (stdSeq (wt3 1 2 2))).symm fun i=>
    ((of i9).map Int.cast*ᵥv) ⟨i.1,lt5 i.2⟩)∈D.jantzenFil (stdSeq (wt3 1 2 2)) d↔
   (fun i=>((of i9).map Int.cast*ᵥv) ⟨i.1,lt5 i.2⟩)∈
    aD 1 ((reindex (kY e32.symm) (kY e32.symm)) A) d:=
   ⟨fun h=>hf▸⟨_,h,bY _ _⟩,fun h=>let ⟨_,hx,ex⟩:=hf.symm▸h
     (rU S _).injective ((bY _ _).trans ex.symm)▸hx⟩
  rw[m1,xY A hl e32 lt5,hK1 v d]
 have hg2:1≤D.grMult (stdSeq (wt3 1 2 2)) 2 (wt3 0 1 2):=by
  let ι:Hom (a3 k (stdSeq (wt3 0 1 2))) (sC D.tL (stdSeq (wt3 1 2 2))).specializeZero:=
   oR (l6 (rI S _).symm) (wK [s9,s9,f9] f9 g9 rfl [] gP.2.2.2.2.2.2.2.1.symm hs.symm)
  have he:ι.1 ((aV _).symm (k7 _))=(rU S _).symm (fun i=>
   ((of i9).map Int.cast).mulVec ![1,0,0,0] ⟨i.1,lt5 i.2⟩):=(rU S _).injective (funext fun⟨r,hr⟩=>by
    rw[bY];dsimp only[ι,oR,l6,lW,LinearEquiv.coe_coe]
    refine(zB (wV S _ _) ⟨r,hr⟩).trans ((yO gP.2.2.2.2.2.2.2.1.symm hs.symm r hr).trans ?_)
    have ek:=k4 (f:=fun z:Fin 32=>i9 z 0)
     (g:=fun z=>if z.1=1 then 1 else if z.1=2 then -1 else 0) rfl ⟨r,lt5 hr⟩
    have ec:((i9 ⟨r,lt5 hr⟩ 0:ℤ):k)=if r=1 then 1 else if r=2 then -1 else 0:=by
     rw[ek];split_ifs<;>simp
    simp only[mulVec,dotProduct,Fin.sum_univ_four,lA,of_apply,Matrix.cons_val_zero,
     Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,mul_one,mul_zero,add_zero,ec])
  refine yD aB S _ (wt3 0 1 2) 2 ι (he.symm▸(mJ _ 2).mpr (by
    simpa[smul_smul] using smul_mem _ (2:k)⁻¹ (add_mem z2 (dX 1 T1 (by omega) z3))))
   (he.symm▸mt (mJ _ 3).mp fun h3=>by
    have hli:LinearIndependent k ![(⟨![1,0,0,0],h3⟩:aD 1 T1 3),⟨![0,0,-1,0],z3⟩]:=
     Fintype.linearIndependent_iff.mpr fun c e j=>by
      have f p:=zB (zA Subtype.val e) p;have e0:=f 0;have e2:=f 2
      simp[Fin.sum_univ_two] at e0 e2;fin_cases j<;>assumption
    exact absurd hli.fintype_card_le_finrank (by rw[hfr1.2,fZ];omega))
 have hw1:∃ d',D.grMult (stdSeq (wt3 1 2 2)) 1 d'≠0∧k1 (aK k d') 3≠0:=by
  have v2 : ![(0:k),-1,0,1]∉aD 1 T1 2:=fun h2=>absurd
   ((Fintype.linearIndependent_iff.mpr fun c hc j=>by
     have c0:=zB (zA Subtype.val hc) 0;have c1:=zB (zA Subtype.val hc) 1
     have c2:=zB (zA Subtype.val hc) 2;fin_cases j
     · simpa[Fin.sum_univ_three] using c1
     · simpa[Fin.sum_univ_three] using c0
     · simp[Fin.sum_univ_three] at c0 c2;change c 2=0;linear_combination c0-c2 :
     LinearIndependent k ![(⟨![0,-1,0,1],h2⟩:aD 1 T1 2),⟨![2,0,1,0],z2⟩,
      ⟨![0,0,-1,0],dX 1 T1 (by omega) z3⟩]).fintype_card_le_finrank) (by simp[hfr1.1])
  exact xX hl lt5 ((mJ _ 1).mpr z1) (mt (mJ _ 2).mp v2) fun _ _=>rfl
 refine y1 S (fun n=>(hgrA n).symm.trans ?_) hg2 (w9 S A hs hA hK2) hw1
 have ho:∀ d',d'∉({wt3 1 2 2,wt3 1 1 1,wt3 0 1 2,wt3 0 0 1,wt3 1 0 0} : Finset _)→
  D.grMult (stdSeq (wt3 1 2 2)) n d'=0:=fun d' h=>xA (by
  rw[bB aB,n7];simp only[lH,lI,not_or] at h
  rcases h with⟨a,b,c,e,f⟩;simp[a,b,c,e,f]) _
 have hfr:=fO aB S (wt3 1 2 2) hF n {wt3 1 2 2,wt3 1 1 1,wt3 0 1 2,wt3 0 0 1,wt3 1 0 0}
  fun d' h=>Classical.not_not.mp fun x=>h (ho d' x)
 have hds:let f x:=finrank k (aK k x).V;f (wt3 1 2 2)=12∧f (wt3 0 1 2)=6∧
  f (wt3 1 1 1)=4∧f (wt3 0 0 1)=2∧f (wt3 1 0 0)=2:=⟨g4 1 2 2,g4 0 1 2,g4 1 1 1,g4 0 0 1,g4 1 0 0⟩
 rw[x9 A hl e32 n,lP (by simp[bK]),lP (by simp[bK]),lP (by simp[bK]),
  lP (by simp[bK]),sum_singleton] at hfr
 simp only[hds] at hfr;dsimp only[D,a4] at hfr ⊢;omega
omit [CharZero k] in
private lemma xW {c : k} (hc : c ≠ 0) : psVal (rC c * X : k⟦X⟧) = 1 := by
 have hu:IsUnit (rC c:k⟦X⟧):=isUnit_iff_constantCoeff.mpr (Ne.isUnit (by simpa
   using hc))
 exact(iA (mN hu.ne_zero mO) 1).mpr ⟨hu.unit,by simp⟩

/-- Exact deformed class `[M(1, 2, 2)]_t` on the higher resonance wall `wallSpec3 k c_1 hc_1`
(`u(z) = (0, 1 + c_1 z, 2 - c_1 z)`, `2 c_1 + c_2 = 0`) for every `c_1 /= 0`. -/
theorem qClass_m122_higher_wall {c₁ : k} (hc₁ : c₁ ≠ 0) :
    (yangianDeform (m := 3) le_rfl (wallSpec3 k c₁ hc₁)).qClass (stdSeq (wt3 1 2 2)) =
      Finsupp.single (wt3 1 2 2) 1 +
      Finsupp.single (wt3 1 1 1) (LaurentPolynomial.T 2 + LaurentPolynomial.T 6) +
      Finsupp.single (wt3 0 1 2) (LaurentPolynomial.T 4) +
      Finsupp.single (wt3 0 0 1) (2 * LaurentPolynomial.T 6) +
      Finsupp.single (wt3 1 0 0) (LaurentPolynomial.T 8) := by
 have hs:HasSubst (rC c₁*X):=HasSubst.of_constantCoeff_zero' (by simp)
 refine(q9 aB (wallSpec3 k 1 zR) (wallSpec3 k c₁ hc₁)
   (mN (fun h=>hc₁ (by simpa using zA fE h)) mO) (xW hc₁)
   (fun⟨a,_,_⟩ ⟨b,_,_⟩=>?_)
   _).trans x7
 rw[←n0 hs]
 rcases(show a=1∨a=2∨a=3 by omega) with rfl | rfl | rfl<;>
  rcases(show b=1∨b=2∨b=3 by omega) with rfl | rfl | rfl<;>
  simp[DeformSpec.param,wallSpec3,mkSpec3,map_ofNat,substAlgHom_X]

/-- Disproof of Conjecture 2.19 on the higher resonance wall `wallSpec3 k c_1 hc_1` (`2 c_1 + c_2 =
0`, where `d_1`, `d_2`, and `d_1 + d_2` all have uniform valuation `1`). -/
theorem not_associativity_higher_wall {c₁ : k} (hc₁ : c₁ ≠ 0)
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ)
    (star : DeformedKGroup (intervalJ 3) →ₗ[LaurentPolynomial ℤ]
      DeformedKGroup (intervalJ 3) →ₗ[LaurentPolynomial ℤ] DeformedKGroup (intervalJ 3)) :
    ¬ IsAssociativeJantzenProduct
        (yangianDeform (m := 3) le_rfl (wallSpec3 k c₁ hc₁)) twoGamma star := by
 intro ha;let S:=wallSpec3 k c₁ hc₁;let D:=a4 k aB S
 let δ₁:=S.shift f9-S.shift g9;have hδ₁ : δ₁≠0:=S.adj_ne g9 f9 rfl
 have hv₁:psVal δ₁=1:=by
  simpa[δ₁,S,wallSpec3,mkSpec3,g9,f9,jOne,jTwo] using xW hc₁
 have hv₂:psVal (S.shift s9-S.shift f9)=1:=by
  rw[show S.shift jThree-S.shift f9=rC (-2*c₁)*X by
   simp[S,wallSpec3,mkSpec3,f9,jTwo,jThree,map_neg,map_mul,map_ofNat];ring]
  exact xW (mN (neg_ne_zero.mpr mM) hc₁)
 have hd21:t8 S f9-t8 S g9=1+δ₁:=by
  simp[DeformSpec.param,δ₁,g9,f9,jOne,jTwo];ring
 have hc0:fE δ₁=0:=by simp[δ₁,S.const_zero]
 let ε : List (iX 3):=[s9,s9,f9,g9,f9]
 have hwt:seqWeight ε=wt3 1 2 2:=by
  ext ⟨x,_,_⟩;rcases(show x=1∨x=2∨x=3 by omega) with rfl | rfl | rfl<;>
   simp[ε,seqWeight,wt3,g9,f9,jOne,jTwo,jThree,zT]
 rcases gP with⟨_,s100,s010,_,s110,_,_,s012,s112,_,s122⟩
 have l32:(f9:ℤ)<jThree:=by simp[f9,jTwo,jThree]
 have l31:(g9:ℤ)<jThree:=by simp[g9,jOne,jThree]
 have l21:(g9:ℤ)<f9:=by simp[g9,f9,jOne,jTwo]
 have hA₁:aN S 5 (stdSeq (wt3 1 2 2)) ε (aL S 5 3 (by omega) f9 g9):=by
  rw[s122];simpa[one_mul] using aN.step (S:=S) (n:=5) [s9,s9,f9] f9 g9
   [] ε rfl l21 (1:aP k⟦X⟧ 32) (aN.refl 5 _ rfl)
 let R p (hp:p+1<5):=aL S 5 p hp
 let A₂:=R 2 (by omega) s9 f9*(R 3 (by omega) s9 f9*(R 1 (by omega) s9 f9*
   (R 2 (by omega) s9 f9*(R 0 (by omega) s9 g9*(R 1 (by omega) s9 g9*
     R 2 (by omega) f9 g9)))))
 have hA₂:aN S 5 ε (costdSeq (wt3 1 2 2)) A₂:=by
  rw[show costdSeq (wt3 1 2 2)=[g9,f9,f9,jThree,jThree] by simp[costdSeq,s122]]
  have st (p:List (iX 3)) (a b:iX 3) q {l M} (w:p.length+(q.length+2)=5) (o:(b:ℤ)<a)
   (h:aN S 5 (p++b::a::q) l M):=aN.step (S:=S) (n:=5) p a b q l (by simp;omega) o M h
  have s7:=st [g9,f9] s9 f9 [s9] rfl l32 (.refl 5 _ rfl);rw[one_mul] at s7
  have h:=st [s9,s9] f9 g9 [f9] rfl l21 (st [s9] s9 g9 [f9,f9] rfl l31
   (st [] s9 g9 [s9,f9,f9] rfl l31
   (st [g9,s9] s9 f9 [f9] rfl l32
   (st [g9] s9 f9 [s9,f9] rfl l32
   (st [g9,f9,s9] s9 f9 [] rfl l32 s7)))))
  simpa only[A₂,R,List.cons_append,List.nil_append,List.length_cons,List.length_nil,aJ] using h
 have hm1:=qClass_m122_higher_wall hc₁
 have hm0:D.qClass (stdSeq (wt3 0 1 2))=rS (wt3 0 1 2) 1+rS (wt3 0 0 1) (r9 4):=by
   simpa[D,S,hv₂] using q8 S
 let x (i:Fin 32):k⟦X⟧:=if i=1 then 1+δ₁ else if i=2 then -1 else if i=4 then -δ₁ else 0
 have hmd:D.qClass ε (wt3 0 1 2)=1:=xP (by omega) x hwt hδ₁ hc0 hd21 rfl hA₁ hA₂ [f9]
  (funext fun⟨v,hv⟩=>by
   rw[wW,hd21,xC];rcases(by have:=k4 (f:=fun z:Fin 32=>if z.1∈([1,2,4]:List ℕ) then 0
     else if d9 0 z.1∈([1,2,4]:List ℕ) then 1 else 0) (g:=fun _=>0) rfl ⟨v,hv⟩
                            simp only[List.mem_cons,List.not_mem_nil,or_false] at this
                            split_ifs at this<;>tauto:
    v=1∨v=2∨v=4∨(v≠1∧v≠2∧v≠4)∧d9 0 v≠1∧d9 0 v≠2∧d9 0 v≠4) with rfl|rfl|rfl|⟨u,w⟩
   · simp[x,l7,d9,Fin.ext_iff]
   · simp[x,l7,d9,Fin.ext_iff];ring1
   · simp[x,l7,d9,Fin.ext_iff];ring1
   · simp[x,l7,Fin.ext_iff,u,w])
  (fun i=>by
   let y (j:Fin 32):k⟦X⟧:=if j.1=2 then 2+δ₁ else if j.1=4 then -(2+δ₁) else 0
   have hy:aL S 5 2 (by omega) f9 g9*ᵥy=(-δ₁)•y:=funext fun⟨v,hv⟩=>by
    rw[wW,hd21,xC];rcases(by have:=k4 (f:=fun z:Fin 32=>if z.1=2∨z.1=4 then 0
      else if d9 1 z.1=2∨d9 1 z.1=4 then 1 else 0) (g:=fun _=>0) rfl ⟨v,hv⟩
                             dsimp only at this;split_ifs at this<;>tauto:
     v=2∨v=4∨v≠2∧v≠4∧d9 1 v≠2∧d9 1 v≠4) with rfl|rfl|u<;>simp_all[y,l7,d9]<;>ring1
   change δ₁∣(A₂*ᵥy) i;simp only[A₂,R,←zS,hy,mX,bJ,a9,neg_mul]
   exact dvd_neg.mpr (dvd_mul_right _ _))
  [s9,s9] [s9,s9,f9] [] s012.symm rfl s012.symm s122.symm
  (fun⟨v,hv⟩=>by
   rw[xC];rcases(by have:=k4 (f:=fun z:Fin 32=>if z.1=1∨z.1=2∨z.1=4 then 0
     else if d9 0 z.1=2∨d9 0 z.1=4 then 1 else 0) (g:=fun _=>0) rfl ⟨v,hv⟩
                    dsimp only at this;split_ifs at this<;>tauto:
    v=1∨v=2∨v=4∨v≠1∧v≠2∧v≠4∧d9 0 v≠2∧d9 0 v≠4) with rfl|rfl|rfl|u<;>simp_all[l7,d9])
  (by rw[hm1,hv₁];simp[bK]) (by simp[n7,bK])
 obtain⟨b,c,hq⟩:=yG ha (dA:=wt3 0 1 2) (dB:=wt3 1 0 0) (dC:=wt3 0 1 0)
  (dAB:=wt3 1 1 2) (dBC:=wt3 1 1 0) (dT:=wt3 1 2 2) (v:=1)
  (by rw[s012,s100,s112];rfl) (by rw[s112,s010]) (by rw[s012,s110,s122];rfl)
  (by have hp:=fU S;rw[s100,s010,pY,hp.2.1,hp.1,xQ,
    show S.shift _-S.shift _=δ₁ from rfl,hv₁];ext d';simp[zJ])
 have hi:=f5 (dTop:=wt3 1 2 2) (dMid:=wt3 0 1 2) (dBot:=wt3 0 0 1)
  Nat.one_pos hq (xO hwt hA₁ hA₂) (by rw[hm1];simp[bK]) (by rw[hm0];simp[bK])
  hmd (by rw[hm1];simp[bK]) (by rw[hm0];simp[bK])
  (e7 aB S ε _) 8
 rw[show D.qClass (stdSeq (wt3 1 2 2)) (wt3 0 0 1)=r9 6+r9 6 by
  rw[hm1];simp[bK,two_mul],show D.qClass (stdSeq (wt3 0 1 2)) (wt3 0 0 1)=r9 4 by rw[hm0];simp[bK],
  sub_mul,one_mul,←dL] at hi
 have ca (x y:nD):(x+y).coeff 8=x.coeff 8+y.coeff 8:=rfl
 have cs (x y:nD):(x-y).coeff 8=x.coeff 8-y.coeff 8:=rfl;rw[ca,ca,cs,nK,nK,nK] at hi;norm_num at hi

/-- Disproof of Conjecture 2.20 on the higher resonance wall `wallSpec3 k c_1 hc_1` (`c_1 /= 0`). -/
theorem not_strong_associativity_higher_wall {c₁ : k} (hc₁ : c₁ ≠ 0)
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ) :
    ¬ StrongAssociativityConjecture
        (yangianDeform (m := 3) le_rfl (wallSpec3 k c₁ hc₁)) twoGamma :=
  fun hS=>let ⟨st,h⟩:=strong_assoc_implies_assoc hS
    not_associativity_higher_wall hc₁ twoGamma st h

end HigherResonanceWall

end Arxiv240213544

namespace OMA.S_arxiv_2402_13544

open scoped TensorProduct PowerSeries LaurentSeries

private abbrev p0 := Arxiv240213544.BialgRep
private abbrev o8 := @Arxiv240213544.ConsistentGCDeformation
private def o1 {A R : Type} [Ring A] [Bialgebra ℚ A] [CommRing R] [Algebra ℚ R]
 (M : p0 ℚ A R) : BialgRep ℚ A R :=
 @BialgRep.mk _ _ _ _ _ _ _ _ M.1 M.2 M.3 M.4 M.5 M.6
private noncomputable def o2 {A : Type} [Ring A] [Bialgebra ℚ A]
 {M N : p0 ℚ A ℚ⟦X⟧}
 (f : M.toLaurent.Iso N.toLaurent) : (o1 M).toLaurent.Iso (o1 N).toLaurent:=⟨f.1,f.2⟩
private noncomputable def o3 {A : Type} [Ring A] [Bialgebra ℚ A]
 {C0 : p0 ℚ A ℚ → Prop} {C : BialgRep ℚ A ℚ → Prop} {J : Set ℤ}
 {P0 : Arxiv240213544.PBWTheory C0 J} (P : PBWTheory C J) (hP : ∀ j, P.L j = o1 (P0.L j))
 (D0 : o8 P0) : ConsistentGCDeformation P :=
 ⟨fun j=>o1 (D0.tL j),D0.2,D0.3,fun j=>let⟨e⟩:=D0.4 j;⟨hP j▸⟨e.1,e.2⟩⟩,fun i j=>o2 (D0.5 i j),
  fun i j f=>D0.6 i j ⟨f.1,f.2⟩,D0.7,D0.8,D0.9,
  fun i j=>let⟨u,h⟩:=D0.10 i j;⟨u,LinearMap.ext (DFunLike.congr_fun h)⟩,fun i j l a b=>by
   obtain⟨u,h⟩:=D0.11 i j l a b
   have tE (X Y:p0 ℚ A ℚ⟦X⟧):BialgRep.toLaurentTensorEquiv (o1 X) (o1 Y)=
    Arxiv240213544.BialgRep.toLaurentTensorEquiv X Y:=rfl
   have sH (X Y Z:p0 ℚ A ℚ⟦X⟧)
    (f:Arxiv240213544.BialgRep.Iso (X.tensor Y).toLaurent (Y.tensor X).toLaurent):
    BialgRep.swapHead (o1 X) (o1 Y) (o1 Y) (o1 X) (o1 Z) (o2 f).toLinearEquiv=
     Arxiv240213544.BialgRep.swapHead X Y Y X Z f.toLinearEquiv:=by
    unfold BialgRep.swapHead Arxiv240213544.BialgRep.swapHead;simp only[tE];rfl
   have sT (X Y Z:p0 ℚ A ℚ⟦X⟧)
    (f:Arxiv240213544.BialgRep.Iso (Y.tensor Z).toLaurent (Z.tensor Y).toLaurent):
    BialgRep.swapTail (o1 X) ((o1 Y).tensor (o1 Z)) ((o1 Z).tensor (o1 Y)) (o2 f).toLinearEquiv=
     Arxiv240213544.BialgRep.swapTail X (Y.tensor Z) (Z.tensor Y) f.toLinearEquiv:=by
    change BialgRep.swapTail (o1 X) (o1 (Y.tensor Z)) (o1 (Z.tensor Y)) f.toLinearEquiv=_
    unfold BialgRep.swapTail Arxiv240213544.BialgRep.swapTail;rw[tE,tE];rfl
   have c3 {U V W Z:Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℚ⸨X⸩ U] [Module ℚ⸨X⸩ V] [Module ℚ⸨X⸩ W] [Module ℚ⸨X⸩ Z] {a₁ a₂:U≃ₗ[ℚ⸨X⸩]V}
    {b₁ b₂:V≃ₗ[ℚ⸨X⸩]W} {c₁ c₂:W≃ₗ[ℚ⸨X⸩]Z} (p:a₁=a₂) (q:b₁=b₂) (r:c₁=c₂):
    ((a₁.trans b₁).trans c₁).toLinearMap=((a₂.trans b₂).trans c₂).toLinearMap:=by subst p q r;rfl
   exact⟨u,(c3 (sH _ _ _ (D0.5 i j)) (sT _ _ _ (D0.5 i l)) (sH _ _ _ (D0.5 j l))).trans (h.trans
    (congrArg (algebraMap ℚ⟦X⟧ ℚ⸨X⸩ (u:ℚ⟦X⟧)•·) (c3 (sT _ _ _ (D0.5 j l)) (sH _ _ _ (D0.5 i l)) (sT
    _ _ _ (D0.5 i j))).symm))⟩⟩

/-- Disproof of Conjecture 2.19 (Associativity Conjecture) of Fujita and Hernandez. -/
private theorem not_main : ¬ (type_of% @OMA.S_arxiv_2402_13544.main) := by
 intro H;let A:=Arxiv240213544.YangianBialg ℚ;let J:=Arxiv240213544.intervalJ 3
 let tR {R:Type} [CommRing R] [Algebra ℚ R]:=o1 (A:=A) (R:=R)
 let fR (M:BialgRep ℚ A ℚ):p0 ℚ A ℚ:=
  @Arxiv240213544.BialgRep.mk _ _ _ _ _ _ _ _ M.1 M.2 M.3 M.4 M.5 M.6
 let C (M:BialgRep ℚ A ℚ):=Arxiv240213544.yangianCat ℚ 3 (fR M)
 have s0:=Arxiv240213544.yangianCat_isMonoidalSerreSubcat (k:=ℚ) (m:=3) le_rfl
 have hC:IsMonoidalSerreSubcat C:=⟨fun M=>s0.1 (fR M),fun h ⟨e⟩=>s0.2 h ⟨⟨e.1,e.2⟩⟩,
  fun _ _=>s0.3 _ _,fun _ _=>s0.4 _ _,fun {M} f W h=>
   @Arxiv240213544.IsMonoidalSerreSubcat.ext_closed _ _ _ _ _ _ s0 (fR M) f W h,s0.6,s0.7⟩
 have hL {R:Type} [CommRing R] [Algebra ℚ R] (F:J→ p0 ℚ A R) l :
  BialgRep.ofList (fun j=>tR (F j)) l=tR (Arxiv240213544.BialgRep.ofList F l):=by
  induction l with | nil=>rfl | cons _ _ i=>dsimp[BialgRep.ofList];rw[i];rfl
 have hj (M S:p0 ℚ A ℚ):(tR M).jhMult (tR S)=M.jhMult S:=
  congrArg sSup<|Set.ext fun _=>exists_congr fun _=>exists_congr fun _=>
   exists_congr fun _=>and_congr_right fun _=>by
    simp_rw[show ∀ U V a b,Nonempty (((tR M).subquotRep U V a b).Iso (tR S))↔
     Nonempty ((M.subquotRep U V a b).Iso S) from
     fun _ _ _ _=>⟨fun⟨e⟩=>⟨⟨e.1,e.2⟩⟩,fun⟨e⟩=>⟨⟨e.1,e.2⟩⟩⟩]
 let P0:=Arxiv240213544.yangianPBW ℚ 3 le_rfl
 let P:PBWTheory C J:=⟨fun j=>tR (P0.L j),P0.2,fun d=>tR (P0.3 d),P0.4,P0.5,
  fun d=>by rw[hL];obtain⟨W,a,b,c,⟨e⟩⟩:=P0.6 d;exact⟨W,a,b,c,⟨⟨e.1,e.2⟩⟩⟩,
  fun S h ⟨a,b⟩=>let⟨d,⟨e⟩⟩:=P0.7 (fR S) h ⟨a,b⟩;⟨d,⟨⟨e.1,e.2⟩⟩⟩,
  fun⟨e⟩=>P0.8 ⟨⟨e.1,e.2⟩⟩,fun d=>by rw[hL,hj];exact P0.9 d,
  fun n h=>P0.10 n (by rwa[hL,hj] at h)⟩
 obtain⟨D0,hD0⟩:∃ D0:o8 P0,
  ∀ g,¬Arxiv240213544.AssociativityConjecture D0 g:=⟨_,Arxiv240213544.not_associativity_resonant⟩
 let D:ConsistentGCDeformation P:=o3 P (fun _=>rfl) D0
 have hD l:BialgRep.ofList D.tL l=tR (.ofList D0.tL l):=hL D0.tL l
 let LV (M:BialgRep ℚ A ℚ⟦X⟧):=M.toLaurent.V
 let L0 (M:p0 ℚ A ℚ⟦X⟧):=M.toLaurent.V
 have sw (p:List J) i j q:HEq (D.adjSwap p i j q).1 (D0.adjSwap p i j q).1:=by
  induction p with
  | nil=>
   change HEq (BialgRep.swapHead _ _ _ _ (.ofList D.tL q) _).1 _;rw[hD q];rfl
  | cons a _ ih=>
   have u {X Y:_} {X' Y'} (p:X'=tR X) (q:Y'=tR Y) (f:LV X' ≃ₗ[ℚ⸨X⸩] LV Y')
    (g:L0 X ≃ₗ[ℚ⸨X⸩] L0 Y) (h:HEq f.1 g.1) :
    HEq (BialgRep.swapTail (D.tL a) X' Y' f).1
     (Arxiv240213544.BialgRep.swapTail (D0.tL a) X Y g).1:=by
    subst p q;cases LinearEquiv.toLinearMap_injective (eq_of_heq h);rfl
   exact u (hD _) (hD _) (D.adjSwap _ i j q) (D0.adjSwap _ i j q) ih
 have tr {X Y Z:_} {X' Y' Z'} (u:X'=tR X) (v:Y'=tR Y) (w:Z'=tR Z)
  (f:LV X' ≃ₗ[ℚ⸨X⸩] LV Y') (f0:L0 X ≃ₗ[ℚ⸨X⸩] L0 Y) (g:LV Y' ≃ₗ[ℚ⸨X⸩] LV Z')
  (g0:L0 Y ≃ₗ[ℚ⸨X⸩] L0 Z) (a:HEq f.1 f0.1) (b:HEq g g0):HEq (f.trans g) (f0.trans g0):=by
  subst u v w;cases eq_of_heq b;cases LinearEquiv.toLinearMap_injective (eq_of_heq a);rfl
 have rf l:HEq (LinearEquiv.refl ℚ⸨X⸩ (LV (.ofList D.tL l)))
  (LinearEquiv.refl ℚ⸨X⸩ (L0 (.ofList D0.tL l))):=by rw[hD l];rfl
 have cs {X Y:_} {X' Y'} (u:X'=tR X) (v:Y'=tR Y) :
  (∀ g:LV X' ≃ₗ[ℚ⸨X⸩] LV Y',∃ g0:L0 X ≃ₗ[ℚ⸨X⸩] L0 Y,HEq g g0)∧
  (∀ g0:L0 X ≃ₗ[ℚ⸨X⸩] L0 Y,∃ g:LV X' ≃ₗ[ℚ⸨X⸩] LV Y',HEq g g0):=by
  subst u v;exact⟨fun g=>⟨g,.rfl⟩,fun g=>⟨g,.rfl⟩⟩
 have it a b f f0 (h:HEq f f0):D.Intertwines a b f↔D0.Intertwines a b f0:=⟨fun x=>by
  induction x with
  | refl l=>cases eq_of_heq ((rf l).symm.trans h);exact .refl l
  | step p i j q l g u _ ih=>
   obtain⟨g0,v⟩:=(cs (hD _) (hD l)).1 g
   cases eq_of_heq ((tr (hL ..) (hL ..) (hL ..) _ _ g g0 (sw p i j q) v).symm.trans h)
   exact .step p i j q l g0 (u.elim .inl fun w=>.inr ⟨w.1,w.2⟩) (ih _ v),
  fun x=>by
   induction x with
   | refl l=>cases eq_of_heq (h.trans (rf l).symm);exact .refl l
   | step p i j q l g0 u _ ih=>
    obtain⟨g,v⟩:=(cs (hD _) (hD l)).2 g0
    cases eq_of_heq (h.trans (tr (hL ..) (hL ..) (hL ..) _ _ g g0 (sw p i j q) v).symm)
    exact .step p i j q l g (u.elim .inl fun w=>.inr ⟨w.1,w.2⟩) (ih _ v)⟩
 have hI {X Y Z:_} {X' Y' Z'} (P1:(LV X' ≃ₗ[ℚ⸨X⸩] LV Y')→Prop)
  (P2:(L0 X ≃ₗ[ℚ⸨X⸩] L0 Y)→Prop) (Q1:(LV Y' ≃ₗ[ℚ⸨X⸩] LV Z')→Prop)
  (Q2:(L0 Y ≃ₗ[ℚ⸨X⸩] L0 Z)→Prop) (n : ℤ) (a:X'=tR X) (b:Y'=tR Y) (c:Z'=tR Z)
  (u:∀ f g,HEq f g→(P1 f↔P2 g)) (v:∀ f g,HEq f g→(Q1 f↔Q2 g)) :
  HEq (⨆ (a:{f // P1 f}) (b:{g // Q1 g}),(((⨆ m, zScale m (X'.lattice.map (BialgRep.toPSLinearMap
   a.1.1))⊓ zScale (n-m) (Z'.lattice.comap (BialgRep.toPSLinearMap b.1.1))).comap
   Y'.latEmbed).restrictScalars ℚ).map Y'.evZero) (⨆ (a:{f // P2 f}) (b:{g // Q2 g}),(((⨆ m,
   Arxiv240213544.zScale m (X.lattice.map (Arxiv240213544.BialgRep.toPSLinearMap a.1.1))⊓
   Arxiv240213544.zScale (n-m) (Z.lattice.comap (Arxiv240213544.BialgRep.toPSLinearMap
   b.1.1))).comap Y.latEmbed).restrictScalars ℚ).map Y.evZero):=by
  subst a b c;exact heq_of_eq (le_antisymm
   (iSup₂_le fun a b=>le_iSup₂_of_le ⟨a.1,(u _ _ .rfl).1 a.2⟩ ⟨b.1,(v _ _ .rfl).1 b.2⟩ le_rfl)
   (iSup₂_le fun a b=>le_iSup₂_of_le ⟨a.1,(u _ _ .rfl).2 a.2⟩ ⟨b.1,(v _ _ .rfl).2 b.2⟩ le_rfl))
 have sq {M:_} {M'} (e:M'=tR M) (U' V':Submodule ℚ M'.V) (U V:Submodule ℚ M.V)
  (a:HEq U' U) (b:HEq V' V) d :
  (⨆ (p:M'.IsSubrep U') (q:M'.IsSubrep V'),(M'.subquotRep V' U' q p).jhMult (P.head d))=
  ⨆ (p:M.IsSubrep U) (q:M.IsSubrep V),(M.subquotRep V U q p).jhMult (P0.head d):=by
  subst e;cases eq_of_heq a;cases eq_of_heq b
  exact iSup_congr fun p=>iSup_congr fun q=>hj (M.subquotRep V U q p) (P0.head d)
 have hq ε : D.qClass ε=D0.qClass ε:=by
  let s1:=stdSeq (seqWeight ε);let s2:=costdSeq (seqWeight ε)
  have f (n : ℤ):HEq (D.jantzenFil ε n) (D0.jantzenFil ε n):=
   hI (D.Intertwines s1 ε) (D0.Intertwines s1 ε) (D.Intertwines ε s2)
    (D0.Intertwines ε s2) n (hD s1) (hD ε) (hD s2) (it s1 ε) (it ε s2)
  unfold ConsistentGCDeformation.qClass Arxiv240213544.ConsistentGCDeformation.qClass
  refine finsum_congr fun n=>finsum_congr fun d=>?_
  have e:=sq (congrArg BialgRep.specializeZero (hD ε)) (D.jantzenFil ε n) (D.jantzenFil ε (n+1))
   (D0.jantzenFil ε n) (D0.jantzenFil ε (n+1)) (f n) (f (n+1)) d
  unfold ConsistentGCDeformation.grMult Arxiv240213544.ConsistentGCDeformation.grMult;rw[e]
 obtain⟨g,k,s,p,a⟩:=H ℚ A C hC J P D
 exact hD0 g ⟨k,s,fun x y=>by
  simpa only[show ∀ d:J→₀ ℕ,stdSeq d=Arxiv240213544.stdSeq d from fun _=>rfl,hq] using p x y,a⟩
end OMA.S_arxiv_2402_13544

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_13544.main) :=
  OMA.S_arxiv_2402_13544.not_main
