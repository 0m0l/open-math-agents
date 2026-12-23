import OMAStatements.S_mo_514421

noncomputable section

open TensorProduct Module.DirectLimit
open scoped Pointwise

namespace OMA.Counterexample

universe u
variable {A : Type u} [CommRing A]

structure Chain (A : Type u) [CommRing A] where
  x : ℕ → A
  r : ℕ → A
  c : ℕ → A
  rel : ∀ i, r i * x i = x (i+1) * c i

namespace Chain

variable (d : Chain A)

def coeff (i j : ℕ) : A := ∏ k ∈ Finset.Ico i j, d.r k

lemma coeff_mul (i j k : ℕ) (h : i ≤ j) (h' : j ≤ k) :
    d.coeff i j * d.coeff j k = d.coeff i k :=
  Finset.prod_Ico_consecutive d.r h h'

@[simp] lemma coeff_step (i : ℕ) : d.coeff i (i+1) = d.r i := by
  simp [coeff]

lemma compatible (i j : ℕ) (h : i ≤ j) : d.x j ∣ d.coeff i j * d.x i := by
  induction j, h using Nat.le_induction with
  | base => simp [coeff]
  | succ j hj ih =>
    rw [← d.coeff_mul i j (j+1) hj (Nat.le_succ _), coeff_step]
    obtain ⟨z,hz⟩ := ih
    rw [mul_comm (d.coeff i j), mul_assoc, hz, ← mul_assoc, d.rel, mul_assoc]
    exact dvd_mul_right _ _

abbrev J (i : ℕ) := Ideal.span {d.x i}
abbrev G (i : ℕ) := A ⧸ d.J i

def trans (i j : ℕ) (h : i ≤ j) : d.G i →ₗ[A] d.G j :=
  Submodule.mapQ (d.J i) (d.J j) (d.coeff i j • LinearMap.id) (by
    intro a ha
    change d.coeff i j * a ∈ d.J j
    rw [J, Ideal.mem_span_singleton]
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (d.compatible i j h) b)

lemma trans_mk (i j : ℕ) (h : i ≤ j) (a : A) :
    d.trans i j h (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (d.coeff i j * a) :=
  rfl

instance : DirectedSystem d.G (fun i j h => d.trans i j h) where
  map_self i x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [trans_mk, coeff]
  map_map k j i hij hjk x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [trans_mk, trans_mk, trans_mk, ← mul_assoc, mul_comm (d.coeff j k), d.coeff_mul _ _ _ hij hjk]

abbrev C := Module.DirectLimit d.G d.trans

def gen (i : ℕ) : d.C := of A ℕ d.G d.trans i (Ideal.Quotient.mk _ 1)

variable {M : Type u} [AddCommGroup M] [Module A M]

lemma stage_zero (i : ℕ) (z : M) :
    (Ideal.Quotient.mk (d.J i) 1 ⊗ₜ[A] z) = 0 ↔ ∃ w : M, d.x i • w = z := by
  rw [← (quotTensorEquivQuotSMul M (d.J i)).injective.eq_iff, map_zero,
    quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.Quotient.mk_eq_zero,
    J, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

lemma stage_surj (i : ℕ) (z : d.G i ⊗[A] M) :
    ∃ w : M, Ideal.Quotient.mk (d.J i) 1 ⊗ₜ[A] w = z := by
  let e := quotTensorEquivQuotSMul M (d.J i)
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (e z)
  refine ⟨w, e.injective ?_⟩
  simpa [e] using hw

lemma repr (z : d.C ⊗[A] M) : ∃ (i : ℕ) (w : M), d.gen i ⊗ₜ[A] w = z := by
  let e := directLimitLeft d.trans M
  obtain ⟨i,v,hv⟩ := exists_of (e z)
  obtain ⟨w,rfl⟩ := d.stage_surj i v
  refine ⟨i,w,e.injective ?_⟩
  rw [← hv]
  exact directLimitLeft_tmul_of d.trans M (i := i) (Ideal.Quotient.mk (d.J i) 1) w

lemma transfer (i j : ℕ) (h : i ≤ j) (w : M) :
    (d.trans i j h).rTensor M (Ideal.Quotient.mk (d.J i) 1 ⊗ₜ[A] w) =
      Ideal.Quotient.mk (d.J j) 1 ⊗ₜ[A] (d.coeff i j • w) := by
  rw [LinearMap.rTensor_tmul, trans_mk, mul_one, ← smul_tmul]
  simp [Algebra.smul_def]

lemma move (i j : ℕ) (h : i ≤ j) (w : M) :
    d.gen j ⊗ₜ[A] (d.coeff i j • w) = d.gen i ⊗ₜ[A] w := by
  apply (directLimitLeft d.trans M).injective
  rw [gen, gen, directLimitLeft_tmul_of, directLimitLeft_tmul_of, ← d.transfer i j h w]
  exact of_f

lemma eventual (i : ℕ) (w : M) (h : d.gen i ⊗ₜ[A] w = 0) :
    ∃ j, i ≤ j ∧ ∃ v : M, d.x j • v = d.coeff i j • w := by
  apply_fun directLimitLeft d.trans M at h
  rw [gen, directLimitLeft_tmul_of, map_zero] at h
  obtain ⟨j,hj,he⟩ := of.zero_exact h
  rw [d.transfer, d.stage_zero] at he
  exact ⟨j,hj,he⟩

lemma annihilate (i : ℕ) (w : M) : d.gen i ⊗ₜ[A] (d.x i • w) = 0 := by
  apply (directLimitLeft d.trans M).injective
  rw [gen, directLimitLeft_tmul_of, (d.stage_zero _ _).mpr ⟨w,rfl⟩, map_zero, map_zero]

variable {N : Type u} [AddCommGroup N] [Module A N]

theorem injective_on_tests (g : N →ₗ[A] M) (hg : Function.Injective g)
    (ht : ∀ (i : ℕ) (p : M), d.x i • p ∈ LinearMap.range g → d.c i • p ∈ LinearMap.range g) :
    Function.Injective (g.lTensor d.C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨i,w,rfl⟩ := d.repr z
  rw [LinearMap.lTensor_tmul] at hz
  obtain ⟨j,hj,v,hv⟩ := d.eventual i _ hz
  obtain ⟨a,ha⟩ := ht j v ⟨d.coeff i j • w, by rw [map_smul, hv]⟩
  have he : d.r j • (d.coeff i j • w) = d.x (j+1) • a := by
    apply hg
    rw [map_smul, map_smul, map_smul, ha, ← hv, ← mul_smul, d.rel, mul_smul]
  rw [← d.move i j hj, ← d.move j (j+1) (Nat.le_succ _), coeff_step, he, annihilate]

theorem nonflat
    (survives : ∀ j : ℕ, ¬ d.x j * d.x 0 ∣ d.coeff 0 j * d.x 0) : ¬ Module.Flat A d.C := by
  intro hf
  let w : d.J 0 := ⟨d.x 0, Ideal.subset_span (by simp)⟩
  have h : d.gen 0 ⊗ₜ[A] w = 0 := by
    apply (Module.Flat.iff_lTensor_injective'.mp hf (d.J 0))
    rw [map_zero, LinearMap.lTensor_tmul]
    simpa [w] using d.annihilate 0 (1 : A)
  obtain ⟨j,_,v,hv⟩ := d.eventual 0 w h
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp v.property
  apply survives j
  refine ⟨b, ?_⟩
  have h' : d.x j * v.val = d.coeff 0 j * d.x 0 := congrArg Subtype.val hv
  rw [← h', hb, mul_assoc]

end Chain

/-- The identities on one overlap, with n indexed from zero. -/
structure Shift (x c : A) where
  t : A
  s : ℕ → A
  β : ℕ → A
  u : ℕ → ℕ → A
  divide : ∀ (n a : ℕ), t ^ a ∣ x + β n
  detect : ∀ (n m : ℕ), u n m * (s n ^ m * (β n * t ^ n)) = c

namespace Shift
variable {x c : A} (b : Shift x c)
variable {P : Type u} [AddCommGroup P] [Module A P]

/-- A section over the second chart, expressed after restriction to the common opens. -/
def Compatible (p : P) : Prop :=
  ∃ n : ℕ, ∀ l : ℕ, ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module A Q)
    (ρ : P →ₗ[A] Q) (q : Q) (a : ℕ),
    (∀ z : P, ρ z = 0 → ∃ m : ℕ, b.s l ^ m • z = 0) ∧
    (x + b.β l) • q = 0 ∧ b.t ^ a • (q - ρ (b.t ^ n • p)) = 0

theorem force (p : P) (hp : x • p = 0) (h : b.Compatible p) : c • p = 0 := by
  obtain ⟨n,h⟩ := h
  obtain ⟨Q,hQ,mQ,ρ,q,a,loc,hq,ha⟩ := h n
  have hzero : (x + b.β n) • (q - ρ (b.t ^ n • p)) = 0 := by
    obtain ⟨d,hd⟩ := b.divide n a
    rw [hd, mul_comm, mul_smul, ha, smul_zero]
  rw [smul_sub, hq, zero_sub, neg_eq_zero, ← map_smul, add_smul,
    smul_comm x, hp, smul_zero, zero_add] at hzero
  obtain ⟨m,hm⟩ := loc _ hzero
  rw [← b.detect n m, mul_smul, mul_smul, mul_smul, hm, smul_zero]

end Shift

namespace Chain

variable (d : Chain A)
variable {L M N : Type u} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  [Module A L] [Module A M] [Module A N]

abbrev B := TrivSqZeroExt A d.C

theorem ring_nonflat
    (survives : ∀ j : ℕ, ¬ d.x j * d.x 0 ∣ d.coeff 0 j * d.x 0) : ¬ Module.Flat A d.B := by
  intro hf
  exact d.nonflat survives (Module.Flat.of_retract (TrivSqZeroExt.inrHom A d.C)
    (TrivSqZeroExt.sndHom A d.C) rfl)

theorem ring_injective (g : N →ₗ[A] M) (hg : Function.Injective g)
    (ht : ∀ (i : ℕ) (p : M), d.x i • p ∈ LinearMap.range g → d.c i • p ∈ LinearMap.range g) :
    Function.Injective (g.lTensor d.B) := by
  let e := prodLeft A A A d.C N
  let e' := prodLeft A A A d.C M
  have nat (z : (A × d.C) ⊗[A] N) :
      e' (g.lTensor (A × d.C) z) = Prod.map (g.lTensor A) (g.lTensor d.C) (e z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp [Prod.map]; rfl
    | tmul x y => cases x; rfl
    | add x y hx hy => simp [map_add,hx,hy,Prod.map]
  change Function.Injective (g.lTensor (A × d.C))
  intro z w h
  apply e.injective
  have eq := (nat z).symm.trans ((congrArg e' h).trans (nat w))
  exact Prod.ext (Module.Flat.lTensor_preserves_injective_linearMap g hg (congrArg Prod.fst eq))
    (d.injective_on_tests g hg ht (congrArg Prod.snd eq))

theorem ring_exact (f : L →ₗ[A] M) (g : M →ₗ[A] N) (h : Function.Exact f g)
    (ht : ∀ (i : ℕ) (p : N), d.x i • p ∈ LinearMap.range g → d.c i • p ∈ LinearMap.range g) :
    Function.Exact (f.lTensor d.B) (g.lTensor d.B) := by
  have hi := d.ring_injective (LinearMap.range g).subtype (Submodule.injective_subtype _)
    (by simpa only [Submodule.range_subtype] using ht)
  have h' : Function.Exact f g.rangeRestrict := by
    intro z
    rw [← h z]
    exact Subtype.ext_iff
  have he := _root_.lTensor_exact d.B h' g.surjective_rangeRestrict
  rw [show g = (LinearMap.range g).subtype.comp g.rangeRestrict from rfl, LinearMap.lTensor_comp]
  exact he.comp_injective _ hi (map_zero _)

theorem ring_exact_of_compatible (f : L →ₗ[A] M) (g : M →ₗ[A] N) (h : Function.Exact f g)
    (b : ∀ i, Shift (d.x i) (d.c i))
    (ht : ∀ (i : ℕ) (p : N ⧸ LinearMap.range g), d.x i • p = 0 → (b i).Compatible p) :
    Function.Exact (f.lTensor d.B) (g.lTensor d.B) := by
  apply d.ring_exact f g h
  intro i p hp
  let π := (LinearMap.range g).mkQ
  have hz : d.x i • π p = 0 := by
    rw [← map_smul]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr hp
  have hc := (b i).force (π p) hz (ht i (π p) hz)
  rw [← map_smul] at hc
  exact (Submodule.Quotient.mk_eq_zero _).mp hc

end Chain
end OMA.Counterexample

namespace OMA.Counterexample.Shift
universe u
variable {A P V T : Type u} [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup V] [Module A V] [AddCommGroup T] [Module A T]

theorem clear_denominators (t x : A) (g : V →ₗ[A] T) [IsLocalizedModule.Away t g]
    (w : T) (h : x • w = 0) :
    ∃ (n : ℕ) (q : V), g q = t ^ n • w ∧ x • q = 0 := by
  obtain ⟨⟨v,_,n,rfl⟩,hv⟩ := IsLocalizedModule.surj (.powers t) g w
  change t ^ n • w = g v at hv
  have hzero : g (x • v) = 0 := by rw [map_smul, ← hv, smul_comm, h, smul_zero]
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalizedModule.eq_zero_iff (.powers t) g).mp hzero
  refine ⟨m+n,t^m • v,?_,?_⟩
  · rw [map_smul, ← hv, pow_add, mul_smul]
  · rw [smul_comm]
    exact hm

variable {x c : A} (b : Shift x c)

/-- Compatibility of the two restriction maps on the intersections of principal opens. -/
theorem compatible_of_overlap
    (f : P →ₗ[A] T) (g : V →ₗ[A] T) [IsLocalizedModule.Away b.t g]
    (Q : ℕ → Type u) [∀ l, AddCommGroup (Q l)] [∀ l, Module A (Q l)]
    (ρ : ∀ l, P →ₗ[A] Q l) [∀ l, IsLocalizedModule.Away (b.s l) (ρ l)]
    (σ : ∀ l, V → Q l)
    (hx : ∀ l q, x • q = 0 → (x + b.β l) • σ l q = 0)
    (hglue : ∀ l p q, f p = g q → ∃ a : ℕ, b.t ^ a • (σ l q - ρ l p) = 0)
    (p : P) (hp : x • p = 0) : b.Compatible p := by
  obtain ⟨n,q,hq,hq'⟩ := clear_denominators b.t x g (f p) (by rw [← map_smul, hp, map_zero])
  refine ⟨n,fun l => ?_⟩
  obtain ⟨a,ha⟩ := hglue l (b.t ^ n • p) q (by rw [map_smul, hq])
  refine ⟨Q l,inferInstance,inferInstance,ρ l,σ l q,a,?_,hx l q hq',ha⟩
  intro z hz
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalizedModule.eq_zero_iff (.powers (b.s l)) (ρ l)).mp hz
  exact ⟨m,hm⟩

end OMA.Counterexample.Shift

open AlgebraicGeometry CategoryTheory
open Scheme.Modules

namespace OMA.Counterexample

universe u
variable {X Y : Scheme.{u}} {R T : CommRingCat.{u}}
theorem tilde_mono {M N : ModuleCat.{u} R} (i : M ⟶ N) [hi : Mono i] :
    Mono (tilde.map i) := by
  constructor
  intro Z a b hab
  ext U x
  have eq := congrArg (fun g : Z ⟶ tilde N => (Scheme.Modules.Hom.app g U).hom x) hab
  rw [Hom.comp_app, Hom.comp_app] at eq
  refine Subtype.ext (funext fun y => ?_)
  let q : PrimeSpectrum R := y.1
  exact LocalizedModule.map_injective q.asIdeal.primeCompl i.hom
    ((ModuleCat.mono_iff_injective i).mp hi) (congrArg (fun z : ↑Γ(tilde N, U) => z.val y) eq)

noncomputable def specPushforwardIso (φ : R ⟶ T) :
    pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine (ModuleCat.restrictScalarsComp'App (Scheme.ΓSpecIso R).inv.hom
      (Spec.map φ).appTop.hom _ ?_ (M.val.obj (.op ⊤))).symm ≪≫
      (ModuleCat.restrictScalarsComp φ.hom ((Scheme.ΓSpecIso T).inv).hom).app _
    rw [← CommRingCat.hom_comp, Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp]
  · intro M N g
    ext x
    rfl

noncomputable def tildePullbackIso (φ : R ⟶ T) :
    tilde.functor R ⋙ pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor T :=
  ((tilde.adjunction.comp (pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
    (specPushforwardIso φ)).leftAdjointUniq
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp tilde.adjunction)

theorem pullback_open_mono {Z : Scheme.{u}} (j : Z ⟶ X) [IsOpenImmersion j]
    {M N : X.Modules} (i : M ⟶ N) [Mono i] : Mono ((pullback j).map i) := by
  have hm : Mono ((restrictFunctor j).map i) := by
    apply (toPresheaf Z).mono_of_mono_map
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro U
    exact (NatTrans.mono_iff_mono_app ((toPresheaf X).map i)).mp
      ((toPresheaf X).map_mono i) (.op (j ''ᵁ U.unop))
  exact mono_of_mono_fac ((restrictFunctorIsoPullback j).inv.naturality i)


lemma tilde_preserves (R : CommRingCat.{u}) : (tilde.functor R).PreservesHomology := by
  have : (tilde.functor R).PreservesMonomorphisms :=
    ⟨fun i _ => tilde_mono i⟩
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

lemma restrict_preserves (j : X ⟶ Y) [IsOpenImmersion j] :
    (restrictFunctor j).PreservesHomology := by
  have : (pullback j).PreservesMonomorphisms := ⟨fun i _ => pullback_open_mono j i⟩
  have : (restrictFunctor j).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (restrictFunctorIsoPullback j).symm
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

def gamma (R : CommRingCat.{u}) : (Spec R).Modules ⥤ ModuleCat.{u} R :=
  moduleSpecΓFunctor (R := R)

local instance gammaZero : (gamma R).PreservesZeroMorphisms :=
  ⟨fun _ _ => rfl⟩

noncomputable def chartIso (M : (Spec R).Modules) [M.IsQuasicoherent] :=
  @asIso _ _ _ _ M.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent M)

def affineComplexIso (S : ShortComplex (Spec R).Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (S.map (gamma R)).map (tilde.functor R) ≅ S := by
  exact ShortComplex.isoMk (chartIso S.X₁) (chartIso S.X₂) (chartIso S.X₃)
      ((fromTildeΓNatTrans.naturality S.f).symm) ((fromTildeΓNatTrans.naturality S.g).symm)

lemma affine_exact (φ : R ⟶ T) (S : ShortComplex (Spec R).Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h : S.Exact)
    (ht : (S.map (gamma R)).Exact →
      ((S.map (gamma R)).map (ModuleCat.extendScalars φ.hom)).Exact) :
    (S.map (pullback (Spec.map φ))).Exact := by
  have := tilde_preserves R
  have := tilde_preserves T
  let e := affineComplexIso S
  have hm := ((S.map (gamma R)).exact_map_iff_of_faithful
    (tilde.functor R)).mp (ShortComplex.exact_of_iso e.symm h)
  apply ShortComplex.exact_of_iso ((pullback (Spec.map φ)).mapShortComplex.mapIso e)
  have : (ModuleCat.extendScalars.{u,u,u} φ.hom ⋙ tilde.functor T).PreservesZeroMorphisms := by
    constructor
    intro X Y
    rw [Functor.comp_map, (ModuleCat.extendScalars φ.hom).map_zero, (tilde.functor T).map_zero]
  have : (tilde.functor R ⋙ pullback (Spec.map φ)).PreservesZeroMorphisms := by
    constructor
    intro X Y
    rw [Functor.comp_map, (tilde.functor R).map_zero, (pullback (Spec.map φ)).map_zero]
  apply ShortComplex.exact_of_iso ((S.map (gamma R)).mapNatIso (tildePullbackIso φ).symm)
  exact (ht hm).map (tilde.functor T)

namespace Chain
variable {A : Type u} [CommRing A] (d : Chain A)

local instance opModule : Module Aᵐᵒᵖ d.C :=
  Module.compHom d.C (show Aᵐᵒᵖ →+* A from
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_mul' := fun _ _ => mul_comm _ _
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

local instance central : IsCentralScalar A d.C := ⟨fun _ _ => rfl⟩

def φ : CommRingCat.of A ⟶ CommRingCat.of d.B := CommRingCat.ofHom (algebraMap A d.B)

theorem not_flat_composite (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (survives : ∀ k : ℕ, ¬ d.x k * d.x 0 ∣ d.coeff 0 k * d.x 0) :
    ¬ Flat (Spec.map d.φ ≫ j) := by
  intro h
  have hf : Flat (Spec.map d.φ) := @MorphismProperty.of_postcomp
    Scheme _ (@Flat) (MorphismProperty.monomorphisms Scheme)
    (@MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
      Scheme _ (@Flat) Flat.isStableUnderBaseChange)
    _ _ _ (Spec.map d.φ) j (inferInstanceAs (Mono j)) h
  exact d.ring_nonflat survives (RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf))

open ShortComplex.ShortExact

lemma exact_extend_aux {B : Type u} [CommRing B] (α : A →+* B)
    (S : ShortComplex (ModuleCat.{u} A))
    (h : letI : Algebra A B := α.toAlgebra
         Function.Exact (S.f.hom.lTensor B) (S.g.hom.lTensor B)) :
    (S.map (ModuleCat.extendScalars α)).Exact :=
  (moduleCat_exact_iff_function_exact _).mpr h

theorem exact_extend (S : ShortComplex (ModuleCat.{u} A))
    (b : ∀ i, Shift (d.x i) (d.c i))
    (ht : ∀ (i : ℕ) (p : S.X₃ ⧸ LinearMap.range S.g.hom),
      d.x i • p = 0 → (b i).Compatible p) (h : S.Exact) :
    (S.map (ModuleCat.extendScalars d.φ.hom)).Exact := by
  rw [moduleCat_exact_iff_function_exact] at h
  apply exact_extend_aux (algebraMap A d.B)
  rw [toAlgebra_algebraMap]
  exact d.ring_exact_of_compatible S.f.hom S.g.hom h b ht

abbrev sections (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] :=
  restrictFunctor j ⋙ gamma (CommRingCat.of A)

local instance sectZero (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] :
    (sections j).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

theorem exact_composite (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (b : ∀ i, Shift (d.x i) (d.c i))
    (ht : ∀ {M N : Y.Modules} (_ : M.IsQuasicoherent) (_ : N.IsQuasicoherent) (g : M ⟶ N)
      (i : ℕ) (p : (sections j).obj N ⧸ LinearMap.range ((sections j).map g).hom),
      d.x i • p = 0 → (b i).Compatible p)
    (S : ShortComplex Y.Modules) (h₁ : S.X₁.IsQuasicoherent)
    (h₂ : S.X₂.IsQuasicoherent) (h₃ : S.X₃.IsQuasicoherent) (h : S.Exact) :
    (S.map (pullback (Spec.map d.φ ≫ j))).Exact := by
  have := restrict_preserves j
  let e := Functor.isoWhiskerRight (restrictFunctorIsoPullback j) (pullback (Spec.map d.φ)) ≪≫
    pullbackComp (Spec.map d.φ) j
  apply ShortComplex.exact_of_iso (S.mapNatIso e)
  have hq (M : Y.Modules) [M.IsQuasicoherent] :
      ((restrictFunctor j).obj M).IsQuasicoherent := inferInstance
  have : (S.map (restrictFunctor j)).X₁.IsQuasicoherent := hq S.X₁
  have : (S.map (restrictFunctor j)).X₂.IsQuasicoherent := hq S.X₂
  have : (S.map (restrictFunctor j)).X₃.IsQuasicoherent := hq S.X₃
  exact affine_exact d.φ (S.map (restrictFunctor j)) (h.map _) <|
    d.exact_extend (S.map (sections j)) b (ht h₂ h₃ S.g)

end Chain
end OMA.Counterexample

namespace OMA.Counterexample
open AlgebraicGeometry CategoryTheory
open Scheme.Modules

universe u

/-- Data sufficient to refute exactness implying flatness. -/
structure Witness where
  A : Type u
  [ring : CommRing A]
  d : Chain A
  survives : ∀ k : ℕ, ¬ d.x k * d.x 0 ∣ d.coeff 0 k * d.x 0
  b : ∀ i, Shift (d.x i) (d.c i)
  Y : Scheme.{u}
  j : Spec (CommRingCat.of A) ⟶ Y
  [imm : IsOpenImmersion j]
  overlap : ∀ {M N : Y.Modules} (_ : M.IsQuasicoherent) (_ : N.IsQuasicoherent) (g : M ⟶ N)
    (i : ℕ) (p : (Chain.sections j).obj N ⧸ LinearMap.range ((Chain.sections j).map g).hom),
    d.x i • p = 0 → (b i).Compatible p

instance witnessRing (w : Witness.{u}) : CommRing w.A := w.ring
instance witnessImm (w : Witness.{u}) : IsOpenImmersion w.j := w.imm

theorem disproof_of_witness (w : Witness.{u}) :
    ¬ (∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
        (∀ (S : ShortComplex Y.Modules), S.X₁.IsQuasicoherent →
          S.X₂.IsQuasicoherent → S.X₃.IsQuasicoherent → S.Exact → (S.map (pullback f)).Exact) →
        Flat f) := by
  intro h
  exact w.d.not_flat_composite w.j w.survives (h _ (w.d.exact_composite w.j w.b w.overlap))

end OMA.Counterexample
noncomputable section
namespace OMA.Counterexample.Model

structure Block (B : Type) [CommRing B] where
  t : B
  s : ℕ → B
  u : ℕ → ℕ → B
  v : ℕ → B
  r : B
  c : B
  b : ℕ → ℕ → B
  tv : ∀ h, t * v (h+1) = v h
  rv : r * v 0 = c
  rb : ∀ n, r * b n 0 = 0
  tb : ∀ n h, t * b n (h+1) = b n h
  kill : ∀ n h, t ^ (n+h+1) * b n h = 0
  off : ∀ n l h, l ≠ n → s l * b n h = 0
  detect : ∀ n m, u n m * (s n ^ m * (b n 0 * t ^ n)) = c

namespace Mono
open TrivSqZeroExt

def exps : AddSubmonoid (ℤ × ℕ × (ℕ → ℕ) × (ℕ × ℕ → ℕ)) where
  carrier := {a | a.2.1 = 0 → 0 ≤ a.1}
  zero_mem' := fun _ => le_rfl
  add_mem' := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ ha hb
    change (b = 0 → 0 ≤ a) at ha
    change (f = 0 → 0 ≤ e) at hb
    change b + f = 0 → 0 ≤ a + e
    omega

abbrev E := ↥exps

def T (h : ℕ) : E := ⟨(h,0,0,0), fun _ => Int.natCast_nonneg _⟩
def V (h : ℕ) : E := ⟨(-(h:ℤ),1,0,0), fun h => False.elim (Nat.one_ne_zero h)⟩
def S (n m : ℕ) : E := ⟨(0,0,fun i => if i = n then m else 0,0), fun _ => le_rfl⟩
def U (n m : ℕ) : E := ⟨(0,0,0,fun i => if i = (n,m) then 1 else 0), fun _ => le_rfl⟩
def goal (n h m : ℕ) : E := T (n+h) + (S n m + U n m)

lemma hit (n m : ℕ) (a : E) : (∃ l, goal n 0 m + a = goal n 0 l) ↔ a = 0 := by
  constructor
  · rintro ⟨l,hl⟩
    have h := congrArg (fun e : E => e.val.2.2.2 (n,m)) hl
    change (0 + (0 + (if (n,m) = (n,m) then 1 else 0))) + a.val.2.2.2 (n,m) =
      0 + (0 + (if (n,m) = (n,l) then 1 else 0)) at h
    have he : m = l := by by_contra hn; simp [hn] at h
    subst l
    exact add_left_cancel (hl.trans (add_zero _).symm)
  · rintro rfl
    exact ⟨m, add_zero _⟩

lemma miss (n h : ℕ) (a : E) : ¬ ∃ l, T (n+h+1) + a = goal n h l := by
  rintro ⟨l,hl⟩
  have hv := congrArg (fun e : E => e.val.2.1) hl
  change 0 + a.val.2.1 = 0 + (0 + 0) at hv
  have ha : a.val.2.1 = 0 → 0 ≤ a.val.1 := a.property
  have ht := congrArg (fun e : E => e.val.1) hl
  change ((n+h+1 : ℕ) : ℤ) + a.val.1 = ((n+h : ℕ) : ℤ) + (0 + 0) at ht
  omega

lemma other (n l h : ℕ) (hl : l ≠ n) (a : E) :
    ¬ ∃ m, S l 1 + a = goal n h m := by
  rintro ⟨m,hm⟩
  have he := congrArg (fun e : E => e.val.2.2.1 l) hm
  change (if l = l then 1 else 0) + a.val.2.2.1 l = 0 + ((if l = n then m else 0) + 0) at he
  simp [hl] at he

lemma T_step (n : ℕ) : T 1 + T n = T (n+1) := by
  apply Subtype.ext
  simp [T, Prod.mk_add_mk, add_comm]

lemma S_step (n m : ℕ) : S n 1 + S n m = S n (m+1) := by
  apply Subtype.ext
  simp [S, Prod.mk_add_mk]
  funext i
  by_cases h : i = n <;> simp [h, add_comm]

lemma T_V (h : ℕ) : T 1 + V (h+1) = V h := by
  apply Subtype.ext
  simp [T,V,Prod.mk_add_mk]

lemma T_goal (n h m : ℕ) : T 1 + goal n h m = goal n (h+1) m := by
  rw [goal, goal, ← add_assoc, T_step, Nat.add_assoc]

variable (B : Type) [CommRing B]
abbrev L := AddMonoidAlgebra B E
abbrev F := E → B
def act : Multiplicative E →* Module.End B (F B) where
  toFun e :=
    { toFun := fun f a => f (e.toAdd + a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f a
    change f (0 + a) = f a
    rw [zero_add]
  map_mul' := by
    intro a b
    ext f i
    change f (a.toAdd + b.toAdd + i) = f (b.toAdd + (a.toAdd + i))
    rw [add_comm a.toAdd, add_assoc]

def action : L B →+* Module.End B (F B) :=
  (AddMonoidAlgebra.lift B _ E (act B)).toRingHom

scoped instance : Module (L B) (F B) := Module.compHom _ (action B)
scoped instance : Module (L B)ᵐᵒᵖ (F B) :=
  Module.compHom _ (show (L B)ᵐᵒᵖ →+* L B from
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_mul' := fun _ _ => mul_comm _ _
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
scoped instance : IsCentralScalar (L B) (F B) := ⟨fun _ _ => rfl⟩

abbrev R := TrivSqZeroExt (L B) (F B)
def X (a : E) : R B := inl (AddMonoidAlgebra.single a 1)
def Y (f : F B) : R B := inr f
def delta (a : E) : F B := by
  classical
  exact fun i => if i = a then 1 else 0
def beta (n h : ℕ) : F B := by
  classical
  exact fun i => if ∃ m, i = goal n h m then 1 else 0

lemma XX (a b : E) : X B a * X B b = X B (a+b) := by
  rw [X,X,X,inl_mul_inl, AddMonoidAlgebra.single_mul_single, one_mul]

lemma XY (a : E) (f : F B) : X B a * Y B f = Y B (fun i => f (a+i)) := by
  rw [X,Y,Y,inl_mul_inr]
  congr 1
  change (AddMonoidAlgebra.lift B _ E (act B) (AddMonoidAlgebra.single a 1)) f = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

lemma X0 : X B 0 = 1 := rfl
lemma XT (n : ℕ) : X B (T 1) ^ n = X B (T n) := by
  induction n with
  | zero =>
    rw [pow_zero, show T 0 = 0 by apply Subtype.ext; simp [T], X0]
  | succ n ih => rw [pow_succ', ih, XX, T_step]

lemma XS (n m : ℕ) : X B (S n 1) ^ m = X B (S n m) := by
  induction m with
  | zero =>
    rw [pow_zero, show S n 0 = 0 by apply Subtype.ext; simp [S]; rfl, X0]
  | succ m ih => rw [pow_succ', ih, XX, S_step]

def block : Block (R B) where
  t := X B (T 1)
  s n := X B (S n 1)
  u n m := X B (U n m)
  v h := X B (V h)
  r := Y B (delta B (V 0))
  c := Y B (delta B 0)
  b n h := Y B (beta B n h)
  tv h := by rw [XX,T_V]
  rv := by
    rw [mul_comm, XY]
    congr 1
    funext i
    unfold delta
    have e : V 0 + i = V 0 ↔ i = 0 := ⟨fun h => add_left_cancel (h.trans (add_zero _).symm), fun h => by rw [h, add_zero]⟩
    split_ifs <;> tauto
  rb n := inr_mul_inr _ _ _
  tb n h := by
    rw [XY]
    congr 1
    funext i
    unfold beta
    have e : (∃ m, T 1 + i = goal n (h+1) m) ↔ ∃ m, i = goal n h m := by
      simp only [← T_goal, add_right_inj]
    split_ifs <;> tauto
  kill n h := by
    rw [XT, XY]
    have hz : (fun i => beta B n h (T (n+h+1) + i)) = (0 : F B) := by
      funext i
      simp [beta, miss]
    rw [hz]
    exact inr_zero _
  off n l h hl := by
    rw [XY]
    have hz : (fun i => beta B n h (S l 1 + i)) = (0 : F B) := by
      funext i
      simp [beta, other n l h hl]
    rw [hz]
    exact inr_zero _
  detect n m := by
    rw [XS, XT, mul_comm (Y B _), ← mul_assoc, ← mul_assoc, XX, XX, XY]
    congr 1
    funext i
    rw [show U n m + S n m + T n = goal n 0 m by unfold goal; rw [Nat.add_zero]; ac_rfl]
    unfold beta delta
    have := hit n m i
    split_ifs <;> tauto

def inc : B →+* R B :=
  (inlHom (L B) (F B)).comp (AddMonoidAlgebra.singleZeroRingHom)

lemma nz (b : B) (hb : b ≠ 0) : (block B).c * inc B b ≠ 0 := by
  rw [mul_comm]
  change inl (AddMonoidAlgebra.single (0 : E) b) * inr (delta B 0) ≠ (0 : R B)
  rw [inl_mul_inr]
  intro h
  have he := inr_injective (h.trans (inr_zero _).symm)
  change (AddMonoidAlgebra.lift B _ E (act B) (AddMonoidAlgebra.single 0 b)) (delta B 0) =
    (0 : F B) at he
  rw [AddMonoidAlgebra.lift_single] at he
  have he' := congrFun he 0
  change b * delta B 0 (0+0) = 0 at he'
  simp [delta,hb] at he'

end Mono

variable {B C : Type} [CommRing B] [CommRing C]

def Block.map (d : Block B) (f : B →+* C) : Block C where
  t := f d.t
  s n := f (d.s n)
  u n m := f (d.u n m)
  v h := f (d.v h)
  r := f d.r
  c := f d.c
  b n h := f (d.b n h)
  tv h := by rw [← map_mul, d.tv]
  rv := by rw [← map_mul, d.rv]
  rb n := by rw [← map_mul, d.rb, map_zero]
  tb n h := by rw [← map_mul, d.tb]
  kill n h := by rw [← map_pow, ← map_mul, d.kill, map_zero]
  off n l h hl := by rw [← map_mul, d.off n l h hl, map_zero]
  detect n m := by rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, d.detect]

def emptyBlock (B : Type) [CommRing B] : Block B where
  t := 1
  s _ := 0
  u _ _ := 0
  v _ := 0
  r := 0
  c := 0
  b _ _ := 0
  tv _ := mul_zero _
  rv := mul_zero _
  rb _ := mul_zero _
  tb _ _ := mul_zero _
  kill _ _ := mul_zero _
  off _ _ _ _ := mul_zero _
  detect _ _ := zero_mul _

structure Stage (j : ℕ) where
  R : Type
  [inst : CommRing R]
  d : ℕ → Block R
  w : R
  sq : w * w = 0
  tail : ∀ i, j ≤ i → (d i).t = 1 ∧ (d i).r = 0
  nz : (∏ i ∈ Finset.range j, (d i).c) * w ≠ 0

instance stageRing {j : ℕ} (s : Stage j) : CommRing s.R := s.inst

def grow {j : ℕ} (s : Stage j) (f : s.R →+* B) (d : Block B)
    (hn : ∀ b, b ≠ 0 → d.c * f b ≠ 0) : Stage (j+1) where
  R := B
  d := fun k => Nat.casesOn (motive := fun _ => Block B) k d (fun i => (s.d i).map f)
  w := f s.w
  sq := by rw [← map_mul, s.sq, map_zero]
  tail := by
    rintro (_|i) hi
    · omega
    · obtain ⟨ht,hr⟩ := s.tail i (by omega)
      change f (s.d i).t = 1 ∧ f (s.d i).r = 0
      rw [ht, hr, map_one, map_zero]
      exact ⟨rfl,rfl⟩
  nz := by
    rw [Finset.prod_range_succ']
    change (∏ i ∈ Finset.range j, f (s.d i).c) * d.c * f s.w ≠ 0
    rw [mul_comm _ d.c, mul_assoc, ← map_prod, ← map_mul]
    exact hn _ s.nz

open Mono in
def step {j : ℕ} (s : Stage j) : Stage (j+1) :=
  grow s (B := R s.R) (inc s.R) (block s.R) (nz s.R)

open Mono in
def start : Stage 0 where
  R := R (ZMod 2)
  d := fun _ => emptyBlock _
  w := (block (ZMod 2)).c
  sq := TrivSqZeroExt.inr_mul_inr _ _ _
  tail _ _ := ⟨rfl,rfl⟩
  nz := by
    simpa using Mono.nz (ZMod 2) 1 one_ne_zero

def stage : (j : ℕ) → Stage j
  | 0 => start
  | j+1 => step (stage j)

abbrev D := ∀ j, (stage j).R
def blocks (i : ℕ) : Block D where
  t j := ((stage j).d i).t
  s n j := ((stage j).d i).s n
  u n m j := ((stage j).d i).u n m
  v h j := ((stage j).d i).v h
  r j := ((stage j).d i).r
  c j := ((stage j).d i).c
  b n h j := ((stage j).d i).b n h
  tv h := funext fun j => ((stage j).d i).tv h
  rv := funext fun j => ((stage j).d i).rv
  rb n := funext fun j => ((stage j).d i).rb n
  tb n h := funext fun j => ((stage j).d i).tb n h
  kill n h := funext fun j => ((stage j).d i).kill n h
  off n l h hl := funext fun j => ((stage j).d i).off n l h hl
  detect n m := funext fun j => ((stage j).d i).detect n m

structure Point where
  x : ℕ → ℕ → D
  div : ∀ i h, (blocks i).t * x i (h+1) = x i h
  rel : ∀ i, (blocks i).r * x i 0 = x (i+1) 0 * (blocks i).c

def down (i : ℕ) (y : ℕ → D) (l h : ℕ) : D :=
  if l < i then (blocks l).v h * ((∏ k ∈ Finset.Ico (l+1) i, (blocks k).v 0) * y 0)
  else if l = i then y h else 0

lemma down_zero (i : ℕ) (y : ℕ → D) (l : ℕ) (hl : l ≤ i) :
    down i y l 0 = (∏ k ∈ Finset.Ico l i, (blocks k).v 0) * y 0 := by
  rcases hl.eq_or_lt with rfl|h
  · simp [down]
  · rw [down, if_pos h, Finset.prod_eq_prod_Ico_succ_bot h, mul_assoc]

def point (i : ℕ) (y : ℕ → D) (ht : ∀ h, (blocks i).t * y (h+1) = y h)
    (hr : (blocks i).r * y 0 = 0) : Point where
  x := down i y
  div l h := by
    rcases lt_trichotomy l i with hl|rfl|hl
    · simp only [down, if_pos hl, ← mul_assoc, Block.tv]
    · simpa [down] using ht h
    · simp [down, hl.not_gt, hl.ne']
  rel l := by
    rcases lt_trichotomy l i with hl|rfl|hl
    · rw [down_zero i y (l+1) hl, down, if_pos hl, ← mul_assoc, Block.rv, mul_comm]
    · simpa [down] using hr
    · simp [down, hl.not_gt, hl.ne', show ¬l+1 < i by omega, show l+1 ≠ i by omega]

def wind (i n : ℕ) : Point :=
  point i ((blocks i).b n) ((blocks i).tb n) ((blocks i).rb n)

lemma wind_self (i n h : ℕ) : (wind i n).x i h = (blocks i).b n h := by
  simp [wind,point,down]

lemma wind_kill (i n l h : ℕ) :
    ∃ a : ℕ, (blocks i).t ^ a * (wind i n).x l h = 0 := by
  rcases lt_trichotomy l i with hl|rfl|hl
  · use n+0+1
    simp only [wind,point,down,if_pos hl]
    rw [mul_left_comm, mul_left_comm ((blocks i).t ^ _), (blocks i).kill n 0, mul_zero, mul_zero]
  · exact ⟨n+h+1, by rw [wind_self,Block.kill]⟩
  · exact ⟨0, by simp [wind,point,down,hl.not_gt,hl.ne']⟩

lemma wind_off (i n m l h : ℕ) (hm : m ≠ n) :
    (blocks i).s m * (wind i n).x l h = 0 := by
  rcases lt_trichotomy l i with hl|rfl|hl
  · simp only [wind,point,down,if_pos hl]
    rw [mul_left_comm, mul_left_comm ((blocks i).s m), Block.off _ _ _ _ hm, mul_zero, mul_zero]
  · rw [wind_self, Block.off _ _ _ _ hm]
  · simp [wind,point,down,hl.not_gt,hl.ne']

def testVal (i : ℕ) : D := fun j => if j ≤ i then (stage j).w else 0

def testPoint (i : ℕ) : Point := point i (fun _ => testVal i) (by
  intro h
  funext j
  change ((stage j).d i).t * testVal i j = testVal i j
  by_cases hj : j ≤ i
  · rw [((stage j).tail i hj).1,one_mul]
  · simp [testVal,hj]) (by
  funext j
  change ((stage j).d i).r * testVal i j = 0
  by_cases hj : j ≤ i
  · rw [((stage j).tail i hj).2,zero_mul]
  · simp [testVal,hj])

lemma test_zero (i : ℕ) :
    (testPoint i).x i 0 i * (testPoint i).x 0 0 i = 0 := by
  change down i (fun _ => testVal i) i 0 i * down i (fun _ => testVal i) 0 0 i = 0
  rw [down_zero _ _ 0 (Nat.zero_le _), Pi.mul_apply]
  simp only [down,lt_self_iff_false,↓reduceIte,testVal,le_refl]
  rw [mul_left_comm, (stage i).sq, mul_zero]

def move (w p : Point) : Point where
  x i h := p.x i h + w.x i h
  div i h := by rw [mul_add,p.div,w.div]
  rel i := by rw [mul_add,p.rel,w.rel,add_mul]

def rev (w : Point) : Point where
  x i h := -w.x i h
  div i h := by rw [mul_neg,w.div]
  rel i := by rw [mul_neg,w.rel,neg_mul]

lemma point_ext {p q : Point} (h : p.x = q.x) : p = q := by
  cases p
  cases q
  congr

lemma commute (v w p : Point) : move v (move w p) = move w (move v p) := by
  apply point_ext
  funext i h
  exact add_right_comm _ _ _

def Stable (f : Point → D) : Prop :=
  ∀ i n z, (z = (blocks i).t ∨ ∃ m, m ≠ n ∧ z = (blocks i).s m) →
    ∃ a : ℕ, ∀ p, z ^ a * f (move (wind i n) p) = z ^ a * f p

lemma stable_const (b : D) : Stable (fun _ => b) := fun _ _ _ _ => ⟨0,fun _ => rfl⟩

def funcs : Subring (Point → D) where
  carrier := {f | Stable f}
  one_mem' := stable_const 1
  zero_mem' := stable_const 0
  neg_mem' := by
    intro f hf i n z hz
    obtain ⟨a,ha⟩ := hf i n z hz
    exact ⟨a,fun p => by simp only [Pi.neg_apply,mul_neg,ha]⟩
  add_mem' := by
    intro f g hf hg i n z hz
    obtain ⟨a,ha⟩ := hf i n z hz
    obtain ⟨b,hb⟩ := hg i n z hz
    refine ⟨a+b,fun p => ?_⟩
    simp only [Pi.add_apply,mul_add,pow_add,mul_assoc,hb]
    rw [mul_left_comm,ha,mul_left_comm]
  mul_mem' := by
    intro f g hf hg i n z hz
    obtain ⟨a,ha⟩ := hf i n z hz
    obtain ⟨b,hb⟩ := hg i n z hz
    refine ⟨a+b,fun p => ?_⟩
    simp only [Pi.mul_apply,pow_add]
    rw [mul_mul_mul_comm,ha,hb,mul_mul_mul_comm]

abbrev A := ↥funcs

def K : D →+* A where
  toFun z := ⟨fun _ => z,stable_const z⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

def coord (i h : ℕ) : A :=
  ⟨fun p => p.x i h, by
    rintro l n z (rfl|⟨m,hm,rfl⟩)
    · obtain ⟨a,ha⟩ := wind_kill l n i h
      exact ⟨a,fun p => by simp only [move,mul_add,ha,add_zero]⟩
    · exact ⟨1,fun p => by simp only [move,pow_one,mul_add,wind_off l n m i h hm,add_zero]⟩⟩

def translate (w : Point) (f : A) : A :=
  ⟨fun p => f.val (move w p), by
    intro i n z hz
    obtain ⟨a,ha⟩ := f.property i n z hz
    exact ⟨a,fun p => by dsimp only; rw [commute]; exact ha _⟩⟩

def aut (i n : ℕ) : A ≃+* A where
  toFun := translate (wind i n)
  invFun := translate (rev (wind i n))
  left_inv f := by
    apply Subtype.ext
    funext p
    change f.val (move _ (move _ p)) = f.val p
    apply congrArg f.val
    apply point_ext
    funext l h
    simp [move,rev]
  right_inv f := by
    apply Subtype.ext
    funext p
    change f.val (move _ (move _ p)) = f.val p
    apply congrArg f.val
    apply point_ext
    funext l h
    simp [move,rev]
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma torsion (i n : ℕ) (z : D)
    (hz : z = (blocks i).t ∨ ∃ m, m ≠ n ∧ z = (blocks i).s m) (f : A) :
    ∃ a : ℕ, K z ^ a * aut i n f = K z ^ a * f := by
  obtain ⟨a,ha⟩ := f.property i n z hz
  refine ⟨a,?_⟩
  rw [← map_pow]
  exact Subtype.ext (funext ha)

lemma on_coord (i n : ℕ) :
    aut i n (coord i 0) = coord i 0 + K ((blocks i).b n 0) := by
  apply Subtype.ext
  funext p
  exact congrArg (p.x i 0 + ·) (wind_self i n 0)


def d : Chain A where
  x i := coord i 0
  r i := K (blocks i).r
  c i := K (blocks i).c
  rel i := Subtype.ext (funext fun p => p.rel i)

def shift (i : ℕ) : Shift (d.x i) (d.c i) where
  t := K (blocks i).t
  s n := K ((blocks i).s n)
  β n := K ((blocks i).b n 0)
  u n m := K ((blocks i).u n m)
  divide n a := by
    have h (k : ℕ) :
        K (blocks i).t ^ k * (coord i k + K ((blocks i).b n k)) =
          coord i 0 + K ((blocks i).b n 0) := by
      induction k with
      | zero => rw [pow_zero,one_mul]
      | succ k ih =>
        rw [pow_succ,mul_assoc,mul_add,← map_mul,Block.tb,
          show K (blocks i).t * coord i (k+1) = coord i k from
            Subtype.ext (funext fun p => p.div i k),ih]
    exact ⟨_,(h a).symm⟩
  detect n m := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, Block.detect]
    rfl

def eval (i : ℕ) : A →+* (stage i).R where
  toFun f := f.val (testPoint i) i
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

lemma telescopes (j : ℕ) : d.coeff 0 j * d.x 0 =
    (∏ i ∈ Finset.range j, d.c i) * d.x j := by
  induction j with
  | zero => simp [Chain.coeff]
  | succ j ih =>
    rw [← d.coeff_mul 0 j (j+1) (Nat.zero_le _) (Nat.le_succ _), Chain.coeff_step,
      mul_comm _ (d.r j), mul_assoc, ih, mul_left_comm, d.rel, Finset.prod_range_succ]
    ac_rfl

lemma survives (j : ℕ) : ¬ d.x j * d.x 0 ∣ d.coeff 0 j * d.x 0 := by
  rintro ⟨z,hz⟩
  apply (stage j).nz
  rw [telescopes] at hz
  have h := congrArg (eval j) hz
  rw [map_mul,map_prod,map_mul,map_mul,
    show eval j (d.x j) * eval j (d.x 0) = 0 from test_zero j, zero_mul] at h
  have hj : eval j (d.x j) = (stage j).w := by
    change down j (fun _ => testVal j) j 0 j = _
    simp [down,testVal]
  rw [hj] at h
  exact h

end OMA.Counterexample.Model
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace OMA.Counterexample.Glue

variable {R : CommRingCat.{0}}
abbrev O (z : R) : (Spec R).Opens := PrimeSpectrum.basicOpen z
abbrev sp (e : R ≃+* R) : Spec R ⟶ Spec R := Spec.map (R := R) (S := R) (CommRingCat.ofHom e.toRingHom)

lemma local_id (e : R ≃+* R) (z : R) (h : ∀ x, ∃ a : ℕ, z ^ a * e x = z ^ a * x) :
    (O z).ι ≫ sp e = (O z).ι := by
  let g : R ⟶ CommRingCat.of (Localization.Away z) := CommRingCat.ofHom (algebraMap R (Localization.Away z))
  have he : (show R ⟶ R from CommRingCat.ofHom e.toRingHom) ≫ g = g := by
    ext x
    obtain ⟨a,ha⟩ := h x
    exact (IsLocalization.eq_iff_exists (Submonoid.powers z) (Localization.Away z)).mpr
      ⟨⟨_,a,rfl⟩,ha⟩
  rw [O, ← basicOpenIsoSpecAway_hom_SpecMap, Category.assoc, sp, ← Spec.map_comp, he]

lemma sp_inv (e : R ≃+* R) : sp e ≫ sp e.symm = 𝟙 _ := by
  rw [sp,sp,← Spec.map_comp, show (show R ⟶ R from CommRingCat.ofHom e.symm.toRingHom) ≫
    CommRingCat.ofHom e.toRingHom = 𝟙 R by ext x; exact e.apply_symm_apply _,Spec.map_id]

instance isoSp (e : R ≃+* R) : IsIso (sp e) :=
  ⟨sp e.symm,sp_inv e,sp_inv e.symm⟩

lemma part (e : R ≃+* R) (z : R) (h : e z = z) :
    ∃ f : (O z).toScheme ⟶ (O z).toScheme, f ≫ (O z).ι = (O z).ι ≫ sp e := by
  have hs : Set.range ((O z).ι ≫ sp e) ⊆ Set.range (O z).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change (O z).ι x ∈ sp e ⁻¹ᵁ O z
    change (O z).ι x ∈ O (e z)
    rw [h]
    exact x.2
  exact ⟨_,IsOpenImmersion.lift_fac _ _ hs⟩

variable {J : Type} (z : J → R) (e : J → (R ≃+* R))
    (fixes : ∀ i, e i (z i) = z i)
    (off : ∀ i j, i ≠ j → (O (z j)).ι ≫ sp (e i) = (O (z j)).ι)

abbrev W := ⨆ i, O (z i)
abbrev inc (i : J) : (O (z i)).toScheme ⟶ (W z).toScheme :=
  (Spec R).homOfLE (le_iSup (fun j => O (z j)) i)

lemma inc_eq (i : J) : inc z i ≫ (W z).ι = (O (z i)).ι := Scheme.homOfLE_ι _ _

include fixes off in
lemma assemble :
    ∃ f : (W z).toScheme ⟶ (W z).toScheme,
      ∀ i, inc z i ≫ f ≫ (W z).ι = (O (z i)).ι ≫ sp (e i) := by
  choose a ha using fun i => part (e i) (z i) (fixes i)
  let C := Scheme.Opens.iSupOpenCover (fun i => O (z i))
  let k : ∀ i, C.X i ⟶ (W z).toScheme := fun i => a i ≫ inc z i
  have hk : ∀ i j, pullback.fst (C.f i) (C.f j) ≫ k i = pullback.snd _ _ ≫ k j := by
    intro (i : J) (j : J)
    change pullback.fst (inc z i) (inc z j) ≫ (a i ≫ inc z i) =
      pullback.snd _ _ ≫ (a j ≫ inc z j)
    by_cases hij : i = j
    · subst j
      rw [show pullback.fst (inc z i) (inc z i) = pullback.snd _ _ from
        (cancel_mono (inc z i)).mp pullback.condition]
    have eq : pullback.fst (inc z i) (inc z j) ≫ (O (z i)).ι =
        pullback.snd _ _ ≫ (O (z j)).ι := by
      rw [← inc_eq z i, ← inc_eq z j, pullback.condition_assoc]
    rw [← cancel_mono (W z).ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      inc_eq,inc_eq,ha,ha,← Category.assoc,eq,Category.assoc,off i j hij,
      ← Category.assoc,← eq,Category.assoc,off j i (Ne.symm hij),eq]
  refine ⟨C.glueMorphisms k hk,fun i => ?_⟩
  rw [← Category.assoc, show inc z i ≫ C.glueMorphisms k hk = a i ≫ inc z i from
    C.ι_glueMorphisms k hk i, Category.assoc, inc_eq,ha]

lemma inverse {f g : (W z).toScheme ⟶ (W z).toScheme}
    (hf : ∀ i, inc z i ≫ f ≫ (W z).ι = (O (z i)).ι ≫ sp (e i))
    (hg : ∀ i, inc z i ≫ g ≫ (W z).ι = (O (z i)).ι ≫ sp (e i).symm)
    (h : ∀ i, e i (z i) = z i) : f ≫ g = 𝟙 _ := by
  apply (Scheme.Opens.iSupOpenCover (fun i => O (z i))).hom_ext
  intro (i : J)
  obtain ⟨a,ha⟩ := part _ _ (h i)
  have eq : inc z i ≫ f = a ≫ inc z i := by
    rw [← cancel_mono (W z).ι, Category.assoc, hf, Category.assoc, inc_eq,ha]
  change inc z i ≫ f ≫ g = inc z i ≫ 𝟙 _
  rw [← Category.assoc,eq,← cancel_mono (W z).ι, Category.assoc, Category.assoc, hg,
    ← Category.assoc,ha, Category.assoc, sp_inv,Category.comp_id,Category.comp_id,inc_eq]

include fixes off in
lemma twist :
    ∃ f : (W z).toScheme ⟶ Spec R, IsOpenImmersion f ∧
      ∀ i, inc z i ≫ f = (O (z i)).ι ≫ sp (e i) := by
  have h' (i) : (e i).symm (z i) = z i := (e i).symm_apply_eq.mpr (fixes i).symm
  have o' (i j) (hij : i ≠ j) : (O (z j)).ι ≫ sp (e i).symm = (O (z j)).ι := by
    calc
      _ = ((O (z j)).ι ≫ sp (e i)) ≫ sp (e i).symm := by rw [off i j hij]
      _ = _ := by rw [Category.assoc,sp_inv,Category.comp_id]
  obtain ⟨f,hf⟩ := assemble z e fixes off
  obtain ⟨g,hg⟩ := assemble z (fun i => (e i).symm) h' o'
  have : IsIso f := ⟨g, inverse z e hf hg fixes, inverse z (fun i => (e i).symm) hg hf h'⟩
  exact ⟨f ≫ (W z).ι,inferInstance,hf⟩

lemma star {X : Scheme.{0}} {T : J → Scheme.{0}} (a : ∀ j, X ⟶ T j)
    (ha : ∀ j, IsOpenImmersion (a j)) :
    ∃ (Y : Scheme.{0}) (u : X ⟶ Y) (v : ∀ j, T j ⟶ Y), IsOpenImmersion u ∧
      (∀ j, IsOpenImmersion (v j)) ∧ ∀ j, a j ≫ v j = u := by
  let F := WidePushoutShape.wideSpan X T a
  have inst : ∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f) := by
    intro i j f
    change WidePushoutShape.Hom i j at f
    cases f with
    | id i => exact inferInstanceAs (IsOpenImmersion (𝟙 (F.obj i)))
    | init j => exact ha j
  refine ⟨colimit F,colimit.ι F none,fun j => colimit.ι F (some j),?_,?_,?_⟩
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι F none))
  · intro j
    exact inferInstanceAs (IsOpenImmersion (colimit.ι F (some j)))
  · exact fun j => colimit.w F (WidePushoutShape.Hom.init j)

lemma pair {X Z : Scheme.{0}} (a b : Z ⟶ X) [IsOpenImmersion a] [IsOpenImmersion b] :
    ∃ (Y : Scheme.{0}) (u v : X ⟶ Y), IsOpenImmersion u ∧ IsOpenImmersion v ∧ a ≫ u = b ≫ v := by
  obtain ⟨Y,_,v,_,hv,h⟩ := star (J := Bool) (T := fun _ => X)
    (fun j => if j then a else b) (by intro j; cases j <;> simp <;> infer_instance)
  exact ⟨Y,v true,v false,hv _,hv _,(h true).trans (h false).symm⟩

end OMA.Counterexample.Glue

noncomputable section
open AlgebraicGeometry CategoryTheory
open Scheme.Modules
namespace OMA.Counterexample.Geo
open Glue

variable {R : CommRingCat.{0}} {Y : Scheme.{0}}
variable (j k : Spec R ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]

def scalar (U : (Spec R).Opens) : R ⟶ Γ(Y, j ''ᵁ U) :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map U.leTop.op ≫ (j.appIso U).inv

lemma local_eq {X : Scheme.{0}} {U : X.Opens} {a b : X ⟶ Y}
    (h : U.ι ≫ a = U.ι ≫ b) (V : Y.Opens) (ha : U ≤ a ⁻¹ᵁ V) (hb : U ≤ b ⁻¹ᵁ V) :
    a.appLE V U ha = b.appLE V U hb := by
  have hu : ⊤ ≤ U.ι ⁻¹ᵁ U := U.ι_preimage_self.ge
  have : IsIso (U.ι.appLE U ⊤ hu) := by
    rw [Scheme.Opens.ι_appLE]
    have : IsIso (homOfLE (show U.ι ''ᵁ ⊤ ≤ U from by simp)) :=
      isIso_homOfLE (by simp)
    exact inferInstanceAs (IsIso (X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ U from by simp)).op))
  rw [← cancel_mono (U.ι.appLE U ⊤ hu), Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  congr 1

variable (e : R ≃+* R) (z : R)
  (hz : e z = z) (h : (O z).ι ≫ j = (O z).ι ≫ sp e ≫ k)

include hz in
lemma fixed : sp e ''ᵁ O z = O z := by
  have hp : sp e ⁻¹ᵁ O z = O z := by
    exact congrArg O hz
  calc
    _ = sp e ''ᵁ sp e ⁻¹ᵁ O z := by rw [hp]
    _ = O z := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Hom.opensRange_of_isIso,top_inf_eq]

include hz h in
lemma same : j ''ᵁ O z = k ''ᵁ O z := by
  have eq := congrArg (fun f : (O z).toScheme ⟶ Y => Set.range f) h
  apply TopologicalSpace.Opens.ext
  change j '' (O z : Set _) = k '' (O z : Set _)
  have hfix : sp e '' (O z : Set _) = (O z : Set _) :=
    congrArg TopologicalSpace.Opens.carrier (fixed e z hz)
  change Set.range (j ∘ (O z).ι) = Set.range ((k ∘ sp e) ∘ (O z).ι) at eq
  rwa [Set.range_comp,Set.range_comp,Scheme.Opens.range_ι,Set.image_comp,hfix] at eq

include hz h in
lemma scalar_eq (hle : j ''ᵁ O z ≤ k ''ᵁ O z) :
    scalar k (O z) ≫ Y.presheaf.map (homOfLE hle).op =
      (show R ⟶ R from CommRingCat.ofHom e.toRingHom) ≫ scalar j (O z) := by
  have hp : O z ≤ sp e ⁻¹ᵁ O z := by
    exact le_of_eq (congrArg O hz.symm)
  have hk : O z ≤ k ⁻¹ᵁ (k ''ᵁ O z) := (k.preimage_image_eq _).ge
  have hj : O z ≤ j ⁻¹ᵁ (k ''ᵁ O z) := fun x hx => hle ⟨x,hx,rfl⟩
  have heq : j.appLE _ _ hj = k.appLE _ _ hk ≫ (sp e).appLE _ _ hp := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact local_eq h _ _ _
  have he : Y.presheaf.map (homOfLE hle).op = j.appLE _ _ hj ≫ (j.appIso _).inv :=
    (j.appLE_appIso_inv hj).symm
  have idk : (k.appIso (O z)).inv ≫ k.appLE _ _ hk = 𝟙 _ := by
    rw [← k.appIso_hom',Iso.inv_hom_id]
  have natural : (Spec R).presheaf.map (O z).leTop.op ≫ (sp e).appLE _ _ hp =
      (sp e).appTop ≫ (Spec R).presheaf.map (O z).leTop.op := by
    rw [Scheme.Hom.map_appLE]
    rfl
  rw [scalar,scalar,he,heq]
  simp only [Category.assoc]
  rw [← Category.assoc (k.appIso _).inv,idk,Category.id_comp,
    ← Category.assoc _ ((sp e).appLE _ _ hp),natural]
  rw [← Category.assoc (show R ⟶ R from CommRingCat.ofHom e.toRingHom),
    Scheme.ΓSpecIso_inv_naturality,Category.assoc,Category.assoc]

abbrev sec (N : Y.Modules) (U : (Spec R).Opens) :=
  (modulesSpecToSheaf.obj (N.restrict j)).obj.obj (.op U)

variable (N : Y.Modules)
def trans (hle : j ''ᵁ O z ≤ k ''ᵁ O z) (x : sec k N (O z)) : sec j N (O z) :=
  N.presheaf.map (homOfLE hle).op x

include hz h in
lemma trans_smul (hle : j ''ᵁ O z ≤ k ''ᵁ O z) (r : R) (x : sec k N (O z)) :
    trans j k z N hle (r • x) = e r • trans j k z N hle x := by
  have eq := congrArg (fun f : R ⟶ Γ(Y, j ''ᵁ O z) => f r) (scalar_eq j k e z hz h hle)
  change Y.presheaf.map (homOfLE hle).op (scalar k (O z) r) = scalar j (O z) (e r) at eq
  let u : Γ(N, k ''ᵁ O z) := x
  let v : Γ(N, j ''ᵁ O z) := N.presheaf.map (homOfLE hle).op u
  exact (N.val.map_smul (homOfLE hle).op (scalar k (O z) r) u).trans
    (congrArg (fun a : Γ(Y,j ''ᵁ O z) => a • v) eq)

end OMA.Counterexample.Geo

namespace OMA.Counterexample.Geo
open AlgebraicGeometry CategoryTheory Scheme.Modules Glue
variable {R : CommRingCat.{0}} {Y : Scheme.{0}}
variable {j k : Spec R ⟶ Y} [IsOpenImmersion j] [IsOpenImmersion k]
    {P V : ModuleCat.{0} R} {N : Y.Modules}

def send (a : tilde P ≅ N.restrict j) (U : (Spec R).Opens) : P →ₗ[R] sec j N U :=
  (tilde.toOpen P U ≫ (modulesSpecToSheaf.map a.hom).hom.app (.op U)).hom

instance local_send (a : tilde P ≅ N.restrict j) (z : R) :
    IsLocalizedModule.Away z (send a (O z)) := by
  unfold send
  rw [ModuleCat.hom_comp]
  let e := ((modulesSpecToSheaf ⋙ TopCat.Sheaf.forget _ _).mapIso a).app (.op (O z))
  exact (IsLocalizedModule.comp_iff_of_bijective_left (.powers z) (f := (tilde.toOpen P (O z)).hom) e.hom.hom
    (ConcreteCategory.bijective_of_isIso e.hom)).mpr (by infer_instance)

def res (j : Spec R ⟶ Y) [IsOpenImmersion j] (N : Y.Modules)
    {U W : (Spec R).Opens} (h : W ≤ U) : sec j N U →ₗ[R] sec j N W :=
  ((modulesSpecToSheaf.obj (N.restrict j)).obj.map (homOfLE h).op).hom

lemma res_send (a : tilde P ≅ N.restrict j) {U W : (Spec R).Opens}
    (h : W ≤ U) (p : P) : res j N h (send a U p) = send a W p := by
  have eq : (tilde.toOpen P U ≫ (modulesSpecToSheaf.map a.hom).hom.app (.op U)) ≫
      (modulesSpecToSheaf.obj (N.restrict j)).obj.map (homOfLE h).op =
      tilde.toOpen P W ≫ (modulesSpecToSheaf.map a.hom).hom.app (.op W) := by
    rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc]
    exact congrArg (fun f : P ⟶ (modulesSpecToSheaf.obj (tilde P)).obj.obj (.op W) =>
      f ≫ (modulesSpecToSheaf.map a.hom).hom.app (.op W)) (tilde.toOpen_res P U W (homOfLE h))
  exact congrArg (fun f : P ⟶ sec j N W => f.hom p) eq

lemma transport_res (a : tilde V ≅ N.restrict k) {z : R}
    (hle : j ''ᵁ O z ≤ k ''ᵁ O z) {W : (Spec R).Opens} (hw : W ≤ O z) (q : V)
    (hw' : j ''ᵁ W ≤ k ''ᵁ ⊤) :
    res j N hw (trans j k z N hle (send a (O z) q)) =
      N.presheaf.map (homOfLE hw').op (send a ⊤ q) := by
  rw [← res_send a (show O z ≤ ⊤ from le_top)]
  change N.presheaf.map (homOfLE (j.image_mono hw)).op
    (N.presheaf.map (homOfLE hle).op
      (N.presheaf.map (homOfLE (k.image_mono (show O z ≤ ⊤ from le_top))).op _)) = _
  erw [← N.presheaf.map_comp_apply, ← N.presheaf.map_comp_apply]
  rfl

lemma clear (a : tilde P ≅ N.restrict j) (s t : R) (x : sec j N (O s))
    (h : res j N (show O (s*t) ≤ O s from PrimeSpectrum.basicOpen_mul_le_left _ _) x = 0) :
    ∃ n : ℕ, t ^ n • x = 0 := by
  obtain ⟨⟨p,_,m,rfl⟩,hp⟩ := IsLocalizedModule.surj (.powers s) (send a (O s)) x
  change s ^ m • x = send a (O s) p at hp
  have ht : send a (O (s*t)) p = 0 := by
    rw [← res_send a (show O (s*t) ≤ O s from PrimeSpectrum.basicOpen_mul_le_left _ _),
      ← hp,_root_.map_smul,h,smul_zero]
  obtain ⟨⟨_,n,rfl⟩,hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers (s*t)) (send a (O (s*t)))).mp ht
  change (s*t)^n • p = 0 at hn
  have hz := congrArg (send a (O s)) hn
  rw [_root_.map_smul,map_zero,← hp,mul_pow,mul_smul,smul_comm (t^n),← mul_smul,← pow_add] at hz
  have reg : IsSMulRegular (sec j N (O s)) s :=
    (N.restrict j).isSMulRegular_of_le_basicOpen (f := s) le_rfl
  exact ⟨n, (reg.pow (n+m)).right_eq_zero_of_smul hz⟩

def ident (t : R) (N : Y.Modules) (ht : (O t).ι ≫ j = (O t).ι ≫ k)
    (he : j ''ᵁ O t = k ''ᵁ O t) : sec k N (O t) →ₗ[R] sec j N (O t) where
  toFun := trans j k t N he.le
  map_add' x y := map_add (N.presheaf.map (homOfLE he.le).op).hom x y
  map_smul' r x := trans_smul j k (RingEquiv.refl R) t rfl (by
    change (O t).ι ≫ j = (O t).ι ≫ Spec.map (𝟙 R) ≫ k
    rw [Spec.map_id,Category.id_comp,ht]) N he.le r x

lemma transferred (a : tilde P ≅ N.restrict j) (b : tilde V ≅ N.restrict k)
    (s t : R) (hs : j ''ᵁ O s ≤ k ''ᵁ O s) (ht : j ''ᵁ O t ≤ k ''ᵁ O t) (p : P) (q : V)
    (h : send a (O t) p = trans j k t N ht (send b (O t) q)) :
    ∃ n : ℕ, t ^ n • (trans j k s N hs (send b (O s) q) - send a (O s) p) = 0 := by
  have ws : O (s*t) ≤ O s := PrimeSpectrum.basicOpen_mul_le_left _ _
  have wt : O (s*t) ≤ O t := PrimeSpectrum.basicOpen_mul_le_right _ _
  have le := ((j.image_mono ws).trans hs).trans (k.image_mono le_top)
  apply clear a s t
  rw [map_sub,sub_eq_zero,transport_res b hs ws q le,res_send,← res_send a wt,h,
    transport_res b ht wt q le]

end OMA.Counterexample.Geo

namespace OMA.Counterexample.Geo
open AlgebraicGeometry CategoryTheory Scheme.Modules Glue
variable {R : CommRingCat.{0}} {Y : Scheme.{0}}
variable {j k : Spec R ⟶ Y} [IsOpenImmersion j] [IsOpenImmersion k]
    {P V : ModuleCat.{0} R} {N : Y.Modules}

theorem compat (a : tilde P ≅ N.restrict j) (b : tilde V ≅ N.restrict k)
    {x c : R} (d : Shift x c) (e : ℕ → (R ≃+* R))
    (ht : (O d.t).ι ≫ j = (O d.t).ι ≫ k)
    (hs : ∀ n, (O (d.s n)).ι ≫ j = (O (d.s n)).ι ≫ sp (e n) ≫ k)
    (he : ∀ n, e n (d.s n) = d.s n)
    (hx : ∀ n, e n x = x + d.β n) (p : P) (hp : x • p = 0) : d.Compatible p := by
  have et : j ''ᵁ O d.t = k ''ᵁ O d.t := by
    apply same j k (RingEquiv.refl R) d.t rfl
    change (O d.t).ι ≫ j = (O d.t).ι ≫ Spec.map (𝟙 R) ≫ k
    rw [Spec.map_id,Category.id_comp,ht]
  have es (n) := same j k (e n) _ (he n) (hs n)
  let g := (ident d.t N ht et).comp (send b (O d.t))
  have hi : IsIso (homOfLE et.le) := isIso_homOfLE et
  have bij : Function.Bijective (ident d.t N ht et) :=
    ConcreteCategory.bijective_of_isIso (N.presheaf.map (homOfLE et.le).op)
  have hg : IsLocalizedModule.Away d.t g :=
    (IsLocalizedModule.comp_iff_of_bijective_left (.powers d.t) _ bij).mpr (local_send b _)
  refine d.compatible_of_overlap (send a (O d.t)) g
    (fun n => sec j N (O (d.s n))) (fun n => send a (O (d.s n)))
    (fun n q => trans j k _ N (es n).le (send b (O (d.s n)) q)) ?_ ?_ p hp
  · intro n q hq
    rw [← hx, ← trans_smul j k (e n) _ (he n) (hs n), ← _root_.map_smul, hq, map_zero]
    exact map_zero (N.presheaf.map (homOfLE (es n).le).op).hom
  · intro n p' q hq
    exact transferred a b (d.s n) d.t (es n).le et.le p' q hq

open CategoryTheory.Limits
def quotientChart {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N)
    (j : Spec R ⟶ Y) [IsOpenImmersion j] :
    tilde (ModuleCat.of R (((restrictFunctor j ⋙ gamma R).obj N) ⧸
      LinearMap.range ((restrictFunctor j ⋙ gamma R).map g).hom)) ≅
      (cokernel g).restrict j := by
  let h := (restrictFunctor j).map g
  let i := (gamma R).map h
  have iso : cokernel ((tilde.functor R).map i) ≅ cokernel h :=
    cokernel.mapIso _ _ (chartIso (M.restrict j)) (chartIso (N.restrict j))
      (fromTildeΓNatTrans.naturality h)
  exact (tilde.functor R).mapIso (ModuleCat.cokernelIsoRangeQuotient i).symm ≪≫
    PreservesCokernel.iso (tilde.functor R) i ≪≫ iso ≪≫
    (PreservesCokernel.iso (restrictFunctor j) g).symm

end OMA.Counterexample.Geo

namespace OMA.Counterexample
open AlgebraicGeometry CategoryTheory Scheme.Modules Glue

lemma singleChart {R : CommRingCat.{0}} {x c : R} (d : Shift x c) (e : ℕ → (R ≃+* R))
    (hs : ∀ n, e n (d.s n) = d.s n)
    (ht : ∀ n a, ∃ k : ℕ, d.t ^ k * e n a = d.t ^ k * a)
    (ho : ∀ n m, m ≠ n → ∀ a, ∃ k : ℕ, d.s m ^ k * e n a = d.s m ^ k * a) :
    ∃ (Y : Scheme.{0}) (j k : Spec R ⟶ Y), IsOpenImmersion j ∧ IsOpenImmersion k ∧
      (O d.t).ι ≫ j = (O d.t).ι ≫ k ∧
      ∀ n, (O (d.s n)).ι ≫ j = (O (d.s n)).ι ≫ sp (e n) ≫ k := by
  let z : Option ℕ → R := fun l => l.elim d.t d.s
  let f : Option ℕ → (R ≃+* R) := fun l => l.elim (RingEquiv.refl R) e
  have hf : ∀ i, f i (z i) = z i := by
    rintro (_|n)
    · rfl
    · exact hs n
  have off : ∀ i l, i ≠ l → (O (z l)).ι ≫ sp (f i) = (O (z l)).ι := by
    rintro (_|n) l h
    · exact local_id _ _ (fun _ => ⟨0,rfl⟩)
    · cases l with
      | none => exact local_id _ _ (ht n)
      | some m => exact local_id _ _ (ho n m fun he => h (congrArg some he.symm))
  obtain ⟨a,ha,h⟩ := twist z f hf off
  obtain ⟨Y,j,k,hj,hk,hjk⟩ := pair (W z).ι a
  have hh (l : Option ℕ) : (O (z l)).ι ≫ j = (O (z l)).ι ≫ sp (f l) ≫ k := by
    have eq := congrArg (fun q => inc z l ≫ q) hjk
    rw [← Category.assoc, inc_eq, ← Category.assoc, h, Category.assoc] at eq
    exact eq
  refine ⟨Y,j,k,hj,hk,?_,fun n => hh (some n)⟩
  have he := hh none
  rw [← Category.assoc,local_id _ _ (fun _ => ⟨0,rfl⟩)] at he
  exact he

theorem construct {A : Type} [CommRing A] (d : Chain A)
    (surv : ∀ j, ¬ d.x j * d.x 0 ∣ d.coeff 0 j * d.x 0)
    (b : ∀ i, Shift (d.x i) (d.c i)) (e : ℕ → ℕ → (A ≃+* A))
    (hs : ∀ i n, e i n ((b i).s n) = (b i).s n)
    (hx : ∀ i n, e i n (d.x i) = d.x i + (b i).β n)
    (ht : ∀ i n a, ∃ k : ℕ, (b i).t ^ k * e i n a = (b i).t ^ k * a)
    (ho : ∀ i n m, m ≠ n → ∀ a, ∃ k : ℕ, (b i).s m ^ k * e i n a = (b i).s m ^ k * a) :
    Nonempty Witness.{0} := by
  choose T a v ha hv h using fun i =>
    singleChart (R := CommRingCat.of A) (b i) (e i) (hs i) (ht i) (ho i)
  obtain ⟨Y,j,w,hj,hw,hwj⟩ := star a ha
  refine ⟨{ A := A, d := d, survives := surv, b := b, Y := Y, j := j, overlap := ?_ }⟩
  intro M N hM hN g i p hp
  have hi : IsOpenImmersion (v i ≫ w i) := by have := hv i; have := hw i; infer_instance
  refine Geo.compat (Geo.quotientChart g j) (Geo.quotientChart g (v i ≫ w i))
    (b i) (e i) ?_ ?_ (hs i) (hx i) p hp
  · rw [← hwj i, ← Category.assoc, (h i).1, Category.assoc]
  · intro n
    rw [← hwj i, ← Category.assoc, (h i).2, Category.assoc, Category.assoc]

open Model in
theorem inhabitedWitness : Nonempty Witness.{0} :=
  construct d survives shift aut (fun _ _ => rfl) on_coord
    (fun i n => torsion i n _ (.inl rfl))
    (fun i n m hm => torsion i n _ (.inr ⟨m,hm,rfl⟩))

end OMA.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514421.main) :=
  OMA.Counterexample.disproof_of_witness (Classical.choice OMA.Counterexample.inhabitedWitness)
