import OMAStatements.S_mo_199638
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Module.Injective
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace Mo199638

namespace M1

open OMA.S_mo_199638 CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators

def zHatOne : ZHat := ⟨fun _ => 1, fun _ _ _ => map_one _⟩

@[simp] lemma zHat_zero_apply (N : ℕ+) : (0 : ZHat).1 N = 0 := rfl
@[simp] lemma zHat_add_apply (z w : ZHat) (N : ℕ+) : (z + w).1 N = z.1 N + w.1 N := rfl
@[simp] lemma zHat_neg_apply (z : ZHat) (N : ℕ+) : (-z).1 N = -z.1 N := rfl
@[simp] lemma zHat_sub_apply (z w : ZHat) (N : ℕ+) : (z - w).1 N = z.1 N - w.1 N := rfl
@[simp] lemma zHat_nsmul_apply (n : ℕ) (z : ZHat) (N : ℕ+) : (n • z).1 N = n • z.1 N := rfl
@[simp] lemma zHat_one_apply (N : ℕ+) : zHatOne.1 N = 1 := rfl

lemma continuous_zHat_eval (N : ℕ+) :
    @Continuous ZHat (ZMod N) instTopologicalSpaceZHat ⊥ (fun z => z.1 N) := by
  let _ : ∀ M : ℕ+, TopologicalSpace (ZMod M) := fun _ => ⊥
  exact (continuous_apply N).comp continuous_subtype_val

lemma isOpen_zHat_coord_eq (N : ℕ+) (a : ZMod N) :
    IsOpen {g : Multiplicative ZHat | (Multiplicative.toAdd g).1 N = a} :=
  @IsOpen.preimage ZHat (ZMod N) instTopologicalSpaceZHat ⊥ _
    (continuous_zHat_eval N) ({a} : Set (ZMod N)) trivial

lemma isDiscrete_of_stab_contains {M : Rep.{0} ℤ (Multiplicative ZHat)} {m : M.V}
    {N : ℕ+} (hN : ∀ z : ZHat, z.1 N = 0 → M.ρ (Multiplicative.ofAdd z) m = m) :
    IsOpen {g : Multiplicative ZHat | M.ρ g m = m} := by
  rw [isOpen_iff_forall_mem_open]
  intro g₀ hg₀
  refine ⟨{g | (Multiplicative.toAdd g).1 N = (Multiplicative.toAdd g₀).1 N}, ?_,
    isOpen_zHat_coord_eq N _, rfl⟩
  intro g hg
  change M.ρ g m = m
  change M.ρ g₀ m = m at hg₀
  have hdecomp : g =
      Multiplicative.ofAdd (Multiplicative.toAdd g - Multiplicative.toAdd g₀) * g₀ :=
    Multiplicative.toAdd.injective (sub_add_cancel _ _).symm
  rw [hdecomp, Rep.ρ_mul, LinearMap.comp_apply, hg₀]
  exact hN _ (sub_eq_zero.mpr hg)

lemma isDiscrete_iff_exists_level (M : Rep.{0} ℤ (Multiplicative ZHat)) :
    isDiscreteZHatMod M ↔
      ∀ m : M.V, ∃ N : ℕ+, ∀ z : ZHat, z.1 N = 0 → M.ρ (Multiplicative.ofAdd z) m = m := by
  constructor
  · intro hM m
    let _ : ∀ K : ℕ+, TopologicalSpace (ZMod K) := fun _ => ⊥
    obtain ⟨U, hU, hpre⟩ :=
      (@isOpen_induced_iff ZHat (∀ K : ℕ+, ZMod K) Pi.topologicalSpace
        {z : ZHat | M.ρ (Multiplicative.ofAdd z) m = m} Subtype.val).mp (hM m)
    have h0U : (0 : ZHat).1 ∈ U := by
      have hmem : (0 : ZHat) ∈ {z : ZHat | M.ρ (Multiplicative.ofAdd z) m = m} := by
        simp
      have : (0 : ZHat) ∈ Subtype.val ⁻¹' U := by
        exact (Set.ext_iff.mp hpre (0 : ZHat)).mpr hmem
      exact this
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, u, hu, hIu⟩ := hU (0 : ZHat).1 h0U
    refine ⟨⟨∏ i ∈ I, (i : ℕ), Finset.prod_pos fun i _ => i.2⟩, fun z hz => ?_⟩
    have hzU : z ∈ Subtype.val ⁻¹' U := hIu fun i hi => by
      have hdvd : (i : ℕ) ∣ ∏ j ∈ I, (j : ℕ) := Finset.dvd_prod_of_mem _ hi
      have hzi : z.1 i = 0 := by
        rw [← z.2 i ⟨∏ j ∈ I, (j : ℕ), Finset.prod_pos fun j _ => j.2⟩ hdvd, hz, map_zero]
      rw [hzi]; exact (hu i hi).2
    exact (Set.ext_iff.mp hpre z).mp hzU
  · exact fun hM m => let ⟨N, hN⟩ := hM m; isDiscrete_of_stab_contains hN

def dlin {X Y : DiscreteZHatMod} (f : X ⟶ Y) : X.obj.V →+ Y.obj.V where
  toFun x := f.hom.hom x
  map_zero' := map_zero f.hom.hom
  map_add' := map_add f.hom.hom

def mkRep (V : Type) [AddCommGroup V]
    (ρ : Multiplicative ZHat → (V →+ V))
    (h1 : ∀ v, ρ 1 v = v)
    (hm : ∀ g₁ g₂ v, ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)) :
    Rep.{0} ℤ (Multiplicative ZHat) :=
  Rep.of
    { toFun := fun g => AddMonoidHom.toIntLinearMap (ρ g)
      map_one' := LinearMap.ext h1
      map_mul' := fun g₁ g₂ => LinearMap.ext (hm g₁ g₂) }

def mkHom {X Y : DiscreteZHatMod} (f : X.obj.V →+ Y.obj.V)
    (hf : ∀ g : Multiplicative ZHat, ∀ x : X.obj.V, f (X.obj.ρ g x) = Y.obj.ρ g (f x)) :
    X ⟶ Y :=
  letI : Module ℤ X.obj.V := X.obj.hV2
  letI : Module ℤ Y.obj.V := Y.obj.hV2
  ObjectProperty.homMk (Rep.ofHom
    ⟨{ toFun := f
       map_add' := map_add f
       map_smul' := fun r x => by
         change f (@SMul.smul ℤ X.obj.V X.obj.hV2.toSMul r x) =
           @SMul.smul ℤ Y.obj.V Y.obj.hV2.toSMul r (f x)
         rw [Subsingleton.elim X.obj.hV2 (AddCommGroup.toIntModule X.obj.V),
           Subsingleton.elim Y.obj.hV2 (AddCommGroup.toIntModule Y.obj.V)]
         exact map_zsmul f r x },
      fun g => LinearMap.ext fun x => hf g x⟩)

@[simp] lemma mkHom_apply {X Y : DiscreteZHatMod} (f : X.obj.V →+ Y.obj.V) (hf)
    (x : X.obj.V) : dlin (mkHom f hf) x = f x := rfl

lemma hom_comm {X Y : DiscreteZHatMod} (f : X ⟶ Y) (g : Multiplicative ZHat) (x : X.obj.V) :
    dlin f (X.obj.ρ g x) = Y.obj.ρ g (dlin f x) :=
  Rep.hom_comm_apply f.hom g x

lemma dhom_ext {X Y : DiscreteZHatMod} {f₁ f₂ : X ⟶ Y}
    (h : ∀ x : X.obj.V, dlin f₁ x = dlin f₂ x) : f₁ = f₂ :=
  letI : Module ℤ X.obj.V := X.obj.hV2
  letI : Module ℤ Y.obj.V := Y.obj.hV2
  ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext h)))

lemma baer_ext {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (hD : Module.Baer ℤ D) (f : A →+ B) (hf : Function.Injective f) (g : A →+ D) :
    ∃ h : B →+ D, ∀ a : A, h (f a) = g a := by
  obtain ⟨h, hh⟩ := hD.extension_property f.toIntLinearMap hf g.toIntLinearMap
  exact ⟨h.toAddMonoidHom, fun a => LinearMap.congr_fun hh a⟩

instance instContainsZeroDiscrete : isDiscreteZHatMod.ContainsZero where
  exists_zero := ⟨(trivialZHatMod PUnit).obj,
    { unique_to := fun Y => ⟨⟨0⟩, fun f => by
        let _ : Module ℤ Y.V := Y.hV2
        exact Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x : PUnit => by
          cases x; exact map_zero f.hom))⟩
      unique_from := fun X => ⟨⟨0⟩, fun _ => by
        let _ : Module ℤ X.V := X.hV2
        exact Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ =>
          @Subsingleton.elim PUnit inferInstance _ _))⟩ },
    (trivialZHatMod PUnit).property⟩

instance instClosedKernelsDiscrete : isDiscreteZHatMod.IsClosedUnderKernels where
  kernels_le := by
    intro _ h
    rcases h with ⟨f, k, hk, hX, _⟩
    rw [isDiscrete_iff_exists_level] at hX ⊢
    intro v
    obtain ⟨N, hN⟩ := hX (k.ι.hom v)
    refine ⟨N, fun z hz => ?_⟩
    have : Mono k.ι := Fork.IsLimit.mono hk
    have hinj : Function.Injective k.ι.hom := (Rep.mono_iff_injective k.ι).mp inferInstance
    apply hinj
    rw [Rep.hom_comm_apply, hN z hz]

instance instClosedCokernelsDiscrete : isDiscreteZHatMod.IsClosedUnderCokernels where
  cokernels_le := by
    intro _ h
    rcases h with ⟨_, k, hk, _, hY⟩
    rw [isDiscrete_iff_exists_level] at hY ⊢
    intro q
    have : Epi k.π := Cofork.IsColimit.epi hk
    have hsurj : Function.Surjective k.π.hom := (Rep.epi_iff_surjective k.π).mp inferInstance
    obtain ⟨y, rfl⟩ := hsurj q
    obtain ⟨N, hN⟩ := hY y
    refine ⟨N, fun z hz => ?_⟩
    rw [← Rep.hom_comm_apply, hN z hz]

instance instClosedFinProds : isDiscreteZHatMod.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro _ ⟨pres⟩ p
    have hset : {g : Multiplicative ZHat | pres.cone.pt.ρ g p = p} =
        ⋂ j : J, {g : Multiplicative ZHat |
          (pres.diag.obj ⟨j⟩).ρ g ((pres.cone.π.app ⟨j⟩).hom p) =
            (pres.cone.π.app ⟨j⟩).hom p} := by
      ext g
      simp only [Set.mem_iInter]
      refine ⟨fun hg j => ?_, fun hg => ?_⟩
      · have hg' : pres.cone.pt.ρ g p = p := hg
        exact (Rep.hom_comm_apply (pres.cone.π.app ⟨j⟩) g p).symm.trans
          (congrArg (pres.cone.π.app ⟨j⟩).hom hg')
      · let _ : Module ℤ pres.cone.pt.V := pres.cone.pt.hV2
        have hlr : ∀ x : pres.cone.pt.V,
            (pres.cone.pt.leftRegularHom x).hom (MonoidAlgebra.single 1 1) = x :=
          fun x => (Rep.leftRegularHom_hom_single 1 x 1).trans
            ((@one_smul ℤ _ _ pres.cone.pt.hV2.toMulAction _).trans (by rw [map_one]; rfl))
        let m₁ := pres.cone.pt.leftRegularHom (pres.cone.pt.ρ g p)
        let m₂ := pres.cone.pt.leftRegularHom p
        have hm : m₁ = m₂ := pres.isLimit.hom_ext fun ⟨j⟩ =>
          (pres.diag.obj ⟨j⟩).leftRegularHomEquiv.injective (by
            change (pres.cone.π.app ⟨j⟩).hom (m₁.hom (MonoidAlgebra.single 1 1)) =
              (pres.cone.π.app ⟨j⟩).hom (m₂.hom (MonoidAlgebra.single 1 1))
            rw [hlr, hlr]; exact (Rep.hom_comm_apply (pres.cone.π.app ⟨j⟩) g p).trans (hg j))
        have hev := congrArg (fun k : _ ⟶ pres.cone.pt => k.hom (MonoidAlgebra.single 1 1)) hm
        change pres.cone.pt.ρ g p = p; simpa only [m₁, m₂, hlr] using hev
    rw [hset]
    exact isOpen_iInter_of_finite fun j => pres.prop_diag_obj ⟨j⟩ _⟩

def sigmaEnd (M : DiscreteZHatMod) : M.obj.V →+ M.obj.V where
  toFun m := M.obj.ρ (Multiplicative.ofAdd zHatOne) m
  map_zero' := map_zero _
  map_add' := map_add _

lemma rho_nsmul_one (M : DiscreteZHatMod) (n : ℕ) (m : M.obj.V) :
    M.obj.ρ (Multiplicative.ofAdd (n • zHatOne)) m = (sigmaEnd M)^[n] m := by
  induction n generalizing m with
  | zero =>
    simp
  | succ n ih =>
    rw [succ_nsmul', ofAdd_add, Rep.ρ_mul, Function.iterate_succ_apply']
    exact congrArg (sigmaEnd M) (ih m)

lemma exists_level (M : DiscreteZHatMod) (m : M.obj.V) :
    ∃ N : ℕ+, ∀ z : ZHat, z.1 N = 0 → M.obj.ρ (Multiplicative.ofAdd z) m = m :=
  (isDiscrete_iff_exists_level M.obj).mp M.property m

lemma rho_eq_sigma_iterate {M : DiscreteZHatMod} {m : M.obj.V} {N : ℕ+}
    (hN : ∀ z : ZHat, z.1 N = 0 → M.obj.ρ (Multiplicative.ofAdd z) m = m) (z : ZHat) :
    M.obj.ρ (Multiplicative.ofAdd z) m = (sigmaEnd M)^[(z.1 N).val] m := by
  set k := (z.1 N).val
  have hdiff : (z - k • zHatOne).1 N = 0 := by
    simp [k]
  have hz : z = (k • zHatOne) + (z - k • zHatOne) := by abel
  conv_lhs => rw [hz]
  rw [ofAdd_add, Rep.ρ_mul, LinearMap.comp_apply, hN _ hdiff, rho_nsmul_one]

lemma sigma_iterate_level {M : DiscreteZHatMod} {m : M.obj.V} {N : ℕ+}
    (hN : ∀ z : ZHat, z.1 N = 0 → M.obj.ρ (Multiplicative.ofAdd z) m = m) :
    (sigmaEnd M)^[(N : ℕ)] m = m := by
  rw [← rho_nsmul_one]
  apply hN
  simp

lemma rho_fix_of_sigma_fix {M : DiscreteZHatMod} {m : M.obj.V}
    (hm : sigmaEnd M m = m) (g : Multiplicative ZHat) :
    M.obj.ρ g m = m := by
  obtain ⟨N, hN⟩ := exists_level M m
  rw [← ofAdd_toAdd g, rho_eq_sigma_iterate hN]
  exact Function.iterate_fixed hm _

lemma sigma_comm {X Y : DiscreteZHatMod} (f : X ⟶ Y) (x : X.obj.V) :
    (dlin f) (sigmaEnd X x) = sigmaEnd Y ((dlin f) x) :=
  hom_comm f (Multiplicative.ofAdd zHatOne) x

lemma sigma_iterate_comm {X Y : DiscreteZHatMod} (f : X ⟶ Y) (n : ℕ) (x : X.obj.V) :
    (dlin f) ((sigmaEnd X)^[n] x) = (sigmaEnd Y)^[n] ((dlin f) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih, sigma_comm]

abbrev kerObj {X Y : DiscreteZHatMod} (f : X ⟶ Y) : DiscreteZHatMod :=
  ⟨mkRep (dlin f).ker
      (fun g =>
        { toFun := fun x => ⟨X.obj.ρ g x.1, by
            change (dlin f) (X.obj.ρ g x.1) = 0
            rw [hom_comm, x.2, map_zero]⟩
          map_zero' := Subtype.ext (map_zero (X.obj.ρ g))
          map_add' := fun a b => Subtype.ext (map_add (X.obj.ρ g) a.1 b.1) })
      (fun x => Subtype.ext (show (X.obj.ρ 1) x.1 = x.1 by simp))
      (fun g₁ g₂ x => Subtype.ext (show (X.obj.ρ (g₁ * g₂)) x.1 = X.obj.ρ g₁ (X.obj.ρ g₂ x.1) by simp)),
    fun x => by
      rw [show {g : Multiplicative ZHat | _} = {g | X.obj.ρ g x.1 = x.1} from by
        ext g; exact Subtype.ext_iff]
      exact X.property x.1⟩

def kerIncl {X Y : DiscreteZHatMod} (f : X ⟶ Y) : kerObj f ⟶ X :=
  mkHom (dlin f).ker.subtype (fun _ _ => rfl)

lemma injective_of_mono {X Y : DiscreteZHatMod} (f : X ⟶ Y) [Mono f] :
    Function.Injective (dlin f) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have hcomp : kerIncl f ≫ f = 0 := dhom_ext fun y => y.2
  have h0 : kerIncl f = 0 := (cancel_mono f).mp (by simpa using hcomp)
  exact congrArg (fun k : kerObj f ⟶ X => (dlin k) ⟨x, hx⟩) h0

lemma mono_of_injective {X Y : DiscreteZHatMod} (f : X ⟶ Y)
    (hf : Function.Injective (dlin f)) : Mono f :=
  ⟨fun _ _ h => dhom_ext fun z => hf (congrArg (fun k : _ ⟶ Y => (dlin k) z) h)⟩

lemma epi_of_surjective {X Y : DiscreteZHatMod} (f : X ⟶ Y)
    (hf : Function.Surjective (dlin f)) : Epi f :=
  ⟨fun _ _ h => dhom_ext fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun k : X ⟶ _ => (dlin k) x) h⟩

lemma surjective_of_epi {X Y : DiscreteZHatMod} (f : X ⟶ Y) [Epi f] :
    Function.Surjective (dlin f) := by
  intro q
  by_contra hns
  let imSub : AddSubgroup Y.obj.V := (dlin f).range
  let qRep : Rep.{0} ℤ (Multiplicative ZHat) :=
    mkRep (Y.obj.V ⧸ imSub)
        (fun g => QuotientAddGroup.map imSub imSub
          { toFun := Y.obj.ρ g, map_zero' := map_zero _, map_add' := map_add _ }
          (by rintro _ ⟨x, rfl⟩; exact ⟨X.obj.ρ g x, hom_comm f g x⟩))
        (fun y => by
          obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
          exact congrArg (QuotientAddGroup.mk' imSub)
            (show (Y.obj.ρ 1) v = v by simp))
        (fun g₁ g₂ y => by
          obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
          exact congrArg (QuotientAddGroup.mk' imSub)
            (show (Y.obj.ρ (g₁ * g₂)) v = Y.obj.ρ g₁ (Y.obj.ρ g₂ v) by simp))
  have hqDisc : isDiscreteZHatMod qRep := fun y => by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective (s := imSub) y
    obtain ⟨N, hN⟩ := exists_level Y v
    refine isDiscrete_of_stab_contains (M := qRep) (m := QuotientAddGroup.mk v) (N := N)
      fun z hz => congrArg (QuotientAddGroup.mk' imSub) (hN z hz)
  let quotObj : DiscreteZHatMod := ⟨qRep, hqDisc⟩
  let proj : Y ⟶ quotObj := mkHom (QuotientAddGroup.mk' imSub) (fun _ _ => rfl)
  have hgp : f ≫ proj = 0 := dhom_ext fun x => (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
  have hp0 : proj = 0 := (cancel_epi f).mp (by simpa using hgp)
  have hq0 : (dlin proj) q = 0 := congrArg (fun k : Y ⟶ quotObj => (dlin k) q) hp0
  exact hns ((QuotientAddGroup.eq_zero_iff q).mp hq0)

lemma shortExact_of_exact (S : ShortComplex DiscreteZHatMod)
    (hf : Function.Injective (dlin S.f))
    (hg : Function.Surjective (dlin S.g))
    (hex : ∀ x₂ : S.X₂.obj.V, (dlin S.g) x₂ = 0 → ∃ x₁ : S.X₁.obj.V, (dlin S.f) x₁ = x₂) :
    S.ShortExact where
  mono_f := mono_of_injective S.f hf
  epi_g := epi_of_surjective S.g hg
  exact := ShortComplex.exact_of_f_is_kernel S <|
    KernelFork.IsLimit.ofι _ _
      (fun {W} k hk =>
        have hk0 : ∀ z, (dlin S.g) ((dlin k) z) = 0 := fun z =>
          congrArg (fun t : W ⟶ S.X₃ => (dlin t) z) hk
        have hsp : ∀ z, (dlin S.f) (hex ((dlin k) z) (hk0 z)).choose = (dlin k) z :=
          fun z => (hex ((dlin k) z) (hk0 z)).choose_spec
        mkHom
          { toFun := fun z => (hex ((dlin k) z) (hk0 z)).choose
            map_zero' := hf ((hsp 0).trans (by rw [map_zero, map_zero]))
            map_add' := fun a b => hf ((hsp (a + b)).trans (by rw [map_add, map_add, hsp, hsp])) }
          (fun g z => hf ((hsp _).trans ((hom_comm k g z).trans ((congrArg (S.X₂.obj.ρ g) (hsp z).symm).trans (hom_comm S.f g _).symm)))))
      (fun {W} k hk => dhom_ext fun z =>
        (hex ((dlin k) z) (congrArg (fun t : W ⟶ S.X₃ => (dlin t) z) hk)).choose_spec)
      (fun {W} k hk m hm => dhom_ext fun z => hf (by
        have h1 : (dlin S.f) ((dlin m) z) = (dlin k) z :=
          congrArg (fun t : W ⟶ S.X₂ => (dlin t) z) hm
        exact h1.trans
          (hex ((dlin k) z) (congrArg (fun t : W ⟶ S.X₃ => (dlin t) z) hk)).choose_spec.symm))

lemma periodic_sum_mul {A : Type*} [AddCommMonoid A] (f : ℕ → A) (k m : ℕ)
    (hper : ∀ j : ℕ, f (j + k) = f j) :
    ∑ j ∈ Finset.range (m * k), f j = m • ∑ j ∈ Finset.range k, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    clear ih
    induction m with
    | zero => simp
    | succ m ihm => rw [Nat.succ_mul, show m * k + k + j = (m * k + j) + k from by omega, hper, ihm]

noncomputable def orbitAvg {M : DiscreteZHatMod} (ℓ : M.obj.V →+ ℚ) (m : M.obj.V) : ℚ :=
  let N : ℕ := ((exists_level M m).choose : ℕ)
  (N : ℚ)⁻¹ * ∑ j ∈ Finset.range N, ℓ ((sigmaEnd M)^[j] m)

lemma orbitAvg_eq {M : DiscreteZHatMod} (ℓ : M.obj.V →+ ℚ) (m : M.obj.V)
    {k : ℕ} (hk : 0 < k) (hfix : (sigmaEnd M)^[k] m = m) :
    orbitAvg ℓ m = (k : ℚ)⁻¹ * ∑ j ∈ Finset.range k, ℓ ((sigmaEnd M)^[j] m) := by
  set Np := (exists_level M m).choose
  set N : ℕ := (Np : ℕ)
  have hNpos : 0 < N := Np.2
  have hNfix : (sigmaEnd M)^[N] m = m := sigma_iterate_level (exists_level M m).choose_spec
  have h1 : ∑ j ∈ Finset.range (k * N), ℓ ((sigmaEnd M)^[j] m) =
      (k : ℚ) * ∑ j ∈ Finset.range N, ℓ ((sigmaEnd M)^[j] m) := by
    rw [periodic_sum_mul (fun j => ℓ ((sigmaEnd M)^[j] m)) N k
      (fun j => by rw [Function.iterate_add_apply, hNfix]), nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.range (N * k), ℓ ((sigmaEnd M)^[j] m) =
      (N : ℚ) * ∑ j ∈ Finset.range k, ℓ ((sigmaEnd M)^[j] m) := by
    rw [periodic_sum_mul (fun j => ℓ ((sigmaEnd M)^[j] m)) k N
      (fun j => by rw [Function.iterate_add_apply, hfix]), nsmul_eq_mul]
  have heq : (k : ℚ) * ∑ j ∈ Finset.range N, ℓ ((sigmaEnd M)^[j] m) =
      (N : ℚ) * ∑ j ∈ Finset.range k, ℓ ((sigmaEnd M)^[j] m) := by
    rw [← h1, ← h2, mul_comm k N]
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  change (N : ℚ)⁻¹ * ∑ j ∈ Finset.range N, ℓ ((sigmaEnd M)^[j] m) = _
  field_simp
  linarith

lemma orbitAvg_add {M : DiscreteZHatMod} (ℓ : M.obj.V →+ ℚ) (m₁ m₂ : M.obj.V) :
    orbitAvg ℓ (m₁ + m₂) = orbitAvg ℓ m₁ + orbitAvg ℓ m₂ := by
  obtain ⟨N₁, hN₁⟩ := exists_level M m₁
  obtain ⟨N₂, hN₂⟩ := exists_level M m₂
  have hf₁ : (sigmaEnd M)^[(N₁ : ℕ) * (N₂ : ℕ)] m₁ = m₁ := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed (sigma_iterate_level hN₁) _
  have hf₂ : (sigmaEnd M)^[(N₁ : ℕ) * (N₂ : ℕ)] m₂ = m₂ := by
    rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed (sigma_iterate_level hN₂) _
  have hpos : 0 < (N₁ : ℕ) * (N₂ : ℕ) := Nat.mul_pos N₁.2 N₂.2
  have hf12 : (sigmaEnd M)^[(N₁ * N₂ : ℕ)] (m₁ + m₂) = m₁ + m₂ := by
    have hadd : ∀ n a b, (sigmaEnd M)^[n] (a + b) = (sigmaEnd M)^[n] a + (sigmaEnd M)^[n] b := by
      intro n; induction n with
      | zero => simp
      | succ n ih => intro a b; simp [Function.iterate_succ_apply', ih, map_add]
    rw [hadd, hf₁, hf₂]
  have hadd : ∀ n a b, (sigmaEnd M)^[n] (a + b) = (sigmaEnd M)^[n] a + (sigmaEnd M)^[n] b := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro a b; simp [Function.iterate_succ_apply', ih, map_add]
  rw [orbitAvg_eq ℓ (m₁ + m₂) hpos hf12, orbitAvg_eq ℓ m₁ hpos hf₁, orbitAvg_eq ℓ m₂ hpos hf₂,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by rw [hadd, map_add]

lemma orbitAvg_sigma {M : DiscreteZHatMod} (ℓ : M.obj.V →+ ℚ) (m : M.obj.V) :
    orbitAvg ℓ (sigmaEnd M m) = orbitAvg ℓ m := by
  obtain ⟨N, hN⟩ := exists_level M m
  have hf : (sigmaEnd M)^[(N : ℕ)] m = m := sigma_iterate_level hN
  have hfs : (sigmaEnd M)^[(N : ℕ)] (sigmaEnd M m) = sigmaEnd M m := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hf]
  rw [orbitAvg_eq ℓ (sigmaEnd M m) N.2 hfs, orbitAvg_eq ℓ m N.2 hf]
  congr 1
  have hsum : ∑ j ∈ Finset.range (N : ℕ), ℓ ((sigmaEnd M)^[j + 1] m) + ℓ m =
      ℓ m + ∑ j ∈ Finset.range (N : ℕ), ℓ ((sigmaEnd M)^[j] m) := by
    have h1 := Finset.sum_range_succ (fun j => ℓ ((sigmaEnd M)^[j] m)) (N : ℕ)
    have h2 := Finset.sum_range_succ' (fun j => ℓ ((sigmaEnd M)^[j] m)) (N : ℕ)
    simp only [Function.iterate_zero, id_eq, hf] at h1 h2
    linarith
  have h3 : ∑ j ∈ Finset.range (N : ℕ), ℓ ((sigmaEnd M)^[j] (sigmaEnd M m)) =
      ∑ j ∈ Finset.range (N : ℕ), ℓ ((sigmaEnd M)^[j + 1] m) :=
    Finset.sum_congr rfl fun j _ => by rw [Function.iterate_succ_apply]
  exact h3.trans (add_right_cancel (hsum.trans (add_comm _ _)))

noncomputable def orbitAvgHom {M : DiscreteZHatMod} (ℓ : M.obj.V →+ ℚ) :
    M ⟶ trivialZHatMod ℚ :=
  mkHom
    { toFun := orbitAvg ℓ
      map_zero' := by
        rw [orbitAvg_eq ℓ 0 Nat.one_pos (map_zero (sigmaEnd M))]
        simp
      map_add' := orbitAvg_add ℓ }
    (fun g m => by
      obtain ⟨N, hN⟩ := exists_level M m
      change orbitAvg ℓ (M.obj.ρ g m) = orbitAvg ℓ m
      rw [← ofAdd_toAdd g, rho_eq_sigma_iterate hN]
      have hiter : ∀ k : ℕ, orbitAvg ℓ ((sigmaEnd M)^[k] m) = orbitAvg ℓ m := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', orbitAvg_sigma, ih]
      exact hiter _)

abbrev trivialQ : DiscreteZHatMod := trivialZHatMod ℚ
abbrev trivialQModZ : DiscreteZHatMod := trivialZHatMod QModZ

lemma baer_of_int_div {D : Type*} [AddCommGroup D]
    (hdiv : ∀ (n : ℤ), n ≠ 0 → ∀ y : D, ∃ x : D, n • x = y) : Module.Baer ℤ D := by
  intro I g
  obtain ⟨d, rfl⟩ := Submodule.IsPrincipal.principal I
  by_cases hd : d = 0
  · refine ⟨0, fun m hm => ?_⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hm
    have h0 : (⟨d * q, hm⟩ : Ideal.span ({d} : Set ℤ)) = 0 := Subtype.ext (by simp [hd])
    rw [h0, map_zero]; rfl
  · obtain ⟨x, hx⟩ := hdiv d hd (g ⟨d, Ideal.mem_span_singleton_self d⟩)
    refine ⟨{ toFun := fun k => k • x
              map_add' := fun a b => add_zsmul x a b
              map_smul' := fun r a => by simp [mul_zsmul] }, fun m hm => ?_⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hm
    have hgm : g ⟨d * q, hm⟩ = q • g ⟨d, Ideal.mem_span_singleton_self d⟩ := by
      have : (⟨d * q, hm⟩ : Ideal.span ({d} : Set ℤ)) =
          q • ⟨d, Ideal.mem_span_singleton_self d⟩ := Subtype.ext (mul_comm d q)
      rw [this, map_zsmul]
    change (d * q) • x = g ⟨d * q, hm⟩
    rw [hgm, ← hx, mul_comm d q, mul_zsmul]

lemma baer_rat : Module.Baer ℤ ℚ :=
  baer_of_int_div fun n hn y =>
    ⟨y / (n : ℚ), by rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]⟩

lemma baer_qmodz : Module.Baer ℤ QModZ :=
  baer_of_int_div fun n hn y => by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨QuotientAddGroup.mk (q / (n : ℚ)), by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
        mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]⟩

instance instInjectiveTrivialQ : Injective trivialQ where
  factors g f _ := by
    have hinj : Function.Injective (dlin f) := injective_of_mono f
    obtain ⟨h₀, hh₀⟩ := baer_ext baer_rat (dlin f) hinj (dlin g)
    refine ⟨orbitAvgHom h₀, dhom_ext fun x => ?_⟩
    obtain ⟨N, hN⟩ := exists_level _ x
    have hfN : (sigmaEnd _)^[(N : ℕ)] ((dlin f) x) = (dlin f) x := by
      rw [← sigma_iterate_comm, sigma_iterate_level hN]
    change orbitAvg h₀ ((dlin f) x) = (dlin g) x
    rw [orbitAvg_eq h₀ ((dlin f) x) N.2 hfN]
    have hterm : ∀ j : ℕ, h₀ ((sigmaEnd _)^[j] ((dlin f) x)) = (dlin g) x := by
      intro j
      rw [← sigma_iterate_comm, hh₀]
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (sigma_comm g _).trans ih
    let gx : ℚ := (dlin g) x
    have hterm' : ∀ j : ℕ, h₀ ((sigmaEnd _)^[j] ((dlin f) x)) = gx := hterm
    have hsc : ∑ j ∈ Finset.range (N : ℕ), h₀ ((sigmaEnd _)^[j] ((dlin f) x)) =
        (N : ℚ) * gx := by simp [hterm']
    exact (congrArg ((N : ℚ)⁻¹ * ·) hsc).trans
      (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr N.2.ne') gx)

def CoindType (D : Type) [AddCommGroup D] : Type :=
  { φ : ZHat → D // ∃ N : ℕ+, ∀ z w : ZHat, z.1 N = w.1 N → φ z = φ w }

instance instAddCommGroupCoind (D : Type) [AddCommGroup D] : AddCommGroup (CoindType D) where
  zero := ⟨0, ⟨1, fun _ _ _ => rfl⟩⟩
  add φ₁ φ₂ := ⟨φ₁.1 + φ₂.1, by
    obtain ⟨N₁, h₁⟩ := φ₁.2
    obtain ⟨N₂, h₂⟩ := φ₂.2
    refine ⟨N₁ * N₂, fun z w h => ?_⟩
    have hd₁ : (N₁ : ℕ) ∣ (N₁ * N₂ : ℕ) := dvd_mul_right _ _
    have hd₂ : (N₂ : ℕ) ∣ (N₁ * N₂ : ℕ) := dvd_mul_left _ _
    have hz₁ : z.1 N₁ = w.1 N₁ := by rw [← z.2 N₁ (N₁ * N₂) hd₁, ← w.2 N₁ (N₁ * N₂) hd₁, h]
    have hz₂ : z.1 N₂ = w.1 N₂ := by rw [← z.2 N₂ (N₁ * N₂) hd₂, ← w.2 N₂ (N₁ * N₂) hd₂, h]
    exact congrArg₂ (· + ·) (h₁ z w hz₁) (h₂ z w hz₂)⟩
  neg φ := ⟨-φ.1, by
    obtain ⟨N, h⟩ := φ.2
    exact ⟨N, fun z w hzw => congrArg Neg.neg (h z w hzw)⟩⟩
  sub φ₁ φ₂ := ⟨φ₁.1 - φ₂.1, by
    obtain ⟨N₁, h₁⟩ := φ₁.2
    obtain ⟨N₂, h₂⟩ := φ₂.2
    refine ⟨N₁ * N₂, fun z w h => ?_⟩
    have hd₁ : (N₁ : ℕ) ∣ (N₁ * N₂ : ℕ) := dvd_mul_right _ _
    have hd₂ : (N₂ : ℕ) ∣ (N₁ * N₂ : ℕ) := dvd_mul_left _ _
    have hz₁ : z.1 N₁ = w.1 N₁ := by rw [← z.2 N₁ (N₁ * N₂) hd₁, ← w.2 N₁ (N₁ * N₂) hd₁, h]
    have hz₂ : z.1 N₂ = w.1 N₂ := by rw [← z.2 N₂ (N₁ * N₂) hd₂, ← w.2 N₂ (N₁ * N₂) hd₂, h]
    exact congrArg₂ (· - ·) (h₁ z w hz₁) (h₂ z w hz₂)⟩
  nsmul n φ := ⟨n • φ.1, by
    obtain ⟨N, h⟩ := φ.2
    exact ⟨N, fun z w hzw => congrArg (n • ·) (h z w hzw)⟩⟩
  zsmul n φ := ⟨n • φ.1, by
    obtain ⟨N, h⟩ := φ.2
    exact ⟨N, fun z w hzw => congrArg (n • ·) (h z w hzw)⟩⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)

def coindShift {D : Type} [AddCommGroup D] (g : Multiplicative ZHat) :
    CoindType D →+ CoindType D where
  toFun φ := ⟨fun z => φ.1 (z + Multiplicative.toAdd g),
    let ⟨N, hN⟩ := φ.2
    ⟨N, fun _ _ h => hN _ _ (congrArg (· + (Multiplicative.toAdd g).1 N) h)⟩⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

def coindRep (D : Type) [AddCommGroup D] : Rep.{0} ℤ (Multiplicative ZHat) :=
  mkRep (CoindType D) coindShift
    (fun φ => Subtype.ext (funext fun z => congrArg φ.1 (add_zero z)))
    (fun g₁ g₂ φ => Subtype.ext (funext fun z => congrArg φ.1 (by
      have h1 : Multiplicative.toAdd (g₁ * g₂) =
          Multiplicative.toAdd g₂ + Multiplicative.toAdd g₁ := add_comm _ _
      rw [h1, ← add_assoc, add_right_comm])))

lemma coindRep_discrete (D : Type) [AddCommGroup D] : isDiscreteZHatMod (coindRep D) := fun φ => by
  obtain ⟨N, hN⟩ := (show CoindType D from φ).2
  exact isDiscrete_of_stab_contains (M := coindRep D) (m := φ) (N := N) fun z hz =>
    Subtype.ext (funext fun w => hN (w + z) w
      (show w.1 N + z.1 N = w.1 N by rw [hz, add_zero]))

abbrev coind (D : Type) [AddCommGroup D] : DiscreteZHatMod :=
  ⟨coindRep D, coindRep_discrete D⟩

def coindLift {D : Type} [AddCommGroup D] {M : DiscreteZHatMod} (ℓ : M.obj.V →+ D) :
    M ⟶ coind D :=
  mkHom
    { toFun := fun m : M.obj.V => (⟨fun z => ℓ (M.obj.ρ (Multiplicative.ofAdd z) m), by
        obtain ⟨N, hN⟩ := exists_level M m
        refine ⟨N, fun z w h => congrArg ℓ ?_⟩
        have hsub : (z - w).1 N = 0 := sub_eq_zero.mpr h
        have hz : z = w + (z - w) := by abel
        conv_lhs => rw [hz]
        rw [ofAdd_add, Rep.ρ_mul, LinearMap.comp_apply, hN _ hsub]⟩ : CoindType D)
      map_zero' := Subtype.ext (funext fun z => by
        change ℓ ((M.obj.ρ (Multiplicative.ofAdd z)) 0) = 0; rw [map_zero, map_zero])
      map_add' := fun a b => Subtype.ext (funext fun z => by
        change ℓ ((M.obj.ρ (Multiplicative.ofAdd z)) (a + b)) = _
        rw [map_add, map_add]; rfl) }
    (fun g m => Subtype.ext (funext fun z => by
      show ℓ (M.obj.ρ (Multiplicative.ofAdd z) (M.obj.ρ g m)) =
        ℓ (M.obj.ρ (Multiplicative.ofAdd (z + Multiplicative.toAdd g)) m)
      have hgm : Multiplicative.ofAdd (z + Multiplicative.toAdd g) = Multiplicative.ofAdd z * g := rfl
      rw [hgm, Rep.ρ_mul]; rfl))

lemma injective_coind {D : Type} [AddCommGroup D] (hD : Module.Baer ℤ D) :
    Injective (coind D) where
  factors {X Y} g f _ := by
    have hinj : Function.Injective (dlin f) := injective_of_mono f
    let ev0 : X.obj.V →+ D :=
      { toFun := fun x => (show CoindType D from (dlin g) x).1 0
        map_zero' := by rw [map_zero]; rfl
        map_add' := fun a b => by rw [map_add]; rfl }
    obtain ⟨ℓ, hℓ⟩ := baer_ext hD (dlin f) hinj ev0
    refine ⟨coindLift ℓ, dhom_ext fun x => Subtype.ext (funext fun z => ?_)⟩
    change ℓ (Y.obj.ρ (Multiplicative.ofAdd z) ((dlin f) x)) = (show CoindType D from (dlin g) x).1 z
    rw [← hom_comm, hℓ]
    change ((dlin g) (X.obj.ρ (Multiplicative.ofAdd z) x)).1 0 = (show CoindType D from (dlin g) x).1 z
    rw [hom_comm]
    change (show CoindType D from (dlin g) x).1 (0 + z) = (show CoindType D from (dlin g) x).1 z
    rw [zero_add]

lemma exists_injective_ses (M : DiscreteZHatMod) :
    ∃ (S : ShortComplex DiscreteZHatMod) (_ : S.ShortExact),
      S.X₁ = M ∧ Injective S.X₂ := by
  let D : Type := (M.obj.V →+ QModZ) → QModZ
  have hD : Module.Baer ℤ D := baer_of_int_div fun n hn y => by
    have hpt : ∀ χ : M.obj.V →+ QModZ, ∃ c : QModZ, n • c = y χ := fun χ => by
      obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (y χ)
      exact ⟨QuotientAddGroup.mk (q / (n : ℚ)), by
        rw [← hq, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
          mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]⟩
    choose fn hfn using hpt
    exact ⟨fn, funext hfn⟩
  let emb : M.obj.V →+ D :=
    { toFun := fun m χ => χ m, map_zero' := funext fun χ => map_zero χ,
      map_add' := fun a b => funext fun χ => map_add χ a b }
  have hemb : Function.Injective emb := fun a b hab => by
    by_contra hne
    let m : M.obj.V := a - b
    have hm0 : m ≠ 0 := sub_ne_zero.mpr hne
    let sub : AddSubgroup M.obj.V := AddSubgroup.zmultiples m
    have hexχ₀ : ∃ χ₀ : sub →+ QModZ, χ₀ ⟨m, AddSubgroup.mem_zmultiples m⟩ ≠ 0 := by
      open Classical in
      by_cases htor : ∃ k : ℕ, 0 < k ∧ k • m = 0
      · let k := Nat.find htor
        have hkpos : 0 < k := (Nat.find_spec htor).1
        have hkm : k • m = 0 := (Nat.find_spec htor).2
        have hwd : ∀ t₁ t₂ : ℤ, t₁ • m = t₂ • m →
            QuotientAddGroup.mk (s := (Int.castAddHom ℚ).range) ((t₁ : ℚ) / (k : ℚ)) =
              QuotientAddGroup.mk ((t₂ : ℚ) / (k : ℚ)) := by
          intro t₁ t₂ ht
          have hsub : (t₁ - t₂) • m = 0 := by rw [sub_zsmul, ht, add_neg_cancel]
          have hnn : 0 ≤ (t₁ - t₂) % (k : ℤ) := Int.emod_nonneg _ (by omega)
          have hrem : ((t₁ - t₂) % (k : ℤ)).toNat • m = 0 := by
            rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
            have : ((t₁ - t₂) % (k : ℤ)) • m =
                (t₁ - t₂) • m - ((t₁ - t₂) / (k : ℤ)) • ((k : ℤ) • m) := by
              have hadd : ((t₁ - t₂) % (k : ℤ)) • m +
                  ((t₁ - t₂) / (k : ℤ)) • ((k : ℤ) • m) = (t₁ - t₂) • m := by
                rw [← mul_zsmul, ← add_zsmul]; congr 1
                have := Int.mul_ediv_add_emod (t₁ - t₂) (k : ℤ); linarith
              exact eq_sub_of_add_eq hadd
            rw [this, hsub, natCast_zsmul, hkm, smul_zero, sub_zero]
          have hlt : ((t₁ - t₂) % (k : ℤ)).toNat < k := by
            have := Int.emod_lt_of_pos (t₁ - t₂) (by omega : (0 : ℤ) < k); omega
          have hmod0 : (t₁ - t₂) % (k : ℤ) = 0 := by
            by_contra hnz
            exact Nat.find_min htor hlt ⟨by omega, hrem⟩
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod0
          apply QuotientAddGroup.eq.mpr
          refine ⟨-q, ?_⟩
          change (-q : ℚ) = -((t₁ : ℚ) / (k : ℚ)) + (t₂ : ℚ) / (k : ℚ)
          have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
          have hq' : (t₁ : ℚ) - (t₂ : ℚ) = (k : ℚ) * (q : ℚ) := by exact_mod_cast hq
          field_simp; linarith
        let coef : sub → ℤ := fun x => (AddSubgroup.mem_zmultiples_iff.mp x.2).choose
        have hcoef : ∀ x : sub, coef x • m = x.1 := fun x =>
          (AddSubgroup.mem_zmultiples_iff.mp x.2).choose_spec
        refine ⟨{ toFun := fun x => QuotientAddGroup.mk ((coef x : ℚ) / (k : ℚ))
                  map_zero' := by simpa using hwd (coef 0) 0 (by rw [hcoef]; simp)
                  map_add' := fun x y => by
                    rw [← QuotientAddGroup.mk_add, ← add_div, ← Int.cast_add]
                    exact hwd (coef (x + y)) (coef x + coef y)
                      (by rw [hcoef, add_zsmul, hcoef, hcoef]; rfl) }, ?_⟩
        change QuotientAddGroup.mk ((coef ⟨m, _⟩ : ℚ) / (k : ℚ)) ≠ 0
        rw [hwd (coef ⟨m, _⟩) 1 (by rw [hcoef, one_zsmul])]
        intro h0
        obtain ⟨r, hr⟩ := (QuotientAddGroup.eq_zero_iff _).mp h0
        change (r : ℚ) = (1 : ℚ) / (k : ℚ) at hr
        have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
        have hmul : (r : ℤ) * (k : ℤ) = 1 := by
          exact_mod_cast (show (r : ℚ) * (k : ℚ) = 1 by rw [hr]; exact div_mul_cancel₀ 1 hkq)
        have hdvd1 : (k : ℤ) ∣ 1 := ⟨r, by linarith⟩
        have hle1 : (k : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd1
        have hk1 : k = 1 := by omega
        exact hm0 (by simpa [hk1] using hkm)
      · push Not at htor
        have hinj : ∀ t₁ t₂ : ℤ, t₁ • m = t₂ • m → t₁ = t₂ := fun t₁ t₂ ht => by
          by_contra hne'
          have hsub : (t₁ - t₂) • m = 0 := by rw [sub_zsmul, ht, add_neg_cancel]
          have hpos : 0 < (t₁ - t₂).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne')
          rcases Int.natAbs_eq (t₁ - t₂) with he | he
          · exact htor _ hpos (by rw [← natCast_zsmul, ← he, hsub])
          · exact htor _ hpos (by rw [← natCast_zsmul,
              show ((t₁ - t₂).natAbs : ℤ) = -(t₁ - t₂) from by omega, neg_zsmul, hsub, neg_zero])
        let coef : sub → ℤ := fun x => (AddSubgroup.mem_zmultiples_iff.mp x.2).choose
        have hcoef : ∀ x : sub, coef x • m = x.1 := fun x =>
          (AddSubgroup.mem_zmultiples_iff.mp x.2).choose_spec
        refine ⟨{ toFun := fun x => QuotientAddGroup.mk ((coef x : ℚ) / 2)
                  map_zero' := by rw [hinj (coef 0) 0 (by rw [hcoef]; simp)]; simp
                  map_add' := fun x y => by
                    rw [hinj (coef (x + y)) (coef x + coef y)
                      (by rw [hcoef, add_zsmul, hcoef, hcoef]; rfl), ← QuotientAddGroup.mk_add]
                    congr 1; push_cast; ring }, ?_⟩
        change QuotientAddGroup.mk ((coef ⟨m, _⟩ : ℚ) / 2) ≠ 0
        rw [hinj (coef ⟨m, _⟩) 1 (by rw [hcoef, one_zsmul])]
        intro h0
        obtain ⟨r, hr⟩ := (QuotientAddGroup.eq_zero_iff _).mp h0
        change (r : ℚ) = 1 / 2 at hr
        have : (2 : ℤ) * r = 1 := by exact_mod_cast (show (2 : ℚ) * r = 1 by linarith)
        omega
    obtain ⟨χ₀, hχ₀⟩ := hexχ₀
    obtain ⟨χ, hχ⟩ := baer_ext baer_qmodz sub.subtype Subtype.val_injective χ₀
    exact hχ₀ ((hχ ⟨m, AddSubgroup.mem_zmultiples m⟩).symm.trans
      (by change χ (a - b) = 0; rw [map_sub, sub_eq_zero]; exact congrFun hab χ))
  let f : M ⟶ coind D := coindLift emb
  have hf : Function.Injective (dlin f) := fun a b hab =>
    hemb (by
      have h0 := congrFun (congrArg (Subtype.val : CoindType D → _) hab) 0
      change emb ((M.obj.ρ 1) a) = emb ((M.obj.ρ 1) b) at h0
      simpa using h0)
  have : Mono f := mono_of_injective f hf
  exact ⟨ShortComplex.mk f (cokernel.π f) (cokernel.condition f),
    { mono_f := inferInstance, epi_g := inferInstance, exact := ShortComplex.exact_cokernel f },
    rfl, injective_coind hD⟩

def zToQHom : trivialZ ⟶ trivialQ :=
  mkHom (Int.castAddHom ℚ) (fun _ _ => rfl)

def qToQModZHom : trivialQ ⟶ trivialQModZ :=
  mkHom (QuotientAddGroup.mk' (Int.castAddHom ℚ).range) (fun _ _ => rfl)

abbrev sesZ : ShortComplex DiscreteZHatMod where
  X₁ := trivialZ
  X₂ := trivialQ
  X₃ := trivialQModZ
  f := zToQHom
  g := qToQModZHom
  zero := dhom_ext fun n => (QuotientAddGroup.eq_zero_iff _).mpr ⟨n, rfl⟩

lemma sesZ_shortExact : sesZ.ShortExact :=
  shortExact_of_exact sesZ Int.cast_injective (QuotientAddGroup.mk'_surjective _)
    (fun q hq => (QuotientAddGroup.eq_zero_iff q).mp hq)

def qModZConst : trivialQModZ ⟶ coind QModZ :=
  mkHom
    { toFun := fun c : QModZ => (⟨fun _ => c, ⟨1, fun _ _ _ => rfl⟩⟩ : CoindType QModZ)
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
    (fun _ _ => Subtype.ext rfl)

def coindDiff : coind QModZ ⟶ coind QModZ :=
  mkHom
    { toFun := fun φ : CoindType QModZ => (⟨fun z => φ.1 (z + zHatOne) - φ.1 z, by
        obtain ⟨N, hN⟩ := φ.2
        exact ⟨N, fun z w h => congrArg₂ (· - ·) (hN _ _ (show z.1 N + zHatOne.1 N = w.1 N + zHatOne.1 N by rw [h])) (hN _ _ h)⟩⟩ : CoindType QModZ)
      map_zero' := Subtype.ext (funext fun _ => sub_self 0)
      map_add' := fun (a b : CoindType QModZ) => Subtype.ext (funext fun z => by
        change (a.1 _ + b.1 _) - (a.1 z + b.1 z) = (a.1 _ - a.1 z) + (b.1 _ - b.1 z); abel) }
    (fun g (φ : CoindType QModZ) => Subtype.ext (funext fun z =>
      show φ.1 ((z + zHatOne) + Multiplicative.toAdd g) - φ.1 (z + Multiplicative.toAdd g) =
        φ.1 ((z + Multiplicative.toAdd g) + zHatOne) - φ.1 (z + Multiplicative.toAdd g)
      by rw [add_right_comm]))

abbrev sesQModZ : ShortComplex DiscreteZHatMod where
  X₁ := trivialQModZ
  X₂ := coind QModZ
  X₃ := coind QModZ
  f := qModZConst
  g := coindDiff
  zero := dhom_ext fun c : QModZ => Subtype.ext (funext fun _ => sub_self c)

lemma qModZ_torsion (c : QModZ) : ∃ k : ℕ+, (k : ℕ) • c = 0 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine ⟨⟨q.den, q.pos⟩, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; change QuotientAddGroup.mk ((q.den : ℚ) * q) = 0; rw [Rat.den_mul_eq_num]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨q.num, rfl⟩

lemma sesQModZ_shortExact : sesQModZ.ShortExact := by
  refine shortExact_of_exact sesQModZ
    (fun (a b : QModZ) h => congrFun (congrArg (Subtype.val : CoindType QModZ → _) h) 0)
    (fun φ => ?_)
    (fun φ hφ => ?_)
  · obtain ⟨N, hN⟩ := φ.2
    let s : QModZ := ∑ r ∈ Finset.range (N : ℕ), φ.1 (r • zHatOne)
    obtain ⟨k, hk⟩ := qModZ_torsion s
    let M : ℕ+ := k * N
    have hMN : (N : ℕ) ∣ (M : ℕ) := dvd_mul_left _ _
    have hper : ∀ r : ℕ, φ.1 ((r + (N : ℕ)) • zHatOne) = φ.1 (r • zHatOne) := fun r =>
      hN _ _ (by simp [add_nsmul])
    have htot : ∑ r ∈ Finset.range (M : ℕ), φ.1 (r • zHatOne) = 0 := by
      change ∑ r ∈ Finset.range ((k : ℕ) * (N : ℕ)), φ.1 (r • zHatOne) = 0
      rw [periodic_sum_mul _ (N : ℕ) (k : ℕ) hper, hk]
    let ψ : CoindType QModZ :=
      ⟨fun z => ∑ r ∈ Finset.range (z.1 M).val, φ.1 (r • zHatOne),
        ⟨M, fun z w h => by dsimp; rw [h]⟩⟩
    refine ⟨ψ, Subtype.ext (funext fun z => ?_)⟩
    change (∑ r ∈ Finset.range ((z + zHatOne).1 M).val, φ.1 (r • zHatOne)) -
      (∑ r ∈ Finset.range (z.1 M).val, φ.1 (r • zHatOne)) = φ.1 z
    set v := (z.1 M).val
    have hv : v < (M : ℕ) := ZMod.val_lt (z.1 M)
    have hφv : φ.1 (v • zHatOne) = φ.1 z := by
      apply hN
      rw [← z.2 N M hMN, ← (v • zHatOne).2 N M hMN]
      congr 1
      simp [v]
    have hval : ((z + zHatOne).1 M).val = if v + 1 = (M : ℕ) then 0 else v + 1 := by
      have : NeZero (M : ℕ) := ⟨M.2.ne'⟩
      change (z.1 M + 1).val = _
      by_cases hM1 : (M : ℕ) = 1
      · have hv0 : v = 0 := by omega
        have hlt1 : (z.1 M + 1).val < 1 := hM1 ▸ ZMod.val_lt (z.1 M + 1)
        rw [if_pos (by omega)]; omega
      · have : Fact (1 < (M : ℕ)) := ⟨by have := M.2; omega⟩
        rw [ZMod.val_add, ZMod.val_one]
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
    rw [hval]
    split_ifs with h
    · rw [Finset.range_zero, Finset.sum_empty, zero_sub]
      have h1 := Finset.sum_range_succ (fun r => φ.1 (r • zHatOne)) v
      rw [h, htot, hφv] at h1
      exact neg_eq_of_add_eq_zero_right h1.symm
    · rw [Finset.sum_range_succ, add_sub_cancel_left, hφv]
  · refine ⟨φ.1 0, Subtype.ext (funext fun z => ?_)⟩
    obtain ⟨N, hN⟩ := φ.2
    have hstep : ∀ w : ZHat, φ.1 (w + zHatOne) = φ.1 w := fun w =>
      sub_eq_zero.mp (congrFun (congrArg (Subtype.val : CoindType QModZ → _) hφ) w)
    have hnat : ∀ n : ℕ, φ.1 (n • zHatOne) = φ.1 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, hstep, ih]
    change φ.1 0 = φ.1 z
    rw [← hnat (z.1 N).val]
    exact hN _ _ (by simp)

lemma injective_coindQModZ : Injective (coind QModZ) :=
  injective_coind baer_qmodz

noncomputable def homTrivialZCoindEquiv : (trivialZ ⟶ coind QModZ) ≃+ QModZ where
  toFun f := (show CoindType QModZ from (dlin f) (1 : ℤ)).1 0
  invFun c := mkHom
    { toFun := fun n : ℤ => (⟨fun _ => n • c, ⟨1, fun _ _ _ => rfl⟩⟩ : CoindType QModZ)
      map_zero' := Subtype.ext (funext fun _ => zero_zsmul c)
      map_add' := fun a b => Subtype.ext (funext fun _ => add_zsmul c a b) }
    (fun _ _ => Subtype.ext rfl)
  left_inv f := dhom_ext fun n => Subtype.ext (funext fun z => by
    have hinv : (show CoindType QModZ from (dlin f) (1 : ℤ)).1 z = (show CoindType QModZ from (dlin f) (1 : ℤ)).1 0 := by
      have := congrFun (congrArg (Subtype.val : CoindType QModZ → _) (hom_comm f (Multiplicative.ofAdd z) (1 : ℤ))) 0
      change (show CoindType QModZ from (dlin f) (1 : ℤ)).1 0 = (show CoindType QModZ from (dlin f) (1 : ℤ)).1 (0 + z) at this
      simpa using this.symm
    have hn : (dlin f) n = n • (dlin f) (1 : ℤ) := by
      simpa using map_zsmul (dlin f) n (1 : ℤ)
    change n • (show CoindType QModZ from (dlin f) (1 : ℤ)).1 0 = (show CoindType QModZ from (dlin f) n).1 z
    rw [hn, ← hinv]; rfl)
  right_inv c := one_zsmul c
  map_add' _ _ := rfl

noncomputable def ext2ZEquiv :
    letI : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
    Ext.{1} trivialZ trivialZ 2 ≃+ QModZ := by
  letI : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
  haveI : Injective (coind QModZ) := injective_coindQModZ
  haveI : Injective sesQModZ.X₂ := injective_coindQModZ
  let e₁ : (trivialZ ⟶ sesQModZ.X₃) ≃+ Ext.{1} trivialZ sesQModZ.X₁ 1 :=
    AddEquiv.ofBijective
      (AddMonoidHom.comp (sesQModZ_shortExact.extClass.postcomp trivialZ (zero_add 1))
        Ext.addEquiv₀.symm.toAddMonoidHom)
      ⟨fun f₁ f₂ h => by
        have h0 : (Ext.mk₀ (f₁ - f₂)).comp sesQModZ_shortExact.extClass (zero_add 1) = 0 := by
          change (Ext.addEquiv₀.symm (f₁ - f₂)).comp sesQModZ_shortExact.extClass (zero_add 1) = 0
          let pc := sesQModZ_shortExact.extClass.postcomp trivialZ (zero_add 1); change pc (Ext.addEquiv₀.symm (f₁ - f₂)) = 0; rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
        obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ trivialZ sesQModZ_shortExact _
          (zero_add 1) h0
        obtain ⟨k, rfl⟩ := Ext.addEquiv₀.symm.surjective x₂
        have hk : k ≫ coindDiff = f₁ - f₂ := by
          apply Ext.addEquiv₀.symm.injective
          change Ext.mk₀ (k ≫ coindDiff) = Ext.mk₀ (f₁ - f₂)
          rw [← Ext.mk₀_comp_mk₀]; exact hx₂
        have hk0 : k ≫ coindDiff = 0 := dhom_ext fun n => Subtype.ext (funext fun z => by
          have := congrFun (congrArg (Subtype.val : CoindType QModZ → _) (hom_comm k (Multiplicative.ofAdd zHatOne) n)) z
          change (show CoindType QModZ from (dlin k) n).1 z = (show CoindType QModZ from (dlin k) n).1 (z + zHatOne) at this
          exact sub_eq_zero.mpr this.symm)
        exact sub_eq_zero.mp (hk.symm.trans hk0),
       fun y => by
        have hy : y.comp (Ext.mk₀ sesQModZ.f) (add_zero 1) = 0 :=
          Ext.eq_zero_of_injective _
        obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ trivialZ sesQModZ_shortExact y hy
          (zero_add 1)
        exact ⟨Ext.addEquiv₀ x₃, by simpa using hx₃⟩⟩
  haveI : Injective sesZ.X₂ := inferInstanceAs (Injective trivialQ)
  let e₂ : Ext.{1} trivialZ sesZ.X₃ 1 ≃+ Ext.{1} trivialZ sesZ.X₁ 2 :=
    AddEquiv.ofBijective
      (sesZ_shortExact.extClass.postcomp trivialZ (by omega))
      ⟨fun a₁ a₂ h => by
        have h0 : (a₁ - a₂).comp sesZ_shortExact.extClass (by omega : 1 + 1 = 2) = 0 := by
          let pc := sesZ_shortExact.extClass.postcomp trivialZ (by omega : 1 + 1 = 2); change pc (a₁ - a₂) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
        obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ trivialZ sesZ_shortExact _
          (by omega : 1 + 1 = 2) h0
        have hx₂0 : x₂ = 0 := Ext.eq_zero_of_injective x₂
        rw [hx₂0, Ext.zero_comp] at hx₂
        exact sub_eq_zero.mp hx₂.symm,
       fun y => by
        have hy : y.comp (Ext.mk₀ sesZ.f) (add_zero 2) = 0 := Ext.eq_zero_of_injective _
        exact Ext.covariant_sequence_exact₁ trivialZ sesZ_shortExact y hy (by omega)⟩
  exact (homTrivialZCoindEquiv.symm.trans (e₁.trans e₂)).symm

def isFiveSubring : Subring ℚ where
  carrier := { q : ℚ | ∃ (c : ℤ) (r : ℕ), q = (c : ℚ) / (5 : ℚ) ^ r }
  mul_mem' := by
    rintro _ _ ⟨c₁, r₁, rfl⟩ ⟨c₂, r₂, rfl⟩
    exact ⟨c₁ * c₂, r₁ + r₂, by push_cast; rw [pow_add, div_mul_div_comm]⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, r₁, rfl⟩ ⟨c₂, r₂, rfl⟩
    refine ⟨c₁ * 5 ^ r₂ + c₂ * 5 ^ r₁, r₁ + r₂, ?_⟩
    have h₁ : (5 : ℚ) ^ r₁ ≠ 0 := by positivity
    have h₂ : (5 : ℚ) ^ r₂ ≠ 0 := by positivity
    rw [pow_add]; push_cast; field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨c, r, rfl⟩
    exact ⟨-c, r, by push_cast; ring⟩

def liouvilleSum (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 r, 5 ^ j.factorial

lemma factorial_ge_self (j : ℕ) : j ≤ j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ k =>
      calc k + 2 ≤ (k + 2) * (k + 1) := by nlinarith
        _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul_left _ ih
        _ = (k + 2).factorial := Nat.factorial_succ (k + 1)

lemma liouvilleChar_wd (c₁ c₂ : ℤ) (r₁ r₂ : ℕ)
    (h : (c₁ : ℚ) / (5 : ℚ) ^ r₁ = (c₂ : ℚ) / (5 : ℚ) ^ r₂) :
    QuotientAddGroup.mk (s := (Int.castAddHom ℚ).range)
        ((c₁ : ℚ) * (liouvilleSum r₁ : ℚ) / (5 : ℚ) ^ r₁) =
      QuotientAddGroup.mk ((c₂ : ℚ) * (liouvilleSum r₂ : ℚ) / (5 : ℚ) ^ r₂) := by
  have step : ∀ (c : ℤ) (r d : ℕ),
      QuotientAddGroup.mk (s := (Int.castAddHom ℚ).range)
        (((c * 5 ^ d : ℤ) : ℚ) * (liouvilleSum (r + d) : ℚ) / (5 : ℚ) ^ (r + d)) =
      QuotientAddGroup.mk ((c : ℚ) * (liouvilleSum r : ℚ) / (5 : ℚ) ^ r) := by
    intro c r d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, ← ih]
      apply QuotientAddGroup.eq.mpr
      have hsum : liouvilleSum (r + d + 1) = liouvilleSum (r + d) + 5 ^ (r + d + 1).factorial := by
        unfold liouvilleSum
        have hsplit : Finset.Icc 1 (r + d + 1) = insert (r + d + 1) (Finset.Icc 1 (r + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), add_comm]
      have hge : r + d + 1 ≤ (r + d + 1).factorial := factorial_ge_self _
      refine ⟨-c * 5 ^ (d + 1) * 5 ^ ((r + d + 1).factorial - (r + d + 1)), ?_⟩
      change (↑(-c * 5 ^ (d + 1) * 5 ^ ((r + d + 1).factorial - (r + d + 1))) : ℚ) = _
      rw [hsum]
      have hpow : (5 : ℚ) ^ (r + d + 1).factorial =
          (5 : ℚ) ^ ((r + d + 1).factorial - (r + d + 1)) * (5 : ℚ) ^ (r + d + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hge]
      have h1 : (5 : ℚ) ^ (r + d) ≠ 0 := by positivity
      have h2 : (5 : ℚ) ^ (r + d + 1) ≠ 0 := by positivity
      push_cast
      rw [hpow, show (5 : ℚ) ^ (r + d + 1) = (5 : ℚ) ^ (r + d) * 5 from pow_succ _ _]
      field_simp
      ring
  have hce : c₁ * 5 ^ r₂ = c₂ * 5 ^ r₁ := by
    have h1 : (5 : ℚ) ^ r₁ ≠ 0 := by positivity
    have h2 : (5 : ℚ) ^ r₂ ≠ 0 := by positivity
    have hq : (c₁ : ℚ) * (5 : ℚ) ^ r₂ = (c₂ : ℚ) * (5 : ℚ) ^ r₁ := by
      exact (div_eq_div_iff h1 h2).mp h
    exact_mod_cast hq
  rw [← step c₁ r₁ r₂, ← step c₂ r₂ r₁, hce, add_comm r₁ r₂]

noncomputable def liouvilleFiveHom : isFiveSubring →+ QModZ where
  toFun x :=
    let c := x.2.choose
    let r := x.2.choose_spec.choose
    QuotientAddGroup.mk ((c : ℚ) * (liouvilleSum r : ℚ) / (5 : ℚ) ^ r)
  map_zero' := by
    have := liouvilleChar_wd ((0 : isFiveSubring).2.choose) 0
      ((0 : isFiveSubring).2.choose_spec.choose) 0
      (by simpa using (0 : isFiveSubring).2.choose_spec.choose_spec.symm)
    simpa using this
  map_add' x y := by
    set cx := x.2.choose; set rx := x.2.choose_spec.choose
    have hx : (x : ℚ) = (cx : ℚ) / (5 : ℚ) ^ rx := x.2.choose_spec.choose_spec
    set cy := y.2.choose; set ry := y.2.choose_spec.choose
    have hy : (y : ℚ) = (cy : ℚ) / (5 : ℚ) ^ ry := y.2.choose_spec.choose_spec
    set cz := (x + y).2.choose; set rz := (x + y).2.choose_spec.choose
    have hz : ((x + y : isFiveSubring) : ℚ) = (cz : ℚ) / (5 : ℚ) ^ rz :=
      (x + y).2.choose_spec.choose_spec
    have h1 := liouvilleChar_wd cx (cx * 5 ^ ry) rx (rx + ry) (by
      rw [pow_add]; push_cast; field_simp)
    have h2 := liouvilleChar_wd cy (cy * 5 ^ rx) ry (rx + ry) (by
      rw [pow_add]; push_cast; field_simp)
    have h3 := liouvilleChar_wd cz (cx * 5 ^ ry + cy * 5 ^ rx) rz (rx + ry) (by
      rw [← hz, Subring.coe_add, hx, hy, pow_add]; push_cast; field_simp)
    change QuotientAddGroup.mk ((cz : ℚ) * _ / _) =
      QuotientAddGroup.mk ((cx : ℚ) * _ / _) + QuotientAddGroup.mk ((cy : ℚ) * _ / _)
    rw [h1, h2, h3, ← QuotientAddGroup.mk_add]
    congr 1
    push_cast; ring

lemma exists_liouvilleRatChar :
    ∃ χ : ℚ →+ QModZ, ∀ r : ℕ,
      χ (((5 : ℚ) ^ r)⁻¹) =
        QuotientAddGroup.mk ((liouvilleSum r : ℚ) / (5 : ℚ) ^ r) := by
  let incl : isFiveSubring →ₗ[ℤ] ℚ := isFiveSubring.subtype.toAddMonoidHom.toIntLinearMap
  obtain ⟨χ, hχ⟩ := baer_qmodz.extension_property incl Subtype.val_injective
    liouvilleFiveHom.toIntLinearMap
  refine ⟨χ.toAddMonoidHom, fun r => ?_⟩
  have hmem : ((5 : ℚ) ^ r)⁻¹ ∈ isFiveSubring := ⟨1, r, by simp [one_div]⟩
  have := LinearMap.congr_fun hχ ⟨((5 : ℚ) ^ r)⁻¹, hmem⟩
  simp only [LinearMap.comp_apply] at this
  change χ (incl ⟨((5 : ℚ) ^ r)⁻¹, hmem⟩) = _
  rw [this]
  have hwd := liouvilleChar_wd hmem.choose 1 hmem.choose_spec.choose r
    (by rw [← hmem.choose_spec.choose_spec]; simp [one_div])
  change QuotientAddGroup.mk _ = _; rw [hwd]; simp

lemma no_rat_lift_liouville (q : ℚ)
    (h : ∀ r : ℕ, QuotientAddGroup.mk (s := (Int.castAddHom ℚ).range)
      ((liouvilleSum r : ℚ) / (5 : ℚ) ^ r) =
        QuotientAddGroup.mk (q / (5 : ℚ) ^ r)) : False := by
  set a : ℤ := q.num
  set b : ℕ := q.den
  have hb : 0 < b := q.pos
  have hdvd : ∀ r : ℕ, ((5 : ℤ) ^ r) ∣ ((b : ℤ) * (liouvilleSum r : ℤ) - a) := by
    intro r
    obtain ⟨m, hm⟩ := QuotientAddGroup.eq.mp (h r)
    change (m : ℚ) = -((liouvilleSum r : ℚ) / (5 : ℚ) ^ r) + q / (5 : ℚ) ^ r at hm
    refine ⟨-(b : ℤ) * m, ?_⟩
    have hpr : (5 : ℚ) ^ r ≠ 0 := by positivity
    have hq : ((b : ℤ) : ℚ) * (liouvilleSum r : ℚ) - (a : ℚ) =
        (5 : ℚ) ^ r * (-((b : ℤ) : ℚ) * (m : ℚ)) := by
      have hqb : (b : ℚ) * q = (a : ℚ) := Rat.den_mul_eq_num q
      have hm' : (m : ℚ) * (5 : ℚ) ^ r = q - (liouvilleSum r : ℚ) := by
        field_simp at hm ⊢; linarith
      have := congrArg ((b : ℚ) * ·) hm'
      push_cast; linarith
    exact_mod_cast hq
  set r₀ : ℕ := max 3 (max a.natAbs b + 2)
  set N₀ : ℤ := (b : ℤ) * (liouvilleSum r₀ : ℤ) - a
  have hr₀3 : 3 ≤ r₀ := le_max_left _ _
  have hba : max a.natAbs b + 2 ≤ r₀ := le_max_right _ _
  have habs_le : a.natAbs ≤ r₀ := le_trans (le_max_left a.natAbs b) (by omega)
  have ha_le : a ≤ (r₀ : ℤ) := le_trans Int.le_natAbs (by exact_mod_cast habs_le)
  have hb_le : b ≤ r₀ := le_trans (le_max_right a.natAbs b) (by omega)
  have hsum_pos : 5 ^ r₀.factorial ≤ liouvilleSum r₀ := by
    unfold liouvilleSum
    exact Finset.single_le_sum (f := fun j : ℕ => 5 ^ j.factorial) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hr₀_lt : r₀ < 5 ^ r₀.factorial :=
    lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 5))
      (Nat.pow_le_pow_right (by omega) (factorial_ge_self r₀))
  have hN₀_pos : 0 < N₀ := by
    have h1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have h2 : (r₀ : ℤ) < (liouvilleSum r₀ : ℤ) := by exact_mod_cast lt_of_lt_of_le hr₀_lt hsum_pos
    have h3 : (liouvilleSum r₀ : ℤ) ≤ (b : ℤ) * (liouvilleSum r₀ : ℤ) :=
      le_mul_of_one_le_left (by positivity) h1
    dsimp [N₀]; linarith
  have hsum_le : liouvilleSum r₀ ≤ r₀ * 5 ^ r₀.factorial := by
    unfold liouvilleSum
    calc ∑ j ∈ Finset.Icc 1 r₀, 5 ^ j.factorial
        ≤ ∑ _j ∈ Finset.Icc 1 r₀, 5 ^ r₀.factorial :=
          Finset.sum_le_sum fun j hj =>
            Nat.pow_le_pow_right (by omega) (Nat.factorial_le (Finset.mem_Icc.mp hj).2)
      _ = r₀ * 5 ^ r₀.factorial := by simp
  set R : ℕ := (r₀ + 1).factorial - 1
  have hr₀R : r₀ ≤ R := by
    have h1 : r₀ + 1 ≤ (r₀ + 1).factorial := factorial_ge_self _
    omega
  have hN₀_lt : N₀ < (5 : ℤ) ^ R := by
    have ha_neg : -a ≤ (r₀ : ℤ) :=
      le_trans (neg_le_abs a) (by rw [Int.abs_eq_natAbs]; exact_mod_cast habs_le)
    have h1 : N₀ ≤ ((r₀ * r₀ + 1 : ℕ) : ℤ) * (5 : ℤ) ^ r₀.factorial := by
      have hbs : (b : ℤ) * (liouvilleSum r₀ : ℤ) ≤
          (r₀ : ℤ) * ((r₀ : ℤ) * (5 : ℤ) ^ r₀.factorial) := by
        exact mul_le_mul (by exact_mod_cast hb_le) (by exact_mod_cast hsum_le)
          (by positivity) (by positivity)
      have h5 : (r₀ : ℤ) ≤ (5 : ℤ) ^ r₀.factorial := by exact_mod_cast hr₀_lt.le
      push_cast; dsimp [N₀]; nlinarith
    have h2 : r₀ * r₀ + 1 < 5 ^ (r₀ * r₀ + 1) := Nat.lt_pow_self (by omega : 1 < 5)
    have hexp : r₀ * r₀ + 1 + r₀.factorial ≤ R := by
      have hf : (r₀ + 1).factorial = (r₀ + 1) * r₀.factorial := Nat.factorial_succ r₀
      have hfac : r₀ + 2 ≤ r₀.factorial := by
        obtain ⟨k, hkr⟩ : ∃ k, r₀ = k + 3 := ⟨r₀ - 3, by omega⟩
        rw [hkr, Nat.factorial_succ, Nat.factorial_succ]
        have hk : 1 ≤ (k + 1).factorial := Nat.factorial_pos _
        have h1 : (k + 3) * (k + 2) ≤ (k + 3) * ((k + 2) * (k + 1).factorial) :=
          Nat.mul_le_mul_left _ (le_mul_of_one_le_right (by omega) hk)
        nlinarith
      have hmul : r₀ * r₀ + 2 ≤ r₀ * r₀.factorial := by nlinarith
      have hsum_rf : r₀ * r₀ + 2 + r₀.factorial ≤ (r₀ + 1).factorial := by
        rw [hf]; nlinarith
      dsimp [R]; omega
    have hnat : (r₀ * r₀ + 1) * 5 ^ r₀.factorial < 5 ^ R :=
      calc (r₀ * r₀ + 1) * 5 ^ r₀.factorial
          < 5 ^ (r₀ * r₀ + 1) * 5 ^ r₀.factorial :=
            Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 5 ^ (r₀ * r₀ + 1 + r₀.factorial) := (pow_add _ _ _).symm
        _ ≤ 5 ^ R := Nat.pow_le_pow_right (by omega) hexp
    exact lt_of_le_of_lt h1 (by exact_mod_cast hnat)
  have htail : ((5 : ℤ) ^ R) ∣ ((liouvilleSum R : ℤ) - (liouvilleSum r₀ : ℤ)) := by
    have hsplit : (liouvilleSum R : ℤ) - (liouvilleSum r₀ : ℤ) =
        ∑ j ∈ Finset.Icc (r₀ + 1) R, (5 : ℤ) ^ j.factorial := by
      unfold liouvilleSum
      have hunion : Finset.Icc 1 R = Finset.Icc 1 r₀ ∪ Finset.Icc (r₀ + 1) R := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 r₀) (Finset.Icc (r₀ + 1) R) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hunion, Finset.sum_union hdisj]; push_cast; ring
    rw [hsplit]
    refine Finset.dvd_sum fun j hj => pow_dvd_pow 5 ?_
    have hj1 : r₀ + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have := Nat.factorial_le hj1
    omega
  have hdvdN₀ : ((5 : ℤ) ^ R) ∣ N₀ := by
    have hR := hdvd R
    have hdiff : ((5 : ℤ) ^ R) ∣
        (((b : ℤ) * (liouvilleSum R : ℤ) - a) - N₀) := by
      have : ((b : ℤ) * (liouvilleSum R : ℤ) - a) - N₀ =
          (b : ℤ) * ((liouvilleSum R : ℤ) - (liouvilleSum r₀ : ℤ)) := by dsimp [N₀]; ring
      rw [this]; exact dvd_mul_of_dvd_right htail _
    simpa using dvd_sub hR hdiff
  exact not_le_of_gt hN₀_lt (Int.le_of_dvd hN₀_pos hdvdN₀)

lemma exists_right_kernel_ext1 (M : DiscreteZHatMod)
    (P₁ : M.obj.V)     (hP₁_nt : ∀ n : ℕ, 0 < n → n • P₁ ≠ 0)
    (Q : ℕ → M.obj.V)
    (hQ_per : ∀ r : ℕ, (sigmaEnd M)^[5 ^ r] (Q r) = Q r)
    (hQ_tr : ∀ r : ℕ, ∑ j ∈ Finset.range (5 ^ r), (sigmaEnd M)^[j] (Q r) = P₁) :
    letI : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
    ∃ β : Ext.{1} M trivialZ 1, β ≠ 0 ∧
      ∀ α : Ext.{1} trivialZ M 1, α.comp β (by omega : 1 + 1 = 2) = 0 := by
  let _ : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
  let zMap : ℤ →+ M.obj.V :=
    { toFun := fun k => k • P₁
      map_zero' := zero_zsmul P₁
      map_add' := fun a b => add_zsmul P₁ a b }
  have hz_inj : Function.Injective zMap := by
    intro a b hab
    by_contra hne
    have hsub : (a - b) • P₁ = 0 := by
      have hab' : a • P₁ = b • P₁ := hab; rw [sub_zsmul, hab', add_neg_cancel]
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
    · have hpos : 0 < (-(a - b)).toNat := by omega
      have hsm : ((-(a - b)).toNat : ℤ) = -(a - b) := Int.toNat_of_nonneg (by omega)
      apply hP₁_nt _ hpos
      rw [← natCast_zsmul, hsm, neg_zsmul, hsub, neg_zero]
    · have hpos : 0 < (a - b).toNat := by omega
      have hsm : ((a - b).toNat : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
      apply hP₁_nt _ hpos
      rw [← natCast_zsmul, hsm, hsub]
  obtain ⟨ℓ, hℓ⟩ := baer_ext baer_rat zMap hz_inj (Int.castAddHom ℚ)
  have hℓP₁ : ℓ P₁ = 1 := by simpa [zMap] using hℓ 1
  let τ : M ⟶ trivialQ := orbitAvgHom ℓ
  have hτ_kill : ∀ (m : M.obj.V) (k : ℕ), 0 < k → (sigmaEnd M)^[k] m = m →
      ∑ j ∈ Finset.range k, (sigmaEnd M)^[j] m = 0 → (dlin τ) m = 0 := by
    intro m k hk hfix hsum
    change orbitAvg ℓ m = 0
    rw [orbitAvg_eq ℓ m hk hfix, ← map_sum ℓ, hsum, map_zero, mul_zero]
  have hτ_Q : ∀ r : ℕ, (dlin τ) (Q r) = ((5 : ℚ) ^ r)⁻¹ := by
    intro r
    change orbitAvg ℓ (Q r) = _
    rw [orbitAvg_eq ℓ (Q r) (by positivity) (hQ_per r),
      ← map_sum ℓ, hQ_tr r, hℓP₁, mul_one, Nat.cast_pow]
    rfl
  obtain ⟨χ, hχ⟩ := exists_liouvilleRatChar
  let χHom : trivialQ ⟶ trivialQModZ := mkHom χ (fun _ _ => rfl)
  let ψ : M ⟶ trivialQModZ := τ ≫ χHom
  let β : Ext.{1} M trivialZ 1 := (Ext.mk₀ ψ).comp sesZ_shortExact.extClass (zero_add 1)
  refine ⟨β, ?_, ?_⟩
  ·
    intro hβ0
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ M sesZ_shortExact (Ext.mk₀ ψ)
      (zero_add 1) hβ0
    obtain ⟨φ, rfl⟩ := Ext.addEquiv₀.symm.surjective x₂
    have hφψ : φ ≫ qToQModZHom = ψ := by
      apply Ext.addEquiv₀.symm.injective
      change Ext.mk₀ (φ ≫ qToQModZHom) = Ext.mk₀ ψ
      rw [← Ext.mk₀_comp_mk₀]; exact hx₂
    let φq : M.obj.V →+ ℚ := dlin φ
    apply no_rat_lift_liouville (φq P₁)
    intro r
    have hφ_inv : ∀ (m : M.obj.V) (j : ℕ), φq ((sigmaEnd M)^[j] m) = φq m := by
      intro m j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply']; exact (sigma_comm φ _).trans ih
    have hφQ : φq (Q r) = φq P₁ / (5 : ℚ) ^ r := by
      have h1 : φq P₁ = (5 : ℚ) ^ r * φq (Q r) := by
        rw [← hQ_tr r, map_sum]; simp [hφ_inv]
      have hpr : (5 : ℚ) ^ r ≠ 0 := by positivity
      field_simp; linarith
    have heval := congrArg (fun k : M ⟶ trivialQModZ => (dlin k) (Q r)) hφψ
    change QuotientAddGroup.mk (φq (Q r)) = χ ((dlin τ) (Q r)) at heval
    rw [hφQ, hτ_Q r, hχ r] at heval
    exact heval.symm
  ·
    intro α
    obtain ⟨SM, hSM, rfl, hInj⟩ := exists_injective_ses M
    have : Injective SM.X₂ := hInj
    have hα0 : α.comp (Ext.mk₀ SM.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ trivialZ hSM α hα0 (zero_add 1)
    obtain ⟨u, rfl⟩ := Ext.addEquiv₀.symm.surjective x₃
    have : Injective (coind QModZ) := injective_coindQModZ
    have : Mono SM.f := hSM.mono_f
    have : Epi SM.g := hSM.epi_g
    let Ψ : SM.X₂ ⟶ coind QModZ := Injective.factorThru (ψ ≫ qModZConst) SM.f
    have hΨ : SM.f ≫ Ψ = ψ ≫ qModZConst := Injective.comp_factorThru _ _
    have hcomp0 : SM.f ≫ (Ψ ≫ coindDiff) = 0 := by
      rw [← Category.assoc, hΨ, Category.assoc]
      have hzz : qModZConst ≫ coindDiff = 0 := sesQModZ.zero
      rw [hzz, comp_zero]
    let Ψbar : SM.X₃ ⟶ coind QModZ := hSM.exact.desc (Ψ ≫ coindDiff) hcomp0
    have hΨbar : SM.g ≫ Ψbar = Ψ ≫ coindDiff := hSM.exact.g_desc (Ψ ≫ coindDiff) hcomp0
    let mor : SM ⟶ sesQModZ :=
      { τ₁ := ψ
        τ₂ := Ψ
        τ₃ := Ψbar
        comm₁₂ := hΨ.symm
        comm₂₃ := hΨbar.symm }
    have hnat := ShortComplex.ShortExact.extClass_naturality hSM sesQModZ_shortExact mor
    have huΨ : u ≫ Ψbar = 0 := by
      refine dhom_ext fun n => ?_
      have hsurj : Function.Surjective (dlin SM.g) := surjective_of_epi SM.g
      obtain ⟨y, hy⟩ := hsurj ((dlin u) n)
      have hgy : (dlin SM.g) (sigmaEnd SM.X₂ y - y) = 0 := by
        rw [map_sub, sigma_comm, hy, ← sigma_comm u]; change (dlin u) n - (dlin u) n = 0
        exact sub_self _
      have hexact : ∃ m : SM.X₁.obj.V, (dlin SM.f) m = sigmaEnd SM.X₂ y - y := by
        let testObj : DiscreteZHatMod := kerObj SM.g
        let liftK : testObj ⟶ SM.X₁ := hSM.exact.lift (kerIncl SM.g) (dhom_ext fun z => z.2)
        have hliftK : liftK ≫ SM.f = kerIncl SM.g :=
          hSM.exact.lift_f (kerIncl SM.g) (dhom_ext fun z => z.2)
        exact ⟨(dlin liftK) (⟨sigmaEnd SM.X₂ y - y, hgy⟩ : (dlin SM.g).ker),
          congrArg (fun k : testObj ⟶ SM.X₂ =>
            (dlin k) (⟨sigmaEnd SM.X₂ y - y, hgy⟩ : (dlin SM.g).ker)) hliftK⟩
      obtain ⟨m, hm⟩ := hexact
      obtain ⟨Ny, hNy⟩ := exists_level SM.X₂ y
      obtain ⟨Nm, hNm⟩ := exists_level SM.X₁ m
      let K : ℕ := (Ny : ℕ) * (Nm : ℕ)
      have hKpos : 0 < K := Nat.mul_pos Ny.2 Nm.2
      have hyK : (sigmaEnd SM.X₂)^[K] y = y := by
        change (sigmaEnd SM.X₂)^[(Ny : ℕ) * (Nm : ℕ)] y = y
        rw [Function.iterate_mul]; exact Function.iterate_fixed (sigma_iterate_level hNy) _
      have hmK : (sigmaEnd SM.X₁)^[K] m = m := by
        change (sigmaEnd SM.X₁)^[(Ny : ℕ) * (Nm : ℕ)] m = m
        rw [mul_comm, Function.iterate_mul]
        exact Function.iterate_fixed (sigma_iterate_level hNm) _
      have hsum_m : ∑ j ∈ Finset.range K, (sigmaEnd SM.X₁)^[j] m = 0 := by
        apply injective_of_mono SM.f
        rw [map_zero, map_sum]
        have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k,
            (dlin SM.f) ((sigmaEnd SM.X₁)^[j] m) = (sigmaEnd SM.X₂)^[k] y - y := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, sigma_iterate_comm, hm]
            have hsub : ∀ r (a b : SM.X₂.obj.V),
                (sigmaEnd SM.X₂)^[r] (a - b) = (sigmaEnd SM.X₂)^[r] a - (sigmaEnd SM.X₂)^[r] b := by
              intro r; induction r with
              | zero => simp
              | succ r ihr => intro a b; simp [Function.iterate_succ_apply', ihr, map_sub]
            rw [hsub, ← Function.iterate_succ_apply (sigmaEnd SM.X₂) k y]
            abel
        rw [htel K, hyK, sub_self]
      have hψm : (dlin ψ) m = 0 := by
        change χ ((dlin τ) m) = 0
        rw [hτ_kill m K hKpos hmK hsum_m, map_zero]
      change (dlin Ψbar) ((dlin u) n) = 0
      rw [← hy]
      change (dlin (SM.g ≫ Ψbar)) y = 0
      rw [hΨbar]
      refine (Subtype.ext (funext fun z => ?_) : (show CoindType QModZ from _) = 0)
      change (show CoindType QModZ from (dlin Ψ) y).1 (z + zHatOne) - (show CoindType QModZ from (dlin Ψ) y).1 z = 0
      have hcomm := congrFun (congrArg (Subtype.val : CoindType QModZ → _) (hom_comm Ψ (Multiplicative.ofAdd zHatOne) y)) z
      change (show CoindType QModZ from (dlin Ψ) (sigmaEnd SM.X₂ y)).1 z = (show CoindType QModZ from (dlin Ψ) y).1 (z + zHatOne) at hcomm
      rw [← hcomm]
      have hsubΨ : (show CoindType QModZ from (dlin Ψ) (sigmaEnd SM.X₂ y)).1 z -
          (show CoindType QModZ from (dlin Ψ) y).1 z =
          (show CoindType QModZ from (dlin Ψ) (sigmaEnd SM.X₂ y - y)).1 z := by
        rw [map_sub]; rfl
      rw [hsubΨ]
      rw [← hm]
      change (show CoindType QModZ from (dlin (SM.f ≫ Ψ)) m).1 z = 0
      rw [hΨ]
      change (dlin ψ) m = 0
      exact hψm
    change ((Ext.mk₀ u).comp hSM.extClass (zero_add 1)).comp
      ((Ext.mk₀ ψ).comp sesZ_shortExact.extClass (zero_add 1)) (by omega) = 0
    rw [← Ext.comp_assoc (a₁₂ := 1) _ _ _ (add_zero 1) (by omega) (by omega),
      Ext.comp_assoc (Ext.mk₀ u) hSM.extClass (Ext.mk₀ ψ) (zero_add 1) (add_zero 1) (zero_add 1)]
    change ((Ext.mk₀ u).comp (hSM.extClass.comp (Ext.mk₀ mor.τ₁) (add_zero 1)) (zero_add 1)).comp
      sesZ_shortExact.extClass (by omega) = 0
    rw [hnat, ← Ext.comp_assoc (Ext.mk₀ u) (Ext.mk₀ mor.τ₃) sesQModZ_shortExact.extClass
      (zero_add 0) (zero_add 1) (zero_add 1), Ext.mk₀_comp_mk₀]
    change ((Ext.mk₀ (u ≫ Ψbar)).comp _ _).comp _ _ = 0
    rw [huΨ, Ext.mk₀_zero, Ext.zero_comp, Ext.zero_comp]

end M1

namespace M2

open OMA.S_mo_199638 Polynomial
open scoped BigOperators Classical

noncomputable section

def zHatOne : ZHat := ⟨fun _ => 1, fun _ _ _ => map_one _⟩

instance instT2ZHat : T2Space (Multiplicative ZHat) :=
  ⟨fun x y hxy => by
    have hsub : ∃ N : ℕ+, (Multiplicative.toAdd x).1 N ≠ (Multiplicative.toAdd y).1 N := by
      by_contra hall; push Not at hall
      exact hxy (Multiplicative.toAdd.injective (Subtype.ext (funext hall)))
    obtain ⟨N, hN⟩ := hsub
    let proj : Multiplicative ZHat → ZMod N := fun g => (Multiplicative.toAdd g).1 N
    have hopen : ∀ a : ZMod N, IsOpen (proj ⁻¹' {a}) := fun a => by
      let _ : ∀ M : ℕ+, TopologicalSpace (ZMod M) := fun _ => ⊥
      refine ⟨Set.pi ({N} : Set ℕ+) (fun i => if h : i = N then {h ▸ a} else Set.univ),
        isOpen_set_pi (Set.finite_singleton N) (fun _ _ => trivial), ?_⟩
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, proj]
      refine ⟨fun h => show g.1 N = a by simpa using h N rfl, fun h i hi => ?_⟩
      cases hi
      have h' : g.1 N = a := h
      simpa using h'
    exact ⟨proj ⁻¹' {proj x}, proj ⁻¹' {proj y}, hopen _, hopen _, rfl, rfl,
      Set.disjoint_left.mpr fun _ hgx hgy => hN (hgx.symm.trans hgy)⟩⟩

lemma zHat_modEq (z : ZHat) {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)) :
    (z.1 N).val ≡ (z.1 M).val [MOD (M : ℕ)] := by
  have : NeZero (M : ℕ) := ⟨M.2.ne'⟩
  have : NeZero (N : ℕ) := ⟨N.2.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  calc ((z.1 N).val : ZMod M)
      = ZMod.cast (z.1 N) := ZMod.natCast_val (z.1 N)
    _ = ZMod.castHom h (ZMod M) (z.1 N) := (ZMod.castHom_apply (z.1 N)).symm
    _ = z.1 M := z.2 M N h
    _ = ((z.1 M).val : ZMod M) := (ZMod.natCast_zmod_val (z.1 M)).symm

instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev Kbar : Type := PadicAlgCl 5

def K5 : IntermediateField ℚ_[5] Kbar := ⊥

abbrev AbsGal5 : Type := Kbar ≃ₐ[K5] Kbar

def inertiaSet5 : Set AbsGal5 :=
  { g : AbsGal5 | ∀ x : Kbar, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 }

lemma ultra_add (x y : Kbar) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean 5 x y

lemma ultra_sub (x y : Kbar) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using ultra_add x (-y)

lemma ultra_sum {ι : Type*} (s : Finset ι) (f : ι → Kbar) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.cons_induction with
  | empty => simpa using hC
  | cons a s has ih =>
    rw [Finset.sum_cons]
    exact le_trans (ultra_add _ _) (max_le (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi)))

lemma ultra_eq_of_lt {x y : Kbar} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm (le_trans (ultra_add x y) (max_eq_left h.le).le)
  have hx : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
    simpa using ultra_sub (x + y) y
  rcases le_max_iff.mp hx with h1 | h2
  · exact h1
  · exact absurd h2 (not_le_of_gt h)

lemma norm_gal_eq (g : AbsGal5) (x : Kbar) : ‖g x‖ = ‖x‖ := by
  let g' : Kbar ≃ₐ[ℚ_[5]] Kbar :=
    { g.toRingEquiv with
      commutes' := fun r => by
        change g (algebraMap K5 Kbar (algebraMap ℚ_[5] K5 r)) = _
        exact g.commutes (algebraMap ℚ_[5] K5 r) }
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv g' x).symm

lemma norm_five : ‖(5 : Kbar)‖ = (1 / 5 : ℝ) := by
  have h : ‖algebraMap ℚ_[5] Kbar (5 : ℚ_[5])‖ = ‖(5 : ℚ_[5])‖ :=
    @PadicAlgCl.norm_extends 5 _ (5 : ℚ_[5])
  have h5 : ‖(5 : ℚ_[5])‖ = 1 / 5 := by simpa using (Padic.norm_p (p := 5))
  rw [map_ofNat, h5] at h
  exact h

lemma extend_algHom_to_absGal {E : IntermediateField ℚ_[5] Kbar} (f : E →ₐ[ℚ_[5]] Kbar) :
    ∃ g : AbsGal5, ∀ x : E, g x.1 = f x := by
  have : Algebra.IsAlgebraic ℚ_[5] Kbar := PadicAlgCl.isAlgebraic 5
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits' (E := Kbar) f
    fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩
  let g0 : Kbar ≃ₐ[ℚ_[5]] Kbar := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  exact ⟨{ g0.toRingEquiv with
    commutes' := fun k => by
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp k.2
      change ψ k.1 = k.1
      have hr' : algebraMap ℚ_[5] Kbar r = k.1 := hr
      rw [← hr', ψ.commutes] }, fun x => AlgHom.congr_fun hψ x⟩

lemma norm_nat_le_one (n : ℕ) : ‖(n : Kbar)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (ultra_add _ _) (max_le ih (by simp))

lemma norm_int_le_one (n : ℤ) : ‖(n : Kbar)‖ ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using norm_nat_le_one k
  · simpa using norm_nat_le_one k

lemma norm_nat_eq_one_of_not_dvd {n : ℕ} (h : ¬ 5 ∣ n) : ‖(n : Kbar)‖ = 1 := by
  change ‖algebraMap ℚ_[5] Kbar (n : ℚ_[5])‖ = 1
  rw [PadicAlgCl.norm_extends]
  have hle : ‖(n : ℚ_[5])‖ ≤ 1 := by simpa using (n : ℤ_[5]).2
  have hge : ¬ ‖(n : ℚ_[5])‖ < 1 := by
    intro hlt
    have hlt' : ‖((n : ℤ) : ℤ_[5])‖ < 1 := by simpa using hlt
    exact h (by exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (n : ℤ)).mp hlt')
  exact le_antisymm hle (not_lt.mp hge)

def inertiaSub : Subgroup AbsGal5 where
  carrier := inertiaSet5
  one_mem' x _ := by simp
  mul_mem' {g₁ g₂} h₁ h₂ x hx := by
    have hsplit : (g₁ * g₂) x - x = g₁ (g₂ x - x) + (g₁ x - x) := by
      change g₁ (g₂ x) - x = _; rw [map_sub]; abel
    rw [hsplit]
    exact lt_of_le_of_lt (ultra_add _ _) (max_lt (by rw [norm_gal_eq]; exact h₂ x hx) (h₁ x hx))
  inv_mem' {g} h x hx := by
    have hx' : ‖g⁻¹ x‖ ≤ 1 := by rw [norm_gal_eq]; exact hx
    have : ‖g⁻¹ x - x‖ = ‖g (g⁻¹ x) - g⁻¹ x‖ := by
      rw [show g (g⁻¹ x) = x from g.apply_symm_apply x, norm_sub_rev]
    rw [this]; exact h _ hx'

instance instInertiaNormal : inertiaSub.Normal where
  conj_mem g hg k x hx := by
    have hkx : ‖k⁻¹ x‖ ≤ 1 := by rw [norm_gal_eq]; exact hx
    have : (k * g * k⁻¹) x - x = k (g (k⁻¹ x) - k⁻¹ x) := by
      change k (g (k⁻¹ x)) - x = _
      rw [map_sub, show k (k⁻¹ x) = x from k.apply_symm_apply x]
    rw [this, norm_gal_eq]; exact hg _ hkx

def valRing : Subring Kbar where
  carrier := { x : Kbar | ‖x‖ ≤ 1 }
  mul_mem' {a b} ha hb := by change ‖a * b‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg b) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (ultra_add a b) (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def maxIdeal : Ideal valRing where
  carrier := { x : valRing | ‖x.1‖ < 1 }
  add_mem' {a b} ha hb := lt_of_le_of_lt (ultra_add a.1 b.1) (max_lt ha hb)
  zero_mem' := by change ‖(0 : Kbar)‖ < 1; simp
  smul_mem' c {x} hx := by
    change ‖c.1 * x.1‖ < 1
    rw [norm_mul]
    rcases eq_or_lt_of_le (norm_nonneg c.1) with h0 | hpos
    · rw [← h0, zero_mul]; norm_num
    · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_left hx hpos) c.2

instance instMaxIdealMaximal : maxIdeal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => by have : ‖(1 : Kbar)‖ < 1 := h1; norm_num at this, fun J x hIJ hx hxJ => ?_⟩
  have hnorm1 : ‖x.1‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
  have hx0 : x.1 ≠ 0 := fun h => by simp [h] at hnorm1
  let y : valRing := ⟨x.1⁻¹, by change ‖x.1⁻¹‖ ≤ 1; rw [norm_inv, hnorm1, inv_one]⟩
  have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
  rw [← hyx]; exact J.mul_mem_left y hxJ

abbrev ResField : Type := valRing ⧸ maxIdeal

instance instFieldResField : Field ResField := Ideal.Quotient.field maxIdeal

def resMap : valRing →+* ResField := Ideal.Quotient.mk maxIdeal

lemma resMap_eq_zero_iff (x : valRing) : resMap x = 0 ↔ ‖x.1‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma resMap_eq_iff (x y : valRing) : resMap x = resMap y ↔ ‖x.1 - y.1‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, resMap_eq_zero_iff]; rfl

instance instCharPResField : CharP ResField 5 :=
  (CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 5)).mpr (by
    change resMap (5 : valRing) = 0
    rw [resMap_eq_zero_iff]
    change ‖(5 : Kbar)‖ < 1
    rw [norm_five]; norm_num)

instance instAlgebraZMod5Res : Algebra (ZMod 5) ResField :=
  (ZMod.castHom (dvd_refl 5) ResField).toAlgebra

instance instIsAlgClosedRes : IsAlgClosed ResField := by
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  have hd : 0 < p.natDegree := hirr.natDegree_pos
  choose liftCoeff hlift using fun i : ℕ =>
    (Ideal.Quotient.mk_surjective (I := maxIdeal) (p.coeff i))
  let P : Kbar[X] := X ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, C (liftCoeff i).1 * X ^ i
  have hPdeg : P.natDegree = p.natDegree := by
    dsimp [P]
    refine (Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_).trans
      (Polynomial.natDegree_X_pow _)
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hd, fun i hi => lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _)
      (Finset.mem_range.mp hi)⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)))
  have hα_le : ‖α‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have heq : α ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, (liftCoeff i).1 * α ^ i := by
      have := hα
      simp only [P, Polynomial.IsRoot.def, eval_add, eval_pow, eval_X, eval_finsetSum,
        eval_mul, eval_C] at this
      exact eq_neg_of_add_eq_zero_left this
    have hlhs : ‖α ^ p.natDegree‖ = ‖α‖ ^ p.natDegree := norm_pow α _
    have hrhs : ‖-∑ i ∈ Finset.range p.natDegree, (liftCoeff i).1 * α ^ i‖ ≤
        ‖α‖ ^ (p.natDegree - 1) := by
      rw [norm_neg]
      refine ultra_sum _ _ (by positivity) fun i hi => ?_
      rw [norm_mul, norm_pow]
      calc ‖(liftCoeff i).1‖ * ‖α‖ ^ i
          ≤ 1 * ‖α‖ ^ i := mul_le_mul_of_nonneg_right (liftCoeff i).2 (by positivity)
        _ = ‖α‖ ^ i := one_mul _
        _ ≤ ‖α‖ ^ (p.natDegree - 1) :=
            pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.mp hi; omega)
    have hlt : ‖α‖ ^ (p.natDegree - 1) < ‖α‖ ^ p.natDegree :=
      pow_lt_pow_right₀ hgt (by omega)
    linarith [heq ▸ hlhs]
  let αv : valRing := ⟨α, hα_le⟩
  refine ⟨resMap αv, ?_⟩
  have hp_eq : p = X ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, C (p.coeff i) * X ^ i := by
    ext k
    simp only [coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
    by_cases hk : k < p.natDegree
    · rw [if_neg hk.ne, zero_add, Finset.sum_eq_single k
        (fun b _ hbk => by rw [if_neg hbk.symm, mul_zero])
        (fun h => absurd (Finset.mem_range.mpr hk) h), if_pos rfl, mul_one]
    · rw [Finset.sum_eq_zero (fun b hb => by
        rw [if_neg (by have := Finset.mem_range.mp hb; omega), mul_zero]), add_zero]
      by_cases heq : k = p.natDegree
      · rw [if_pos heq, heq, hmon.coeff_natDegree]
      · rw [if_neg heq, coeff_eq_zero_of_natDegree_lt (by omega)]
  have hP0 : α ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (liftCoeff i).1 * α ^ i = 0 := by
    simpa [P, eval_finsetSum] using hα
  have hrm' : resMap αv ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, resMap (liftCoeff i) * resMap αv ^ i = 0 := by
    have hv : αv ^ p.natDegree +
        ∑ i ∈ Finset.range p.natDegree, liftCoeff i * αv ^ i = 0 := Subtype.ext (by
      simpa using hP0)
    simpa [map_add, map_pow, map_sum, map_mul] using congrArg resMap hv
  change p.eval (resMap αv) = 0
  rw [hp_eq]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, ← hlift]
  exact hrm'

lemma padic_int_mod5 (b : ℚ_[5]) (hb : ‖b‖ ≤ 1) :
    ∃ c : ℕ, c < 5 ∧ ‖b - (c : ℚ_[5])‖ < 1 := by
  let bz : ℤ_[5] := ⟨b, hb⟩
  refine ⟨PadicInt.appr bz 1, ?_, ?_⟩
  · simpa using PadicInt.appr_lt bz 1
  · have hdvd : (5 : ℤ_[5]) ∣ (bz - (PadicInt.appr bz 1 : ℤ_[5])) :=
      Ideal.mem_span_singleton.mp (by simpa using PadicInt.appr_spec 1 bz)
    obtain ⟨u, hu⟩ := hdvd
    have hbu : b - ((PadicInt.appr bz 1 : ℕ) : ℚ_[5]) = (5 : ℚ_[5]) * u.1 := congrArg Subtype.val hu
    have h5 : ‖(5 : ℚ_[5])‖ = 1 / 5 := by simpa using (Padic.norm_p (p := 5))
    have hu1 : ‖(u : ℚ_[5])‖ ≤ 1 := u.2
    rw [hbu, norm_mul, h5]
    linarith [norm_nonneg (u : ℚ_[5])]

instance instIsAlgebraicRes : Algebra.IsAlgebraic (ZMod 5) ResField := by
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  let P : ℚ_[5][X] := minpoly ℚ_[5] x.1
  have hPne : P ≠ 0 := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic x.1).isIntegral
  have hsupp : (Finset.range (P.natDegree + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1))
    (fun i => ‖P.coeff i‖) hsupp
  have ha₀ : P.coeff i₀ ≠ 0 := by
    intro h0
    have hlead : ‖P.coeff P.natDegree‖ ≤ 0 := by
      simpa [h0] using hmax P.natDegree (Finset.mem_range.mpr (by omega))
    exact hPne (Polynomial.leadingCoeff_eq_zero.mp
      (norm_eq_zero.mp (le_antisymm hlead (norm_nonneg _))))
  let b : ℕ → ℚ_[5] := fun i => P.coeff i / P.coeff i₀
  have hb : ∀ i : ℕ, ‖b i‖ ≤ 1 := fun i => by
    by_cases hi : i < P.natDegree + 1
    · rw [show ‖b i‖ = ‖P.coeff i‖ / ‖P.coeff i₀‖ from norm_div _ _]
      exact (div_le_one (norm_pos_iff.mpr ha₀)).mpr (hmax i (Finset.mem_range.mpr hi))
    · have : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [b, this]
  choose c hc_lt hc_norm using fun i => padic_int_mod5 (b i) (hb i)
  let q : (ZMod 5)[X] := ∑ i ∈ Finset.range (P.natDegree + 1), C (c i : ZMod 5) * X ^ i
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    have hcoeff : q.coeff i₀ = (c i₀ : ZMod 5) := by
      simp [q, Finset.mem_range.mp hi₀]
    have hbi₀ : b i₀ = 1 := div_self ha₀
    have hc1 : c i₀ = 1 := by
      by_contra hne
      have h1lt := hc_norm i₀
      rw [hbi₀] at h1lt
      have hdvd : (5 : ℤ) ∣ (1 - (c i₀ : ℤ)) :=
        (PadicInt.norm_int_lt_one_iff_dvd (1 - (c i₀ : ℤ))).mp (by
          change ‖((1 - (c i₀ : ℤ) : ℤ) : ℚ_[5])‖ < 1
          simpa using h1lt)
      have := hc_lt i₀
      omega
    rw [hq0, coeff_zero, hc1] at hcoeff
    exact one_ne_zero hcoeff.symm
  · have hsum0 : ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap ℚ_[5] Kbar (b i) * x.1 ^ i = 0 := by
      have hev : ∑ i ∈ Finset.range (P.natDegree + 1),
          algebraMap ℚ_[5] Kbar (P.coeff i) * x.1 ^ i = 0 := by
        have := minpoly.aeval ℚ_[5] x.1
        rw [Polynomial.aeval_eq_sum_range] at this
        simpa [Algebra.smul_def] using this
      have : ∑ i ∈ Finset.range (P.natDegree + 1),
          algebraMap ℚ_[5] Kbar (b i) * x.1 ^ i =
          (algebraMap ℚ_[5] Kbar (P.coeff i₀))⁻¹ *
            ∑ i ∈ Finset.range (P.natDegree + 1),
              algebraMap ℚ_[5] Kbar (P.coeff i) * x.1 ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [b, div_eq_inv_mul, map_mul, map_inv₀, mul_assoc]
      rw [this, hev, mul_zero]
    have hcnorm : ‖∑ i ∈ Finset.range (P.natDegree + 1), (c i : Kbar) * x.1 ^ i‖ < 1 := by
      have heq : ∑ i ∈ Finset.range (P.natDegree + 1), (c i : Kbar) * x.1 ^ i =
          ∑ i ∈ Finset.range (P.natDegree + 1),
            (algebraMap ℚ_[5] Kbar ((c i : ℚ_[5]) - b i)) * x.1 ^ i := by
        simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib, hsum0, sub_zero, map_natCast]
      rw [heq]
      induction (Finset.range (P.natDegree + 1)) using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.sum_cons]
        refine lt_of_le_of_lt (ultra_add _ _) (max_lt ?_ ih)
        rw [norm_mul, PadicAlgCl.norm_extends, norm_sub_rev, norm_pow]
        have h1 : ‖b a - (c a : ℚ_[5])‖ < 1 := hc_norm a
        have h2 : ‖x.1‖ ^ a ≤ 1 := pow_le_one₀ (norm_nonneg _) x.2
        rcases eq_or_lt_of_le (pow_nonneg (norm_nonneg x.1) a) with h0 | hpos
        · rw [← h0, mul_zero]; norm_num
        · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 hpos) (by linarith)
    change Polynomial.aeval (resMap x) q = 0
    simp only [q, map_sum, map_mul, aeval_C, aeval_X_pow]
    have hsub : ∀ i, algebraMap (ZMod 5) ResField (c i : ZMod 5) =
        resMap ⟨(c i : Kbar), norm_nat_le_one _⟩ := fun i => by
      rw [map_natCast]; rfl
    have heq2 : ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap (ZMod 5) ResField (c i : ZMod 5) * resMap x ^ i =
        resMap ⟨∑ i ∈ Finset.range (P.natDegree + 1), (c i : Kbar) * x.1 ^ i, hcnorm.le⟩ := by
      trans ∑ i ∈ Finset.range (P.natDegree + 1),
          resMap ⟨(c i : Kbar) * x.1 ^ i, by
            change ‖(c i : Kbar) * x.1 ^ i‖ ≤ 1
            rw [norm_mul, norm_pow]
            exact mul_le_one₀ (norm_nat_le_one _) (by positivity) (pow_le_one₀ (norm_nonneg _) x.2)⟩
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsub i, ← map_pow, ← map_mul]; rfl
      · rw [← map_sum]; congr 1; ext; simp
    rw [heq2, resMap_eq_zero_iff]
    exact hcnorm

def resAutRingHom (g : AbsGal5) : ResField →+* ResField :=
  Ideal.Quotient.lift maxIdeal
    (resMap.comp
      { toFun := fun x => ⟨g x.1, by change ‖g x.1‖ ≤ 1; rw [norm_gal_eq]; exact x.2⟩
        map_one' := Subtype.ext (map_one g)
        map_mul' := fun a b => Subtype.ext (map_mul g a.1 b.1)
        map_zero' := Subtype.ext (map_zero g)
        map_add' := fun a b => Subtype.ext (map_add g a.1 b.1) })
    (fun x hx => (resMap_eq_zero_iff _).mpr (by change ‖g x.1‖ < 1; rw [norm_gal_eq]; exact hx))

def resAutHom (g : AbsGal5) : ResField →ₐ[ZMod 5] ResField :=
  { resAutRingHom g with
    commutes' := fun c => by
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
      change resAutRingHom g ((algebraMap (ZMod 5) ResField) n) = _
      rw [map_natCast, map_natCast] }

def resAut : AbsGal5 →* (ResField ≃ₐ[ZMod 5] ResField) where
  toFun g := AlgEquiv.ofAlgHom (resAutHom g) (resAutHom g⁻¹)
    (AlgHom.ext fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      change resMap ⟨g (g⁻¹ x.1), _⟩ = resMap x
      simp [g.apply_symm_apply])
    (AlgHom.ext fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      change resMap ⟨g⁻¹ (g x.1), _⟩ = resMap x
      simp [g.symm_apply_apply])
  map_one' := AlgEquiv.ext fun y => by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
  map_mul' g₁ g₂ := AlgEquiv.ext fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl

lemma resAut_ker : resAut.ker = inertiaSub := by
  ext g
  simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff]
  constructor
  · intro hg x hx
    have := hg (resMap ⟨x, hx⟩)
    exact (resMap_eq_iff ⟨g x, by change ‖g x‖ ≤ 1; rw [norm_gal_eq]; exact hx⟩ ⟨x, hx⟩).mp this
  · intro hg y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (resMap_eq_iff _ x).mpr (hg x.1 x.2)

noncomputable def resFrob : ResField ≃ₐ[ZMod 5] ResField :=
  AlgEquiv.ofBijective
    { frobenius ResField 5 with
      commutes' := fun c => by
        change (algebraMap (ZMod 5) ResField c) ^ 5 = algebraMap (ZMod 5) ResField c
        rw [← map_pow, ZMod.pow_card] }
    ⟨frobenius_inj ResField 5, fun y => by
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 5 - C y : ResField[X])
        (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp
          (by rw [natDegree_X_pow_sub_C]; norm_num)))
      refine ⟨α, ?_⟩
      simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hα
      exact hα⟩

lemma resFrob_iterate (k : ℕ) (y : ResField) : (resFrob^[k]) y = y ^ (5 ^ k) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    change (y ^ 5) ^ (5 ^ k) = y ^ (5 ^ (k + 1))
    rw [← pow_mul, ← pow_succ']

lemma res_exists_level (y : ResField) : ∃ N : ℕ+, y ^ (5 ^ (N : ℕ)) = y := by
  let F : IntermediateField (ZMod 5) ResField := IntermediateField.adjoin (ZMod 5) {y}
  have : FiniteDimensional (ZMod 5) F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have : Finite F := Module.finite_of_finite (ZMod 5)
  let : Fintype F := Fintype.ofFinite F
  let N : ℕ+ := ⟨Module.finrank (ZMod 5) F, Module.finrank_pos⟩
  have hcard : Fintype.card F = 5 ^ (N : ℕ) := by
    simpa [N, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 5) (V := F)
  let yF : F := ⟨y, IntermediateField.subset_adjoin (ZMod 5) {y} rfl⟩
  have hyF : yF ^ Fintype.card F = yF := FiniteField.pow_card yF
  rw [hcard] at hyF
  exact ⟨N, congrArg Subtype.val hyF⟩

lemma pow_five_pow_eq_of_mod {F : Type*} [Monoid F] {y : F} {N k m : ℕ}
    (hy : y ^ (5 ^ N) = y) (hmod : k ≡ m [MOD N]) :
    y ^ (5 ^ k) = y ^ (5 ^ m) := by
  have hmul : ∀ q : ℕ, y ^ (5 ^ (N * q)) = y := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hy]
  wlog hle : m ≤ k generalizing k m
  · exact (this hmod.symm (le_of_not_ge hle)).symm
  obtain ⟨q, rfl⟩ : ∃ q, k = m + N * q := by
    have hdvd : N ∣ k - m := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by omega⟩
  rw [add_comm, pow_add, pow_mul, hmul]

noncomputable def zHatToResAutFun (z : ZHat) (y : ResField) : ResField :=
  let N := (res_exists_level y).choose
  y ^ (5 ^ (z.1 N).val)

lemma zHatToResAutFun_eq (z : ZHat) (y : ResField) (N : ℕ+) (hy : y ^ (5 ^ (N : ℕ)) = y) :
    zHatToResAutFun z y = y ^ (5 ^ (z.1 N).val) := by
  set M := (res_exists_level y).choose
  have hM : y ^ (5 ^ (M : ℕ)) = y := (res_exists_level y).choose_spec
  have hmodM : (z.1 (M * N)).val ≡ (z.1 M).val [MOD (M : ℕ)] :=
    zHat_modEq z (dvd_mul_right (M : ℕ) (N : ℕ))
  have hmodN : (z.1 (M * N)).val ≡ (z.1 N).val [MOD (N : ℕ)] :=
    zHat_modEq z (dvd_mul_left (N : ℕ) (M : ℕ))
  change y ^ (5 ^ (z.1 M).val) = y ^ (5 ^ (z.1 N).val)
  rw [← pow_five_pow_eq_of_mod hM hmodM, pow_five_pow_eq_of_mod hy hmodN]

noncomputable def zHatToResAutHom (z : ZHat) : ResField →ₐ[ZMod 5] ResField where
  toFun := zHatToResAutFun z
  map_one' := by rw [zHatToResAutFun_eq z 1 1 (by simp), one_pow]
  map_mul' a b := by
    obtain ⟨Na, ha⟩ := res_exists_level a
    obtain ⟨Nb, hb⟩ := res_exists_level b
    have ha' : a ^ (5 ^ ((Na * Nb : ℕ+) : ℕ)) = a :=
      (pow_five_pow_eq_of_mod ha (Dvd.dvd.modEq_zero_nat (dvd_mul_right (Na : ℕ) (Nb : ℕ)))).trans
        (by simp)
    have hb' : b ^ (5 ^ ((Na * Nb : ℕ+) : ℕ)) = b :=
      (pow_five_pow_eq_of_mod hb (Dvd.dvd.modEq_zero_nat (dvd_mul_left (Nb : ℕ) (Na : ℕ)))).trans
        (by simp)
    rw [zHatToResAutFun_eq z a (Na * Nb) ha', zHatToResAutFun_eq z b (Na * Nb) hb',
      zHatToResAutFun_eq z (a * b) (Na * Nb) (by rw [mul_pow, ha', hb']), mul_pow]
  map_zero' := by
    rw [zHatToResAutFun_eq z 0 1 (by simp), zero_pow (by positivity)]
  map_add' a b := by
    obtain ⟨Na, ha⟩ := res_exists_level a
    obtain ⟨Nb, hb⟩ := res_exists_level b
    have ha' : a ^ (5 ^ ((Na * Nb : ℕ+) : ℕ)) = a :=
      (pow_five_pow_eq_of_mod ha (Dvd.dvd.modEq_zero_nat (dvd_mul_right (Na : ℕ) (Nb : ℕ)))).trans
        (by simp)
    have hb' : b ^ (5 ^ ((Na * Nb : ℕ+) : ℕ)) = b :=
      (pow_five_pow_eq_of_mod hb (Dvd.dvd.modEq_zero_nat (dvd_mul_left (Nb : ℕ) (Na : ℕ)))).trans
        (by simp)
    have hadd : ∀ (k : ℕ) (u v : ResField), (u + v) ^ (5 ^ k) = u ^ (5 ^ k) + v ^ (5 ^ k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => intro u v; rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]
    rw [zHatToResAutFun_eq z a (Na * Nb) ha', zHatToResAutFun_eq z b (Na * Nb) hb',
      zHatToResAutFun_eq z (a + b) (Na * Nb) (by rw [hadd, ha', hb']), hadd]
  commutes' c := by
    have hc : (algebraMap (ZMod 5) ResField c) ^ (5 ^ (1 : ℕ)) =
        algebraMap (ZMod 5) ResField c := by
      rw [pow_one, ← map_pow, ZMod.pow_card]
    rw [zHatToResAutFun_eq z _ 1 hc]
    have hv : (z.1 1).val = 0 := by have : (z.1 1).val < 1 := ZMod.val_lt (z.1 1); omega
    rw [hv, pow_zero, pow_one]

lemma zHatToResAut_add (z₁ z₂ : ZHat) (y : ResField) :
    zHatToResAutFun (z₁ + z₂) y = zHatToResAutFun z₁ (zHatToResAutFun z₂ y) := by
  obtain ⟨N, hy⟩ := res_exists_level y
  have hy2 : (y ^ (5 ^ (z₂.1 N).val)) ^ (5 ^ (N : ℕ)) = y ^ (5 ^ (z₂.1 N).val) := by
    rw [← pow_mul, mul_comm, pow_mul, hy]
  rw [zHatToResAutFun_eq (z₁ + z₂) y N hy, zHatToResAutFun_eq z₂ y N hy,
    zHatToResAutFun_eq z₁ _ N hy2, ← pow_mul, ← pow_add]
  apply pow_five_pow_eq_of_mod hy
  have : NeZero (N : ℕ) := ⟨N.2.ne'⟩
  change ((z₁.1 N + z₂.1 N).val) ≡ (z₂.1 N).val + (z₁.1 N).val [MOD (N : ℕ)]
  rw [ZMod.val_add, add_comm (z₂.1 N).val]
  exact Nat.mod_modEq _ _

noncomputable def zHatToResAut : Multiplicative ZHat →* (ResField ≃ₐ[ZMod 5] ResField) where
  toFun g := AlgEquiv.ofAlgHom (zHatToResAutHom (Multiplicative.toAdd g))
    (zHatToResAutHom (-Multiplicative.toAdd g))
    (AlgHom.ext fun y => by
      change zHatToResAutFun _ (zHatToResAutFun _ y) = y
      rw [← zHatToResAut_add, add_neg_cancel]
      obtain ⟨N, hy⟩ := res_exists_level y
      have hv : ((0 : ZHat).1 N).val = 0 := @ZMod.val_zero (N : ℕ)
      rw [zHatToResAutFun_eq 0 y N hy, hv, pow_zero, pow_one])
    (AlgHom.ext fun y => by
      change zHatToResAutFun _ (zHatToResAutFun _ y) = y
      rw [← zHatToResAut_add, neg_add_cancel]
      obtain ⟨N, hy⟩ := res_exists_level y
      have hv : ((0 : ZHat).1 N).val = 0 := @ZMod.val_zero (N : ℕ)
      rw [zHatToResAutFun_eq 0 y N hy, hv, pow_zero, pow_one])
  map_one' := AlgEquiv.ext fun y => by
    obtain ⟨N, hy⟩ := res_exists_level y
    change zHatToResAutFun 0 y = y
    have hv : ((0 : ZHat).1 N).val = 0 := @ZMod.val_zero (N : ℕ)
    rw [zHatToResAutFun_eq 0 y N hy, hv, pow_zero, pow_one]
  map_mul' g₁ g₂ := AlgEquiv.ext fun y => zHatToResAut_add _ _ y

lemma sep_X_pow_sub_X {F : Type*} [Field F] (q : ℕ) (hq : (q : F) = 0) :
    (X ^ q - X : F[X]).Separable := by
  have hderiv : derivative (X ^ q - X : F[X]) = -1 := by
    simp [derivative_X_pow, hq]
  rw [Polynomial.Separable, hderiv]
  exact IsCoprime.neg_right isCoprime_one_right

lemma card_resLevel (N : ℕ+) :
    ∃ S : Finset ResField, S.card = 5 ^ (N : ℕ) ∧
      ∀ y : ResField, y ∈ S ↔ y ^ (5 ^ (N : ℕ)) = y := by
  let q : ℕ := 5 ^ (N : ℕ)
  let P : ResField[X] := X ^ q - X
  have hq0 : (q : ResField) = 0 := by
    have hqp : (q : ResField) = (5 : ResField) ^ (N : ℕ) := Nat.cast_pow 5 (N : ℕ)
    have h50 : (5 : ResField) = 0 := by simpa using (CharP.cast_eq_zero ResField 5)
    rw [hqp, h50]; exact zero_pow N.2.ne'
  have hq2 : 2 ≤ q := le_trans (by norm_num : 2 ≤ 5) (Nat.le_self_pow N.2.ne' 5)
  have hdeg : P.natDegree = q := by
    dsimp [P]
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow q
    · rw [natDegree_neg, natDegree_X, natDegree_X_pow]; omega
  have hPne : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg; omega
  have hsep : P.Separable := sep_X_pow_sub_X q hq0
  have hsplit : P.Splits := IsAlgClosed.splits P
  refine ⟨P.roots.toFinset, ?_, fun y => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), hsplit.natDegree_eq_card_roots.symm,
      hdeg]
  · rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
    simp only [P, q, eval_sub, eval_pow, eval_X, sub_eq_zero]

lemma exists_resPrimGen (N : ℕ+) :
    ∃ ξ : ResField, ξ ≠ 0 ∧ orderOf ξ = 5 ^ (N : ℕ) - 1 ∧
      ∀ y : ResField, y ^ (5 ^ (N : ℕ)) = y ↔ y = 0 ∨ ∃ j : ℕ, y = ξ ^ j := by
  obtain ⟨S, hScard, hSmem⟩ := card_resLevel N
  have h0S : (0 : ResField) ∈ S := (hSmem 0).mpr (zero_pow (by positivity))
  let U : Subgroup ResFieldˣ :=
    { carrier := { u : ResFieldˣ | (u.1 : ResField) ^ (5 ^ (N : ℕ) - 1) = 1 }
      mul_mem' := fun {a b} ha hb => by change (a.1 * b.1) ^ _ = 1; rw [mul_pow, ha, hb, mul_one]
      one_mem' := one_pow _
      inv_mem' := fun {a} ha => by
        change ((a⁻¹ : ResFieldˣ) : ResField) ^ _ = 1
        rw [Units.val_inv_eq_inv_val, inv_pow, ha, inv_one] }
  have hUiff : ∀ u : ResFieldˣ, u ∈ U ↔ u.1 ∈ S.erase 0 := by
    intro u
    simp only [U, Subgroup.mem_mk, Finset.mem_erase, ne_eq, u.ne_zero,
      not_false_eq_true, true_and, hSmem]
    have hpos : 1 ≤ 5 ^ (N : ℕ) := Nat.one_le_pow _ _ (by norm_num)
    constructor
    · intro h
      calc u.1 ^ 5 ^ (N : ℕ) = u.1 ^ (5 ^ (N : ℕ) - 1) * u.1 := by
            rw [← pow_succ, Nat.sub_add_cancel hpos]
        _ = u.1 := by rw [h, one_mul]
    · intro h
      apply mul_right_cancel₀ u.ne_zero
      rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul, h]
  let eU : U ≃ (S.erase 0) :=
    { toFun := fun u => ⟨u.1.1, (hUiff u.1).mp u.2⟩
      invFun := fun y =>
        let hy0 : y.1 ≠ 0 := (Finset.mem_erase.mp y.2).1
        ⟨Units.mk0 y.1 hy0, (hUiff (Units.mk0 y.1 hy0)).mpr y.2⟩
      left_inv := fun u => Subtype.ext (Units.ext rfl)
      right_inv := fun y => Subtype.ext rfl }
  let : Fintype U := Fintype.ofEquiv _ eU.symm
  have hcardU : Fintype.card U = 5 ^ (N : ℕ) - 1 := by
    rw [Fintype.card_congr eU, Fintype.card_coe, Finset.card_erase_of_mem h0S, hScard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := U)
  rw [Nat.card_eq_fintype_card, hcardU] at hg
  have hord : orderOf (g.1.1 : ResField) = 5 ^ (N : ℕ) - 1 := by
    exact orderOf_units.trans ((Subgroup.orderOf_coe g).trans hg)
  refine ⟨g.1.1, g.1.ne_zero, hord, fun y => ?_⟩
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      let u : U := ⟨Units.mk0 y hy0, (hUiff (Units.mk0 y hy0)).mpr
        (Finset.mem_erase.mpr ⟨hy0, (hSmem y).mpr hy⟩)⟩
      have hgen : Subgroup.zpowers g = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by
          rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, hcardU])
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top u)
      have hord_pos : (0 : ℤ) < (orderOf g : ℤ) := by
        rw [hg]
        have : 5 ^ 1 ≤ 5 ^ (N : ℕ) := Nat.pow_le_pow_right (by norm_num) N.2
        omega
      let j : ℕ := (k % (orderOf g : ℤ)).toNat
      have hj_eq : g ^ j = u := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hord_pos.ne'),
          zpow_mod_orderOf, hk]
      have hjv : ((g ^ j : U).1.1 : ResField) = g.1.1 ^ j := by
        induction j with
        | zero => rfl
        | succ m ih => rw [pow_succ, pow_succ]; exact congrArg (· * g.1.1) ih
      exact ⟨j, (congrArg (fun v : U => (v.1.1 : ResField)) hj_eq).symm.trans hjv⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact zero_pow (by positivity)
    · have hgS : g.1.1 ^ (5 ^ (N : ℕ)) = g.1.1 :=
        (hSmem g.1.1).mp (Finset.mem_of_mem_erase ((hUiff g.1).mp g.2))
      rw [← pow_mul, mul_comm, pow_mul, hgS]

lemma five_pow_sub_one_dvd_iff {N k : ℕ} (hN : 0 < N) :
    (5 ^ N - 1) ∣ (5 ^ k - 1) ↔ N ∣ k := by
  constructor
  · intro hdvd
    have hrem : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
    have hmod_dvd : (5 ^ N - 1) ∣ (5 ^ (N * (k / N)) - 1) := by
      generalize k / N = q
      induction q with
      | zero => simp
      | succ q ih =>
        obtain ⟨t, ht⟩ := ih
        have h1 : 1 ≤ 5 ^ (N * q) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
        refine ⟨t * 5 ^ N + 1, ?_⟩
        have h3 : 1 ≤ 5 ^ (N * q) * 5 ^ N := Nat.mul_le_mul h1 h2
        rw [Nat.mul_succ, pow_add]
        zify [h1, h2, h3] at ht ⊢
        linear_combination (5 : ℤ) ^ N * ht
    have hdiff : (5 ^ N - 1) ∣ 5 ^ (N * (k / N)) * (5 ^ (k % N) - 1) := by
      have heq : 5 ^ k - 1 = (5 ^ (N * (k / N)) - 1) + 5 ^ (N * (k / N)) * (5 ^ (k % N) - 1) := by
        have h1 : 1 ≤ 5 ^ (N * (k / N)) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 1 ≤ 5 ^ (k % N) := Nat.one_le_pow _ _ (by norm_num)
        have h3 : 1 ≤ 5 ^ (N * (k / N)) * 5 ^ (k % N) := Nat.mul_le_mul h1 h2
        conv_lhs => rw [hrem, pow_add]
        zify [h1, h2, h3]; ring
      rw [heq] at hdvd
      exact (Nat.dvd_add_right hmod_dvd).mp hdvd
    have hcop : Nat.Coprime (5 ^ N - 1) (5 ^ (N * (k / N))) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]
      intro h5
      have h1 : 5 ∣ 5 ^ N := dvd_pow_self 5 hN.ne'
      have hge : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
      have : 5 ∣ 1 := by
        have := Nat.dvd_sub h1 h5
        rwa [Nat.sub_sub_self hge] at this
      omega
    have hsmall : (5 ^ N - 1) ∣ (5 ^ (k % N) - 1) := hcop.dvd_of_dvd_mul_left hdiff
    by_cases hr0 : k % N = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · have hpos : 0 < 5 ^ (k % N) - 1 := by
        have : 5 ^ 1 ≤ 5 ^ (k % N) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hlt : 5 ^ (k % N) - 1 < 5 ^ N - 1 := by
        have : 5 ^ (k % N) < 5 ^ N := Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt k hN)
        have : 1 ≤ 5 ^ (k % N) := Nat.one_le_pow _ _ (by norm_num)
        omega
      exact absurd (Nat.le_of_dvd hpos hsmall) (not_le_of_gt hlt)
  · rintro ⟨q, rfl⟩
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨t, ht⟩ := ih
      have h1 : 1 ≤ 5 ^ (N * q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
      refine ⟨t * 5 ^ N + 1, ?_⟩
      have h3 : 1 ≤ 5 ^ (N * q) * 5 ^ N := Nat.mul_le_mul h1 h2
      rw [Nat.mul_succ, pow_add]
      zify [h1, h2, h3] at ht ⊢
      linear_combination (5 : ℤ) ^ N * ht

lemma resPrimGen_pow_eq_iff {N : ℕ+} {ξ : ResField}
    (hord : orderOf ξ = 5 ^ (N : ℕ) - 1) {j k : ℕ} :
    ξ ^ (5 ^ j) = ξ ^ (5 ^ k) ↔ j ≡ k [MOD (N : ℕ)] := by
  have hξ0 : ξ ≠ 0 := by
    intro h0; rw [h0, orderOf_zero] at hord
    have : 5 ^ 1 ≤ 5 ^ (N : ℕ) := Nat.pow_le_pow_right (by norm_num) N.2
    omega
  wlog hle : k ≤ j generalizing j k
  · rw [eq_comm, Nat.ModEq.comm]; exact this (le_of_not_ge hle)
  have hsplit : 5 ^ j = 5 ^ k + 5 ^ k * (5 ^ (j - k) - 1) := by
    have h1 : 1 ≤ 5 ^ (j - k) := Nat.one_le_pow _ _ (by norm_num)
    have : 5 ^ j = 5 ^ k * 5 ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [this, mul_tsub, mul_one, add_tsub_cancel_of_le (le_mul_of_one_le_right (by positivity) h1)]
  constructor
  · intro heq
    have hpow1 : ξ ^ (5 ^ k * (5 ^ (j - k) - 1)) = 1 :=
      mul_left_cancel₀ (pow_ne_zero (5 ^ k) hξ0) (by rw [← pow_add, ← hsplit, heq, mul_one])
    have hdvd : (5 ^ (N : ℕ) - 1) ∣ 5 ^ k * (5 ^ (j - k) - 1) := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow1
    have hcop : Nat.Coprime (5 ^ (N : ℕ) - 1) (5 ^ k) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]
      intro h5
      have h1 : 5 ∣ 5 ^ (N : ℕ) := dvd_pow_self 5 N.2.ne'
      have : 5 ∣ 1 := by
        simpa [Nat.sub_sub_self (Nat.one_le_pow (N : ℕ) 5 (by norm_num))] using Nat.dvd_sub h1 h5
      omega
    have hdN : (N : ℕ) ∣ j - k :=
      (five_pow_sub_one_dvd_iff N.2).mp (hcop.dvd_of_dvd_mul_left hdvd)
    exact ((Nat.modEq_iff_dvd' hle).mpr hdN).symm
  · intro hmod
    have hξN : ξ ^ (5 ^ (N : ℕ)) = ξ := by
      have h1 : ξ ^ (5 ^ (N : ℕ) - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
      calc ξ ^ (5 ^ (N : ℕ)) = ξ ^ (5 ^ (N : ℕ) - 1) * ξ := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))]
        _ = ξ := by rw [h1, one_mul]
    exact pow_five_pow_eq_of_mod hξN hmod

lemma resAut_exists_unique_exp (τ : ResField ≃ₐ[ZMod 5] ResField) (N : ℕ+) :
    ∃! a : ZMod N, ∀ y : ResField, y ^ (5 ^ (N : ℕ)) = y → τ y = y ^ (5 ^ a.val) := by
  obtain ⟨ξ, hξ0, hord, hgen⟩ := exists_resPrimGen N
  have hξN : ξ ^ (5 ^ (N : ℕ)) = ξ := (hgen ξ).mpr (Or.inr ⟨1, (pow_one ξ).symm⟩)
  let F : IntermediateField (ZMod 5) ResField := IntermediateField.adjoin (ZMod 5) {ξ}
  have haddN : ∀ a b : ResField,
      (a + b) ^ (5 ^ (N : ℕ)) = a ^ (5 ^ (N : ℕ)) + b ^ (5 ^ (N : ℕ)) := by
    have hstep : ∀ (k : ℕ) (a b : ResField), (a + b) ^ (5 ^ k) = a ^ (5 ^ k) + b ^ (5 ^ k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => intro a b; rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]
    exact hstep (N : ℕ)
  let G : IntermediateField (ZMod 5) ResField :=
    { carrier := { y : ResField | y ^ (5 ^ (N : ℕ)) = y }
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ _ = _; rw [mul_pow, ha, hb]
      one_mem' := one_pow _
      add_mem' := fun {a b} ha hb => by change (a + b) ^ _ = _; rw [haddN, ha, hb]
      zero_mem' := zero_pow (by positivity)
      inv_mem' := fun {a} ha => by change a⁻¹ ^ _ = a⁻¹; rw [inv_pow, ha]
      algebraMap_mem' := fun c => by
        change (algebraMap (ZMod 5) ResField c) ^ (5 ^ (N : ℕ)) = _
        rw [← map_pow]
        have h1 : c ^ (5 ^ 1) = c := by rw [pow_one, ZMod.pow_card]
        have hm1 : (N : ℕ) ≡ 0 [MOD 1] := Nat.modEq_zero_iff_dvd.mpr (one_dvd _)
        rw [pow_five_pow_eq_of_mod h1 hm1, pow_zero, pow_one] }
  have hFG : F ≤ G := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hξN)
  have hF_mem : ∀ y : ResField, y ∈ F → y ^ (5 ^ (N : ℕ)) = y := fun y hy => hFG hy
  have hF_iff : ∀ y : ResField, y ∈ F ↔ y ^ (5 ^ (N : ℕ)) = y := by
    refine fun y => ⟨hF_mem y, fun hy => ?_⟩
    rcases (hgen y).mp hy with rfl | ⟨j, rfl⟩
    · exact F.zero_mem
    · exact pow_mem (IntermediateField.subset_adjoin (ZMod 5) {ξ} rfl) j
  have : FiniteDimensional (ZMod 5) F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ξ).isIntegral
  have : Finite F := Module.finite_of_finite (ZMod 5)
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨S, hScard, hSmem⟩ := card_resLevel N
  have hcardF : Fintype.card F = 5 ^ (N : ℕ) := by
    let e : F ≃ S :=
      { toFun := fun x => ⟨x.1, (hSmem x.1).mpr ((hF_iff x.1).mp x.2)⟩
        invFun := fun x => ⟨x.1, (hF_iff x.1).mpr ((hSmem x.1).mp x.2)⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, hScard]
  have hfinrank : Module.finrank (ZMod 5) F = (N : ℕ) := by
    have h1 : 5 ^ Module.finrank (ZMod 5) F = 5 ^ (N : ℕ) := by
      rw [← hcardF]; simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 5) (V := F)).symm
    exact Nat.pow_right_injective (by norm_num : 1 < 5) h1
  let mp : (ZMod 5)[X] := minpoly (ZMod 5) ξ
  have hdeg_mp : mp.natDegree = (N : ℕ) := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic ξ).isIntegral]
    exact hfinrank
  have hmp_ne : (mp.map (algebraMap (ZMod 5) ResField)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic ξ).isIntegral)
  have : NeZero (N : ℕ) := ⟨N.2.ne'⟩
  let fpow : ZMod N → ResField := fun a => ξ ^ (5 ^ a.val)
  have hfpow_inj : Function.Injective fpow := fun a b hab => by
    have hmod := (resPrimGen_pow_eq_iff hord).mp hab
    apply ZMod.val_injective
    rwa [Nat.ModEq, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hmod
  have hfpow_root : ∀ a : ZMod N, fpow a ∈ (mp.map (algebraMap (ZMod 5) ResField)).roots.toFinset := by
    intro a
    rw [Multiset.mem_toFinset, mem_roots hmp_ne, IsRoot.def, eval_map]
    have := aeval_algHom_apply (zHatToResAutHom (a.val • zHatOne)) ξ mp
    rw [minpoly.aeval, map_zero] at this
    have heq : zHatToResAutHom (a.val • zHatOne) ξ = fpow a := by
      change zHatToResAutFun (a.val • zHatOne) ξ = ξ ^ (5 ^ a.val)
      rw [zHatToResAutFun_eq _ ξ N hξN]
      have haN : (a.val • zHatOne).1 N = a := by change a.val • (1 : ZMod N) = a; simp
      rw [haN]
    rw [← heq]; exact this
  have himg_eq : Finset.image fpow Finset.univ =
      (mp.map (algebraMap (ZMod 5) ResField)).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact hfpow_root a
    · rw [Finset.card_image_of_injective _ hfpow_inj, Finset.card_univ, ZMod.card]
      calc (mp.map (algebraMap (ZMod 5) ResField)).roots.toFinset.card
          ≤ (mp.map (algebraMap (ZMod 5) ResField)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (mp.map (algebraMap (ZMod 5) ResField)).natDegree := card_roots' _
        _ = mp.natDegree := natDegree_map _
        _ = (N : ℕ) := hdeg_mp
  have hτ_root : τ ξ ∈ (mp.map (algebraMap (ZMod 5) ResField)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hmp_ne, IsRoot.def, eval_map, ← aeval_def]
    exact (aeval_algHom_apply τ.toAlgHom ξ mp).trans (by rw [minpoly.aeval, map_zero])
  rw [← himg_eq, Finset.mem_image] at hτ_root
  obtain ⟨a, _, ha⟩ := hτ_root
  refine ⟨a, ?_, fun b hb => hfpow_inj ((hb ξ hξN).symm.trans ha.symm)⟩
  intro y hy
  rcases (hgen y).mp hy with rfl | ⟨j, rfl⟩
  · rw [map_zero, zero_pow (by positivity)]
  · rw [map_pow, ← ha, ← pow_mul, mul_comm, pow_mul]

noncomputable def frobIso : Multiplicative ZHat ≃* (ResField ≃ₐ[ZMod 5] ResField) :=
  MulEquiv.ofBijective zHatToResAut
    ⟨fun g₁ g₂ h => by
      apply Multiplicative.toAdd.injective; apply Subtype.ext; funext N
      have : NeZero (N : ℕ) := ⟨N.2.ne'⟩
      obtain ⟨ξ, _, hord, hgen⟩ := exists_resPrimGen N
      have hξN : ξ ^ (5 ^ (N : ℕ)) = ξ := (hgen ξ).mpr (Or.inr ⟨1, (pow_one ξ).symm⟩)
      have hev : zHatToResAutFun (Multiplicative.toAdd g₁) ξ =
          zHatToResAutFun (Multiplicative.toAdd g₂) ξ := AlgEquiv.congr_fun h ξ
      rw [zHatToResAutFun_eq _ ξ N hξN, zHatToResAutFun_eq _ ξ N hξN] at hev
      have hmod := (resPrimGen_pow_eq_iff hord).mp hev
      apply ZMod.val_injective
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod,
     fun τ => by
      let a : ∀ N : ℕ+, ZMod N := fun N => (resAut_exists_unique_exp τ N).choose
      have ha : ∀ (N : ℕ+) (y : ResField), y ^ (5 ^ (N : ℕ)) = y → τ y = y ^ (5 ^ (a N).val) :=
        fun N => (resAut_exists_unique_exp τ N).choose_spec.1
      have hcompat : ∀ (M N : ℕ+) (h : (M : ℕ) ∣ (N : ℕ)),
          ZMod.castHom h (ZMod M) (a N) = a M := by
        intro M N hMN
        apply (resAut_exists_unique_exp τ M).choose_spec.2
        intro y hy
        have hyN : y ^ (5 ^ (N : ℕ)) = y :=
          by simpa using pow_five_pow_eq_of_mod hy (Dvd.dvd.modEq_zero_nat hMN)
        rw [ha N y hyN]
        apply pow_five_pow_eq_of_mod hy
        have : NeZero (M : ℕ) := ⟨M.2.ne'⟩
        have : NeZero (N : ℕ) := ⟨N.2.ne'⟩
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val (a N),
          ← ZMod.castHom_apply (h := hMN) (a N), ZMod.natCast_zmod_val]
      let z : ZHat := ⟨a, hcompat⟩
      refine ⟨Multiplicative.ofAdd z, AlgEquiv.ext fun y => ?_⟩
      obtain ⟨N, hy⟩ := res_exists_level y
      exact (zHatToResAutFun_eq z y N hy).trans (ha N y hy).symm⟩

lemma frobIso_one (y : ResField) : frobIso (Multiplicative.ofAdd zHatOne) y = y ^ 5 := by
  obtain ⟨N, hy⟩ := res_exists_level y
  change zHatToResAutFun zHatOne y = y ^ 5
  rw [zHatToResAutFun_eq zHatOne y N hy]
  by_cases h1 : (N : ℕ) = 1
  · have hN1 : N = 1 := Subtype.ext h1
    subst hN1
    have hv : (zHatOne.1 1).val = 0 := by have : (zHatOne.1 1).val < 1 := ZMod.val_lt (zHatOne.1 1); omega
    rw [hv, pow_zero, pow_one]
    exact (by simpa using hy : y ^ 5 = y).symm
  · have : Fact (1 < (N : ℕ)) := ⟨lt_of_le_of_ne N.2 (Ne.symm h1)⟩
    change y ^ (5 ^ (1 : ZMod N).val) = y ^ 5
    rw [ZMod.val_one, pow_one]

def teichSet (N : ℕ+) : Set Kbar := { ζ : Kbar | ζ ^ (5 ^ (N : ℕ)) = ζ }

lemma teich_norm_le_one {N : ℕ+} {ζ : Kbar} (hζ : ζ ∈ teichSet N) : ‖ζ‖ ≤ 1 := by
  by_cases h0 : ζ = 0
  · simp [h0]
  · have hpow : ‖ζ‖ ^ (5 ^ (N : ℕ)) = ‖ζ‖ := by rw [← norm_pow]; exact congrArg norm hζ
    have hgt : 1 < 5 ^ (N : ℕ) := Nat.one_lt_pow N.2.ne' (by norm_num)
    by_contra h
    push Not at h
    linarith [pow_lt_pow_right₀ h hgt]

noncomputable def teichFinset (N : ℕ+) : Finset Kbar :=
  (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]).roots.toFinset

lemma mem_teichFinset (N : ℕ+) (ζ : Kbar) : ζ ∈ teichFinset N ↔ ζ ∈ teichSet N := by
  have hne : (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]) ≠ 0 := by
    intro h0
    have hdeg : (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]).natDegree = 5 ^ (N : ℕ) := by
      have : 1 < 5 ^ (N : ℕ) := Nat.one_lt_pow N.2.ne' (by norm_num)
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow _
      · rw [natDegree_neg, natDegree_X, natDegree_X_pow]; exact this
    rw [h0, natDegree_zero] at hdeg
    exact (by positivity : 0 < 5 ^ (N : ℕ)).ne hdeg
  simp [teichFinset, teichSet, mem_roots hne, sub_eq_zero]

lemma card_teichFinset (N : ℕ+) : (teichFinset N).card = 5 ^ (N : ℕ) := by
  let q := 5 ^ (N : ℕ)
  let P : Kbar[X] := X ^ q - X
  have hgt : 1 < q := Nat.one_lt_pow N.2.ne' (by norm_num)
  have hdeg : P.natDegree = q := by
    dsimp [P]
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow q
    · rw [natDegree_neg, natDegree_X, natDegree_X_pow]; exact hgt
  have hsep : P.Separable := by
    rw [Polynomial.Separable]
    by_contra hns
    let g := EuclideanDomain.gcd P (derivative P)
    have hgd1 : g ∣ P := EuclideanDomain.gcd_dvd_left P (derivative P)
    have hgd2 : g ∣ derivative P := EuclideanDomain.gcd_dvd_right P (derivative P)
    have hgnu : ¬ IsUnit g := fun hu =>
      hns (isCoprime_of_dvd _ _ (fun ⟨h1, _⟩ => by rw [h1, natDegree_zero] at hdeg; omega)
        fun z hzn _ hz1 hz2 => hzn (isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd hz1 hz2) hu))
    have hgdeg : g.degree ≠ 0 := fun hd0 =>
      hgnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g hgdeg
    have hr1 : P.eval r = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hgd1 hr
    have hr2 : (derivative P).eval r = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hgd2 hr
    simp only [P, eval_sub, eval_pow, eval_X, sub_eq_zero] at hr1
    have hdp : (derivative P).eval r = (q : Kbar) * r ^ (q - 1) - 1 := by
      simp [P, derivative_X_pow]
    rw [hdp, sub_eq_zero] at hr2
    by_cases hr0 : r = 0
    · rw [hr0, zero_pow (by omega), mul_zero] at hr2; exact zero_ne_one hr2
    · have hrq1 : r ^ (q - 1) = 1 :=
        mul_right_cancel₀ hr0 (by rw [← pow_succ, Nat.sub_add_cancel hgt.le, hr1, one_mul])
      rw [hrq1, mul_one] at hr2
      have hqnorm : ‖(q : Kbar)‖ < 1 := by
        have hqc : (q : Kbar) = (5 : Kbar) ^ (N : ℕ) := Nat.cast_pow 5 (N : ℕ); rw [hqc, norm_pow, norm_five]
        exact pow_lt_one₀ (by norm_num) (by norm_num) N.2.ne'
      rw [hr2, norm_one] at hqnorm; linarith
  change P.roots.toFinset.card = q
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm, hdeg]

lemma teich_dist_eq_one {N : ℕ+} {ζ₁ ζ₂ : Kbar}
    (h₁ : ζ₁ ∈ teichSet N) (h₂ : ζ₂ ∈ teichSet N) (hne : ζ₁ ≠ ζ₂) :
    ‖ζ₁ - ζ₂‖ = 1 := by
  let q := 5 ^ (N : ℕ)
  let P : Kbar[X] := X ^ q - X
  have hgt : 1 < q := Nat.one_lt_pow N.2.ne' (by norm_num)
  have hmon : P.Monic := by
    dsimp [P]; rw [sub_eq_add_neg]
    refine Monic.add_of_left (monic_X_pow q) ?_
    rw [degree_neg, degree_X, degree_X_pow]
    exact_mod_cast hgt
  have hfac : P = ∏ ζ ∈ teichFinset N, (X - C ζ) := by
    have hcard := card_teichFinset N
    have hnodup : P.roots.Nodup := by
      have h1 : P.roots.toFinset.card = P.roots.card := by
        change P.roots.toFinset.card = q at hcard; rw [hcard, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
        dsimp [P]; rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg, natDegree_X, natDegree_X_pow]; exact hgt), natDegree_X_pow]
      exact Multiset.dedup_eq_self.mp (Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) h1.ge)
    have hsp := (IsAlgClosed.splits P).eq_prod_roots_of_monic hmon
    conv_lhs => rw [hsp]
    change (P.roots.map fun a => X - C a).prod = ((teichFinset N).val.map fun a => X - C a).prod
    simp only [teichFinset, P, q, Multiset.toFinset_val, hnodup.dedup]
  have h1F : ζ₁ ∈ teichFinset N := (mem_teichFinset N ζ₁).mpr h₁
  have h2F : ζ₂ ∈ (teichFinset N).erase ζ₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, (mem_teichFinset N ζ₂).mpr h₂⟩
  have hPsplit : P = (X - C ζ₁) * ∏ ζ ∈ (teichFinset N).erase ζ₁, (X - C ζ) := by
    conv_lhs => rw [hfac, ← Finset.mul_prod_erase _ _ h1F]
  have hderiv_ev : (derivative P).eval ζ₁ = ∏ ζ ∈ (teichFinset N).erase ζ₁, (ζ₁ - ζ) := by
    conv_lhs => rw [hPsplit]
    simp [derivative_mul, eval_prod]
  have hderiv_norm : ‖(derivative P).eval ζ₁‖ = 1 := by
    have hdp : (derivative P).eval ζ₁ = -1 + (q : Kbar) * ζ₁ ^ (q - 1) := by
      simp [P, derivative_X_pow]; ring
    rw [hdp, ultra_eq_of_lt]
    · simp
    · rw [norm_neg, norm_one, norm_mul, norm_pow]
      have hq : ‖(q : Kbar)‖ < 1 := by
        have hqc : (q : Kbar) = (5 : Kbar) ^ (N : ℕ) := Nat.cast_pow 5 (N : ℕ); rw [hqc, norm_pow, norm_five]
        exact pow_lt_one₀ (by norm_num) (by norm_num) N.2.ne'
      have hz : ‖ζ₁‖ ^ (q - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (teich_norm_le_one h₁)
      rcases eq_or_lt_of_le (pow_nonneg (norm_nonneg ζ₁) (q - 1)) with h0 | hpos
      · rw [← h0, mul_zero]; norm_num
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hq hpos) (by linarith)
  have hle : ∀ ζ ∈ (teichFinset N).erase ζ₁, ‖ζ₁ - ζ‖ ≤ 1 := fun ζ hζ =>
    le_trans (ultra_sub _ _) (max_le (teich_norm_le_one h₁)
      (teich_norm_le_one ((mem_teichFinset N ζ).mp (Finset.mem_of_mem_erase hζ))))
  apply le_antisymm (hle ζ₂ h2F)
  by_contra hlt
  push Not at hlt
  have hprod_lt : ∏ ζ ∈ (teichFinset N).erase ζ₁, ‖ζ₁ - ζ‖ < 1 := by
    rw [← Finset.mul_prod_erase _ _ h2F]
    have hrest : ∏ ζ ∈ ((teichFinset N).erase ζ₁).erase ζ₂, ‖ζ₁ - ζ‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun ζ hζ => hle ζ (Finset.mem_of_mem_erase hζ))
    have hpnn : 0 ≤ ∏ ζ ∈ ((teichFinset N).erase ζ₁).erase ζ₂, ‖ζ₁ - ζ‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    rcases eq_or_lt_of_le hpnn with h0 | hpos
    · rw [← h0, mul_zero]; norm_num
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hpos) (by linarith)
  rw [hderiv_ev, norm_prod] at hderiv_norm
  linarith

lemma teich_res_bijective (N : ℕ+) :
    ∃ (S : Finset ResField) (e : teichFinset N ≃ S),
      (∀ y : ResField, y ∈ S ↔ y ^ (5 ^ (N : ℕ)) = y) ∧
      ∀ ζ : teichFinset N, (e ζ).1 = resMap ⟨ζ.1, teich_norm_le_one ((mem_teichFinset N ζ.1).mp ζ.2)⟩ := by
  obtain ⟨S, hScard, hSmem⟩ := card_resLevel N
  let f : teichFinset N → S := fun ζ =>
    ⟨resMap ⟨ζ.1, teich_norm_le_one ((mem_teichFinset N ζ.1).mp ζ.2)⟩,
      (hSmem _).mpr (by
        rw [← map_pow]
        congr 1; ext
        exact (mem_teichFinset N ζ.1).mp ζ.2)⟩
  have hfinj : Function.Injective f := fun a b hab => by
    by_contra hne
    have h1 := (resMap_eq_iff _ _).mp (congrArg Subtype.val hab)
    have h2 := teich_dist_eq_one ((mem_teichFinset N a.1).mp a.2)
      ((mem_teichFinset N b.1).mp b.2) (fun h => hne (Subtype.ext h))
    exact (lt_irrefl (1 : ℝ)) (h2 ▸ h1)
  have hcard_eq : Fintype.card (teichFinset N) = Fintype.card S := by
    rw [Fintype.card_coe, Fintype.card_coe, card_teichFinset, hScard]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
  exact ⟨S, Equiv.ofBijective f hbij, hSmem, fun _ => rfl⟩

noncomputable def unramField (N : ℕ+) : IntermediateField ℚ_[5] Kbar :=
  IntermediateField.adjoin ℚ_[5] (teichSet N)

lemma unramField_le {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)) : unramField M ≤ unramField N :=
  IntermediateField.adjoin_le_iff.mpr fun ζ hζ =>
    IntermediateField.subset_adjoin ℚ_[5] (teichSet N)
      ((pow_five_pow_eq_of_mod hζ (Dvd.dvd.modEq_zero_nat h)).trans (by simp))

lemma exists_teichPrimGen (N : ℕ+) :
    ∃ (ζ : Kbar) (hζ : ζ ∈ teichSet N),
      orderOf (resMap ⟨ζ, teich_norm_le_one hζ⟩) = 5 ^ (N : ℕ) - 1 ∧
      unramField N = IntermediateField.adjoin ℚ_[5] {ζ} ∧
      ∀ η ∈ teichSet N, η = 0 ∨ ∃ j : ℕ, η = ζ ^ j := by
  obtain ⟨ξ, _, hord, hgen⟩ := exists_resPrimGen N
  obtain ⟨S, e, hSmem, he⟩ := teich_res_bijective N
  have hξS : ξ ∈ S := (hSmem ξ).mpr ((hgen ξ).mpr (Or.inr ⟨1, (pow_one ξ).symm⟩))
  let ζs := e.symm ⟨ξ, hξS⟩
  have hζ : ζs.1 ∈ teichSet N := (mem_teichFinset N ζs.1).mp ζs.2
  have hres : resMap ⟨ζs.1, teich_norm_le_one hζ⟩ = ξ := by
    have := he ζs; rw [e.apply_symm_apply] at this; exact this.symm
  have hpow : ∀ η ∈ teichSet N, η = 0 ∨ ∃ j : ℕ, η = ζs.1 ^ j := by
    intro η hη
    have hηres : (resMap ⟨η, teich_norm_le_one hη⟩) ^ (5 ^ (N : ℕ)) =
        resMap ⟨η, teich_norm_le_one hη⟩ := by
      rw [← map_pow]; congr 1; exact Subtype.ext hη
    rcases (hgen _).mp hηres with h0 | ⟨j, hj⟩
    · left
      by_contra hne
      have h0t : (0 : Kbar) ∈ teichSet N := zero_pow (pow_ne_zero (N : ℕ) (by norm_num))
      have hd1 : ‖η‖ = 1 := by simpa only [sub_zero] using teich_dist_eq_one hη h0t hne
      have hlt1 : ‖η‖ < 1 := (resMap_eq_zero_iff ⟨η, teich_norm_le_one hη⟩).mp h0
      linarith
    · right; refine ⟨j, ?_⟩
      have hζj : ζs.1 ^ j ∈ teichSet N := by
        change (ζs.1 ^ j) ^ (5 ^ (N : ℕ)) = ζs.1 ^ j
        rw [← pow_mul, mul_comm, pow_mul]; exact congrArg (· ^ j) hζ
      have heq_res : resMap ⟨η, teich_norm_le_one hη⟩ = resMap ⟨ζs.1 ^ j, teich_norm_le_one hζj⟩ := by
        have hpow_rm : resMap ⟨ζs.1, teich_norm_le_one hζ⟩ ^ j = resMap ⟨ζs.1 ^ j, teich_norm_le_one hζj⟩ := by
          rw [← map_pow]; congr 1
        rw [hj, ← hres, hpow_rm]
      by_contra hne
      have hd1 : ‖η - ζs.1 ^ j‖ = 1 := teich_dist_eq_one hη hζj hne
      have hlt1 : ‖η - ζs.1 ^ j‖ < 1 :=
        (resMap_eq_iff ⟨η, teich_norm_le_one hη⟩ ⟨ζs.1 ^ j, teich_norm_le_one hζj⟩).mp heq_res
      linarith
  refine ⟨ζs.1, hζ, by rwa [hres], le_antisymm ?_ ?_, hpow⟩
  · rw [unramField, IntermediateField.adjoin_le_iff]
    intro η hη
    rcases hpow η hη with rfl | ⟨j, rfl⟩
    · exact (IntermediateField.adjoin ℚ_[5] {ζs.1}).zero_mem
    · exact pow_mem
        (IntermediateField.subset_adjoin ℚ_[5] {ζs.1} rfl) j
  · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin ℚ_[5] (teichSet N) hζ))

instance instFDUnram (N : ℕ+) : FiniteDimensional ℚ_[5] (unramField N) := by
  obtain ⟨ζ, _, _, heq, _⟩ := exists_teichPrimGen N
  rw [heq]
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral

instance instNormalUnram (N : ℕ+) : Normal ℚ_[5] (unramField N) := by
  let P : ℚ_[5][X] := X ^ (5 ^ (N : ℕ)) - X
  have hsp : IsSplittingField ℚ_[5] (unramField N) P := by
    refine ⟨?_, ?_⟩
    · have hmap : P.map (algebraMap ℚ_[5] Kbar) =
          ∏ ζ ∈ teichFinset N, (X - C ζ) := by
        have hP : P.map (algebraMap ℚ_[5] Kbar) = X ^ (5 ^ (N : ℕ)) - X := by simp [P]
        rw [hP]
        have hgt : 1 < 5 ^ (N : ℕ) := Nat.one_lt_pow N.2.ne' (by norm_num)
        have hdeg : (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]).natDegree = 5 ^ (N : ℕ) := by
          rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
          · exact natDegree_X_pow _
          · rw [natDegree_neg, natDegree_X, natDegree_X_pow]; exact hgt
        have hmon : (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]).Monic := by
          rw [sub_eq_add_neg]; refine Monic.add_of_left (monic_X_pow _) ?_
          rw [degree_neg, degree_X, degree_X_pow]; exact_mod_cast hgt
        have hnodup : (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]).roots.Nodup := by
          have hc : (teichFinset N).card = (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]).roots.card := by
            rw [card_teichFinset, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hdeg]
          exact Multiset.dedup_eq_self.mp (Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) hc.ge)
        conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic hmon]
        change _ = ((teichFinset N).val.map fun a => X - C a).prod
        simp [teichFinset, hnodup.dedup]
      let fL : teichFinset N → unramField N := fun ζ =>
        ⟨ζ.1, IntermediateField.subset_adjoin ℚ_[5] (teichSet N)
          ((mem_teichFinset N ζ.1).mp ζ.2)⟩
      have hmapL : P.map (algebraMap ℚ_[5] (unramField N)) =
          ∏ ζ : teichFinset N, (X - C (fL ζ)) := by
        apply Polynomial.map_injective (algebraMap (unramField N) Kbar)
          (algebraMap (unramField N) Kbar).injective
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hmap, Polynomial.map_prod,
          ← Finset.prod_attach (teichFinset N)]
        exact Finset.prod_congr rfl fun ζ _ => by simp [fL]
      rw [hmapL]
      exact Splits.prod fun _ _ => Splits.X_sub_C _
    · rw [eq_top_iff]
      intro x _
      have hset : P.rootSet (unramField N) =
          { y : unramField N | y.1 ∈ teichSet N } := by
        ext y
        have hPne : P ≠ 0 := by
          intro h0
          have := congrArg (eval 2) h0
          simp only [P, eval_sub, eval_pow, eval_X, eval_zero] at this
          have h2 : (2 : ℚ_[5]) ^ (5 ^ (N : ℕ)) = 2 := sub_eq_zero.mp this
          have hnat : (2 : ℕ) ^ (5 ^ (N : ℕ)) = 2 := by exact_mod_cast h2
          have : 2 ^ 2 ≤ 2 ^ (5 ^ (N : ℕ)) :=
            Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num : 2 ≤ 5) (Nat.le_self_pow N.2.ne' 5))
          omega
        simp only [mem_rootSet_of_ne hPne, aeval_def, P, eval₂_sub, eval₂_X_pow, eval₂_X,
          sub_eq_zero, teichSet]
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      have halg : Algebra.adjoin ℚ_[5] (P.rootSet (unramField N)) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        have hz : z.1 ∈ Algebra.adjoin ℚ_[5] (teichSet N) := by
          let A : Subalgebra ℚ_[5] Kbar := Algebra.adjoin ℚ_[5] (teichSet N)
          have hinv : ∀ a : Kbar, a ∈ A → a⁻¹ ∈ A := fun a ha => by
            by_cases ha0 : a = 0
            · rw [ha0, inv_zero]; exact A.zero_mem
            · let q := minpoly ℚ_[5] a
              have hqirr : Irreducible q :=
                minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
              have hq0 : q.coeff 0 ≠ 0 := fun hc0 => by
                obtain ⟨u, hu'⟩ : X ∣ q := Polynomial.X_dvd_iff.mpr hc0
                rcases hqirr.isUnit_or_isUnit hu' with hu | hu
                · exact not_isUnit_X hu
                · have hev : Polynomial.aeval a q = 0 := minpoly.aeval ℚ_[5] a
                  rw [hu', map_mul, aeval_X] at hev
                  rcases mul_eq_zero.mp hev with h1 | h2
                  · exact ha0 h1
                  · obtain ⟨v, rfl⟩ := hu
                    have hvu := congrArg (Polynomial.aeval a) v.val_inv
                    rw [map_mul, map_one, h2, zero_mul] at hvu
                    exact zero_ne_one hvu
              let r : Kbar := ∑ i ∈ Finset.range q.natDegree,
                algebraMap ℚ_[5] Kbar (q.coeff (i + 1)) * a ^ i
              have hrA : r ∈ A := A.sum_mem fun i _ =>
                A.mul_mem (A.algebraMap_mem _) (A.pow_mem ha i)
              have har : a * r = -algebraMap ℚ_[5] Kbar (q.coeff 0) := by
                have hev := minpoly.aeval ℚ_[5] a
                rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hev
                simp only [Algebra.smul_def, pow_zero, mul_one] at hev
                have hmul : a * r = ∑ i ∈ Finset.range q.natDegree,
                    algebraMap ℚ_[5] Kbar (q.coeff (i + 1)) * a ^ (i + 1) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
                rw [hmul]; exact eq_neg_of_add_eq_zero_left hev
              have hc_ne : algebraMap ℚ_[5] Kbar (q.coeff 0) ≠ 0 :=
                by simpa using (RingHom.injective (algebraMap ℚ_[5] Kbar)).ne hq0
              have hinv_eq : a⁻¹ = algebraMap ℚ_[5] Kbar (-(q.coeff 0)⁻¹) * r := by
                apply mul_left_cancel₀ ha0
                rw [mul_inv_cancel₀ ha0, ← mul_assoc, mul_comm a, mul_assoc, har,
                  map_neg, map_inv₀]
                have : -(algebraMap ℚ_[5] Kbar (q.coeff 0))⁻¹ *
                    -algebraMap ℚ_[5] Kbar (q.coeff 0) = 1 := by
                  rw [neg_mul_neg, inv_mul_cancel₀ hc_ne]
                exact this.symm
              rw [hinv_eq]; exact A.mul_mem (A.algebraMap_mem _) hrA
          let AF : IntermediateField ℚ_[5] Kbar :=
            { A with inv_mem' := fun {a} ha => hinv a ha }
          have hleAF : unramField N ≤ AF :=
            IntermediateField.adjoin_le_iff.mpr fun t ht => Algebra.subset_adjoin ht
          exact hleAF z.2
        have hle : Algebra.adjoin ℚ_[5] (teichSet N) ≤
            (Algebra.adjoin ℚ_[5] (P.rootSet (unramField N))).map (unramField N).val :=
          Algebra.adjoin_le fun t ht => by
            let tL : unramField N := ⟨t, IntermediateField.subset_adjoin ℚ_[5] (teichSet N) ht⟩
            exact ⟨tL, Algebra.subset_adjoin (by rw [hset]; exact ht), rfl⟩
        obtain ⟨w, hw, hwz⟩ := hle hz
        have : w = z := Subtype.ext hwz
        rwa [← this]
      rw [halg]; trivial
  have : IsSplittingField ℚ_[5] (unramField N) P := hsp
  exact Normal.of_isSplittingField P

lemma unram_gal_frob (N : ℕ+) (a : ZMod N) :
    ∃! σ : unramField N ≃ₐ[ℚ_[5]] unramField N,
      ∀ ζ : unramField N, ζ.1 ∈ teichSet N → (σ ζ).1 = ζ.1 ^ (5 ^ a.val) := by
  have : NeZero (N : ℕ) := ⟨N.2.ne'⟩
  obtain ⟨ζ, hζ, hord, hgen, hpow⟩ := exists_teichPrimGen N
  let ξ : ResField := resMap ⟨ζ, teich_norm_le_one hζ⟩
  let mp : ℚ_[5][X] := minpoly ℚ_[5] ζ
  have hmp_mon : mp.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hmp_dvd : mp.map (algebraMap ℚ_[5] Kbar) ∣ (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]) := by
    have : mp ∣ (X ^ (5 ^ (N : ℕ)) - X : ℚ_[5][X]) :=
      minpoly.dvd ℚ_[5] ζ (by simp [aeval_def, show ζ ^ (5 ^ (N : ℕ)) = ζ from hζ])
    simpa using Polynomial.map_dvd (algebraMap ℚ_[5] Kbar) this
  have hmp_coeffs : ∀ i : ℕ, ‖mp.coeff i‖ ≤ 1 := by
    have hsp := (IsAlgClosed.splits (mp.map (algebraMap ℚ_[5] Kbar))).eq_prod_roots_of_monic
      (hmp_mon.map _)
    have hroots_le : ∀ r ∈ (mp.map (algebraMap ℚ_[5] Kbar)).roots, ‖r‖ ≤ 1 := by
      intro r hr
      have hr0 : (X ^ (5 ^ (N : ℕ)) - X : Kbar[X]).eval r = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero hmp_dvd ((mem_roots (hmp_mon.map _).ne_zero).mp hr)
      exact teich_norm_le_one (sub_eq_zero.mp (by simpa using hr0))
    have hprod_le : ∀ (L : Multiset Kbar), (∀ r ∈ L, ‖r‖ ≤ 1) →
        ∀ i, ‖((L.map fun r => X - C r).prod).coeff i‖ ≤ 1 := by
      intro L; refine Multiset.induction_on L (fun _ i => by
        simp [coeff_one]; split_ifs <;> simp) fun r s ih hrs i => ?_
      rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, X_mul]
      rw [coeff_sub, coeff_C_mul]
      have hs := ih (fun t ht => hrs t (Multiset.mem_cons_of_mem ht))
      have hr1 : ‖r‖ ≤ 1 := hrs r (Multiset.mem_cons_self r s)
      refine le_trans (ultra_sub _ _) (max_le ?_ ?_)
      · by_cases hi0 : i = 0
        · subst hi0; simp
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          simpa using hs k
      · rw [norm_mul]; exact mul_le_one₀ hr1 (norm_nonneg _) (hs i)
    intro i
    rw [← PadicAlgCl.norm_extends, ← coeff_map, hsp]
    exact hprod_le _ hroots_le i
  let z5ToRes : ℤ_[5] →+* ResField :=
    resMap.comp
      { toFun := fun b => ⟨algebraMap ℚ_[5] Kbar b.1, by change ‖algebraMap ℚ_[5] Kbar b.1‖ ≤ 1; rw [PadicAlgCl.norm_extends]; exact b.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }
  have hz5_im : ∀ b : ℤ_[5], ∃ c : ZMod 5, z5ToRes b = algebraMap (ZMod 5) ResField c := by
    intro b
    obtain ⟨c, _, hc⟩ := padic_int_mod5 b.1 b.2
    refine ⟨(c : ZMod 5), ?_⟩
    rw [map_natCast]
    change resMap _ = resMap ⟨(c : Kbar), norm_nat_le_one c⟩
    rw [resMap_eq_iff]
    change ‖algebraMap ℚ_[5] Kbar b.1 - (c : Kbar)‖ < 1
    rw [show (c : Kbar) = algebraMap ℚ_[5] Kbar (c : ℚ_[5]) from by simp, ← map_sub,
      PadicAlgCl.norm_extends]
    exact hc
  choose redC hredC using fun i => hz5_im ⟨mp.coeff i, hmp_coeffs i⟩
  let qbar : (ZMod 5)[X] :=
    X ^ mp.natDegree + ∑ i ∈ Finset.range mp.natDegree, C (redC i) * X ^ i
  have hqbar_deg : qbar.natDegree = mp.natDegree := by
    dsimp [qbar]
    by_cases hd0 : mp.natDegree = 0
    · simp [hd0]
    · rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow _
      · refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
        rw [natDegree_X_pow, Finset.fold_max_lt]
        exact ⟨Nat.pos_of_ne_zero hd0, fun i hi => by dsimp only [Function.comp]; exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (Finset.mem_range.mp hi)⟩
  have hqbar_root : Polynomial.aeval ξ qbar = 0 := by
    have hev : ζ ^ mp.natDegree +
        ∑ i ∈ Finset.range mp.natDegree, algebraMap ℚ_[5] Kbar (mp.coeff i) * ζ ^ i = 0 := by
      have := minpoly.aeval ℚ_[5] ζ
      rw [aeval_eq_sum_range, Finset.sum_range_succ] at this
      simp only [Algebra.smul_def] at this
      have hlc : (minpoly ℚ_[5] ζ).coeff (minpoly ℚ_[5] ζ).natDegree = 1 := hmp_mon.coeff_natDegree
      rw [hlc, map_one, one_mul, add_comm] at this
      exact this
    have hrm : resMap ⟨ζ, teich_norm_le_one hζ⟩ ^ mp.natDegree +
        ∑ i ∈ Finset.range mp.natDegree,
          z5ToRes ⟨mp.coeff i, hmp_coeffs i⟩ * resMap ⟨ζ, teich_norm_le_one hζ⟩ ^ i = 0 := by
      let ζv : valRing := ⟨ζ, teich_norm_le_one hζ⟩
      let cv : ℕ → valRing := fun i =>
        ⟨algebraMap ℚ_[5] Kbar (mp.coeff i), by
          change ‖algebraMap ℚ_[5] Kbar (mp.coeff i)‖ ≤ 1
          rw [PadicAlgCl.norm_extends]; exact hmp_coeffs i⟩
      have h0 : ζv ^ mp.natDegree + ∑ i ∈ Finset.range mp.natDegree, cv i * ζv ^ i = 0 :=
        Subtype.ext (by simpa [ζv, cv] using hev)
      have hrm0 := congrArg resMap h0
      rw [map_add, map_pow, map_sum, map_zero] at hrm0
      convert hrm0 using 2
      exact Finset.sum_congr rfl fun i _ => (map_mul resMap (cv i) (ζv ^ i)).symm
    simp only [hredC] at hrm
    simpa [qbar, ξ, map_add, map_pow, map_sum, map_mul, Algebra.algebraMap_eq_smul_one] using hrm
  have hqbar_ne : qbar ≠ 0 := by
    have : qbar.Monic := by
      dsimp [qbar]
      by_cases hd0 : mp.natDegree = 0
      · simp [hd0]
      · refine Monic.add_of_left (monic_X_pow _) ?_
        rw [degree_X_pow]
        refine lt_of_le_of_lt (degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe mp.natDegree)).mpr fun i hi => ?_
        exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    exact this.ne_zero
  have hN_le : (N : ℕ) ≤ mp.natDegree := by
    have hdvd_q : minpoly (ZMod 5) ξ ∣ qbar := minpoly.dvd (ZMod 5) ξ hqbar_root
    have hle1 : (minpoly (ZMod 5) ξ).natDegree ≤ mp.natDegree := by
      rw [← hqbar_deg]; exact natDegree_le_of_dvd hdvd_q hqbar_ne
    have hN_le_mp : (N : ℕ) ≤ (minpoly (ZMod 5) ξ).natDegree := by
      let d := (minpoly (ZMod 5) ξ).natDegree
      have hdpos : 0 < d := minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic ξ).isIntegral
      let Fξ := IntermediateField.adjoin (ZMod 5) {ξ}
      have : FiniteDimensional (ZMod 5) Fξ :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ξ).isIntegral
      have : Finite Fξ := Module.finite_of_finite (ZMod 5)
      let : Fintype Fξ := Fintype.ofFinite Fξ
      have hfr : Module.finrank (ZMod 5) Fξ = d :=
        IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic ξ).isIntegral
      have hcard : Fintype.card Fξ = 5 ^ d := by
        simpa [hfr, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 5) (V := Fξ)
      let ξF : Fξ := ⟨ξ, IntermediateField.subset_adjoin (ZMod 5) {ξ} rfl⟩
      have hξd : ξ ^ (5 ^ d) = ξ := by
        simpa [hcard] using congrArg Subtype.val (FiniteField.pow_card ξF)
      have hmod : d ≡ 0 [MOD (N : ℕ)] := (resPrimGen_pow_eq_iff hord).mp (by simpa using hξd)
      exact Nat.le_of_dvd hdpos (Nat.dvd_of_mod_eq_zero hmod)
    exact le_trans hN_le_mp hle1
  have extend_to_kbar : ∀ (E : IntermediateField ℚ_[5] Kbar) (f : E →ₐ[ℚ_[5]] Kbar),
      ∃ g : AbsGal5, ∀ x : E, g x.1 = f x := by
    intro E f
    exact extend_algHom_to_absGal f
  let ζL : unramField N := ⟨ζ, IntermediateField.subset_adjoin ℚ_[5] (teichSet N) hζ⟩
  have hσ_exp : ∀ σ : unramField N ≃ₐ[ℚ_[5]] unramField N,
      ∃ b : ZMod N, (σ ζL).1 = ζ ^ (5 ^ b.val) := by
    intro σ
    obtain ⟨g, hg⟩ := extend_to_kbar (unramField N) ((unramField N).val.comp σ.toAlgHom)
    obtain ⟨b, hb, _⟩ := resAut_exists_unique_exp (resAut g) N
    refine ⟨b, ?_⟩
    have hξN : ξ ^ (5 ^ (N : ℕ)) = ξ := by
      rw [← map_pow]; congr 1; exact Subtype.ext hζ
    have hσζ_t : (σ ζL).1 ∈ teichSet N := by
      change (σ ζL).1 ^ (5 ^ (N : ℕ)) = (σ ζL).1
      have : (ζL ^ (5 ^ (N : ℕ))).1 = ζL.1 := hζ
      rw [← SubmonoidClass.coe_pow, ← map_pow, Subtype.ext this]
    have hζb_t : ζ ^ (5 ^ b.val) ∈ teichSet N := by
      change (ζ ^ (5 ^ b.val)) ^ (5 ^ (N : ℕ)) = ζ ^ (5 ^ b.val)
      rw [← pow_mul, mul_comm, pow_mul, hζ]
    have hres_eq : resMap ⟨(σ ζL).1, teich_norm_le_one hσζ_t⟩ =
        resMap ⟨ζ ^ (5 ^ b.val), teich_norm_le_one hζb_t⟩ := by
      have hgζ : g ζ = (σ ζL).1 := hg ζL
      have h1 : resAut g ξ = resMap ⟨(σ ζL).1, teich_norm_le_one hσζ_t⟩ := by
        change resMap ⟨g ζ, _⟩ = _; congr 1; exact Subtype.ext hgζ
      rw [← h1, hb ξ hξN, ← map_pow]; rfl
    by_contra hne
    exact (lt_irrefl (1 : ℝ))
      (by linarith [teich_dist_eq_one hσζ_t hζb_t hne, (resMap_eq_iff ⟨(σ ζL).1, teich_norm_le_one hσζ_t⟩ ⟨ζ ^ (5 ^ b.val), teich_norm_le_one hζb_t⟩).mp hres_eq])
  choose expOf hexpOf using hσ_exp
  have hexp_inj : Function.Injective expOf := fun σ₁ σ₂ h => by
    have hζeq : σ₁ ζL = σ₂ ζL :=
      Subtype.ext ((hexpOf σ₁).trans (by rw [h]; exact (hexpOf σ₂).symm))
    apply AlgEquiv.ext; intro x
    let EqF : IntermediateField ℚ_[5] (unramField N) :=
      { carrier := { w | σ₁ w = σ₂ w }
        mul_mem' := fun {a b} ha hb => by change σ₁ (a * b) = _; rw [map_mul, map_mul, ha, hb]
        one_mem' := (map_one σ₁).trans (map_one σ₂).symm
        add_mem' := fun {a b} ha hb => by change σ₁ (a + b) = _; rw [map_add, map_add, ha, hb]
        zero_mem' := (map_zero σ₁).trans (map_zero σ₂).symm
        inv_mem' := fun {a} ha => by change σ₁ a⁻¹ = _; rw [map_inv₀, map_inv₀, ha]
        algebraMap_mem' := fun r => (σ₁.commutes r).trans (σ₂.commutes r).symm }
    have hle : IntermediateField.adjoin ℚ_[5] {ζ} ≤ EqF.map (unramField N).val :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨ζL, hζeq, rfl⟩)
    have hx' : x.1 ∈ IntermediateField.adjoin ℚ_[5] {ζ} := by rw [← hgen]; exact x.2
    obtain ⟨w, hw, hwx⟩ := hle hx'
    have hweq : w = x := Subtype.ext hwx
    rw [← hweq]; exact hw
  have : IsGalois ℚ_[5] (unramField N) := IsGalois.mk
  have hcard_gal : Nat.card (unramField N ≃ₐ[ℚ_[5]] unramField N) =
      Module.finrank ℚ_[5] (unramField N) :=
    IsGalois.card_aut_eq_finrank ℚ_[5] (unramField N)
  have hfr_eq : Module.finrank ℚ_[5] (unramField N) = mp.natDegree := by
    have h1 := IntermediateField.adjoin.finrank (K := ℚ_[5])
      (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
    have heq_fr : Module.finrank ℚ_[5] (unramField N) =
        Module.finrank ℚ_[5] (IntermediateField.adjoin ℚ_[5] {ζ}) :=
      LinearEquiv.finrank_eq (IntermediateField.equivOfEq hgen).toLinearEquiv
    exact heq_fr.trans h1
  let : Fintype (unramField N ≃ₐ[ℚ_[5]] unramField N) :=
    Fintype.ofFinite (unramField N ≃ₐ[ℚ_[5]] unramField N)
  have hle_N : Fintype.card (unramField N ≃ₐ[ℚ_[5]] unramField N) ≤ (N : ℕ) := by
    simpa [ZMod.card] using Fintype.card_le_of_injective expOf hexp_inj
  have hge_N : (N : ℕ) ≤ Fintype.card (unramField N ≃ₐ[ℚ_[5]] unramField N) := by
    rw [← Nat.card_eq_fintype_card, hcard_gal, hfr_eq]; exact hN_le
  have hbij : Function.Bijective expOf :=
    (Fintype.bijective_iff_injective_and_card expOf).mpr
      ⟨hexp_inj, by rw [ZMod.card]; omega⟩
  obtain ⟨σ, hσ⟩ := hbij.2 a
  have hσ_all : ∀ η : unramField N, η.1 ∈ teichSet N → (σ η).1 = η.1 ^ (5 ^ a.val) := by
    intro η hη
    rcases hpow η.1 hη with h0 | ⟨j, hj⟩
    · have hη0 : η = 0 := Subtype.ext h0
      rw [hη0, map_zero, ZeroMemClass.coe_zero, zero_pow (by positivity)]
    · have hηj : η = ζL ^ j := Subtype.ext hj
      rw [hηj, map_pow, SubmonoidClass.coe_pow, hexpOf σ, hσ, SubmonoidClass.coe_pow,
        ← pow_mul, mul_comm, pow_mul]
  refine ⟨σ, hσ_all, fun σ' hσ' => hexp_inj ?_⟩
  have heq : ζ ^ (5 ^ (expOf σ').val) = ζ ^ (5 ^ a.val) := (hexpOf σ').symm.trans (hσ' ζL hζ)
  have hres_eq : ξ ^ (5 ^ (expOf σ').val) = ξ ^ (5 ^ a.val) := by
    have h1 : resMap ⟨ζ ^ (5 ^ (expOf σ').val),
        by change ‖ζ ^ _‖ ≤ 1; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (teich_norm_le_one hζ)⟩ =
      resMap ⟨ζ ^ (5 ^ a.val),
        by change ‖ζ ^ _‖ ≤ 1; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (teich_norm_le_one hζ)⟩ := by
      congr 1; exact Subtype.ext heq
    have hp1 : ξ ^ 5 ^ (expOf σ').val = resMap ⟨ζ ^ 5 ^ (expOf σ').val, by change ‖ζ ^ _‖ ≤ 1; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (teich_norm_le_one hζ)⟩ := by rw [← map_pow]; rfl
    have hp2 : ξ ^ 5 ^ a.val = resMap ⟨ζ ^ 5 ^ a.val, by change ‖ζ ^ _‖ ≤ 1; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (teich_norm_le_one hζ)⟩ := by rw [← map_pow]; rfl
    rw [hp1, hp2]; exact h1
  have hmod := (resPrimGen_pow_eq_iff hord).mp hres_eq
  rw [hσ]
  apply ZMod.val_injective
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod

lemma interField_aut_compat {F₁ F₂ : IntermediateField ℚ_[5] Kbar} (hF : F₁ ≤ F₂)
    (σ₁ : F₁ ≃ₐ[ℚ_[5]] F₁) (σ₂ : F₂ ≃ₐ[ℚ_[5]] F₂) {T : Set Kbar}
    (hT : F₁ ≤ IntermediateField.adjoin ℚ_[5] T)
    (hS : ∀ η ∈ T, ∃ h1 : η ∈ F₁, (σ₂ ⟨η, hF h1⟩).1 = (σ₁ ⟨η, h1⟩).1)
    (x : F₁) : (σ₂ ⟨x.1, hF x.2⟩).1 = (σ₁ x).1 := by
  let EqK : IntermediateField ℚ_[5] Kbar :=
    { carrier := { w | ∃ h1 : w ∈ F₁, (σ₂ ⟨w, hF h1⟩).1 = (σ₁ ⟨w, h1⟩).1 }
      mul_mem' := fun {a b} ⟨ha1, ha⟩ ⟨hb1, hb⟩ => ⟨F₁.mul_mem ha1 hb1, by
        have e2 : (σ₂ ⟨a * b, hF (F₁.mul_mem ha1 hb1)⟩).1 =
            (σ₂ ⟨a, hF ha1⟩).1 * (σ₂ ⟨b, hF hb1⟩).1 :=
          congrArg Subtype.val (map_mul σ₂ ⟨a, hF ha1⟩ ⟨b, hF hb1⟩)
        have e1 : (σ₁ ⟨a * b, F₁.mul_mem ha1 hb1⟩).1 = (σ₁ ⟨a, ha1⟩).1 * (σ₁ ⟨b, hb1⟩).1 :=
          congrArg Subtype.val (map_mul σ₁ ⟨a, ha1⟩ ⟨b, hb1⟩)
        rw [e2, e1, ha, hb]⟩
      one_mem' := ⟨F₁.one_mem, (congrArg Subtype.val (map_one σ₂)).trans
        (congrArg Subtype.val (map_one σ₁)).symm⟩
      add_mem' := fun {a b} ⟨ha1, ha⟩ ⟨hb1, hb⟩ => ⟨F₁.add_mem ha1 hb1, by
        have e2 : (σ₂ ⟨a + b, hF (F₁.add_mem ha1 hb1)⟩).1 =
            (σ₂ ⟨a, hF ha1⟩).1 + (σ₂ ⟨b, hF hb1⟩).1 :=
          congrArg Subtype.val (map_add σ₂ ⟨a, hF ha1⟩ ⟨b, hF hb1⟩)
        have e1 : (σ₁ ⟨a + b, F₁.add_mem ha1 hb1⟩).1 = (σ₁ ⟨a, ha1⟩).1 + (σ₁ ⟨b, hb1⟩).1 :=
          congrArg Subtype.val (map_add σ₁ ⟨a, ha1⟩ ⟨b, hb1⟩)
        rw [e2, e1, ha, hb]⟩
      zero_mem' := ⟨F₁.zero_mem, (congrArg Subtype.val (map_zero σ₂)).trans
        (congrArg Subtype.val (map_zero σ₁)).symm⟩
      inv_mem' := fun {a} ⟨ha1, ha⟩ => ⟨F₁.inv_mem ha1, by
        have e2 : (σ₂ ⟨a⁻¹, hF (F₁.inv_mem ha1)⟩).1 = ((σ₂ ⟨a, hF ha1⟩).1)⁻¹ :=
          congrArg Subtype.val (map_inv₀ σ₂ ⟨a, hF ha1⟩)
        have e1 : (σ₁ ⟨a⁻¹, F₁.inv_mem ha1⟩).1 = ((σ₁ ⟨a, ha1⟩).1)⁻¹ :=
          congrArg Subtype.val (map_inv₀ σ₁ ⟨a, ha1⟩)
        rw [e2, e1, ha]⟩
      algebraMap_mem' := fun r => ⟨F₁.algebraMap_mem r,
        (congrArg Subtype.val (σ₂.commutes r)).trans
          (congrArg Subtype.val (σ₁.commutes r)).symm⟩ }
  have hle : IntermediateField.adjoin ℚ_[5] T ≤ EqK := IntermediateField.adjoin_le_iff.mpr hS
  exact (hle (hT x.2)).2

lemma directed_union_algHom (F : ℕ+ → IntermediateField ℚ_[5] Kbar)
    (hFle : ∀ {M N : ℕ+}, (M : ℕ) ∣ (N : ℕ) → F M ≤ F N)
    (σ : ∀ N : ℕ+, F N ≃ₐ[ℚ_[5]] F N)
    (hcompat : ∀ (M N : ℕ+) (h : (M : ℕ) ∣ (N : ℕ)) (x : F M),
      (σ N ⟨x.1, hFle h x.2⟩).1 = (σ M x).1) :
    ∃ g : AbsGal5, ∀ (N : ℕ+) (x : F N), g x.1 = (σ N x).1 := by
  let U : IntermediateField ℚ_[5] Kbar :=
    { carrier := ⋃ N : ℕ+, (F N : Set Kbar)
      add_mem' := fun {a b} ha hb => by
        obtain ⟨M, hM⟩ := Set.mem_iUnion.mp ha
        obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨M * N, (F (M * N)).add_mem
          (hFle (dvd_mul_right _ _) hM) (hFle (dvd_mul_left _ _) hN)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨1, (F 1).zero_mem⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨M, hM⟩ := Set.mem_iUnion.mp ha
        obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨M * N, (F (M * N)).mul_mem
          (hFle (dvd_mul_right _ _) hM) (hFle (dvd_mul_left _ _) hN)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨1, (F 1).one_mem⟩
      inv_mem' := fun {a} ha => by
        obtain ⟨M, hM⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨M, (F M).inv_mem hM⟩
      algebraMap_mem' := fun r => Set.mem_iUnion.mpr ⟨1, (F 1).algebraMap_mem r⟩ }
  let lvl : U → ℕ+ := fun x => (Set.mem_iUnion.mp x.2).choose
  have hlvl : ∀ x : U, x.1 ∈ F (lvl x) := fun x => (Set.mem_iUnion.mp x.2).choose_spec
  let fFun : U → Kbar := fun x => (σ (lvl x) ⟨x.1, hlvl x⟩).1
  have hfFun : ∀ (x : U) (N : ℕ+) (hx : x.1 ∈ F N), fFun x = (σ N ⟨x.1, hx⟩).1 := fun x N hx => by
    dsimp only [fFun]
    rw [← hcompat (lvl x) (lvl x * N) (dvd_mul_right _ _) ⟨x.1, hlvl x⟩,
      ← hcompat N (lvl x * N) (dvd_mul_left _ _) ⟨x.1, hx⟩]
  let fU : U →ₐ[ℚ_[5]] Kbar :=
    { toFun := fFun
      map_one' := (hfFun 1 1 (F 1).one_mem).trans (congrArg Subtype.val (map_one (σ 1)))
      map_mul' := fun a b => by
        let M := lvl a * lvl b
        have ha : a.1 ∈ F M := hFle (dvd_mul_right _ _) (hlvl a)
        have hb : b.1 ∈ F M := hFle (dvd_mul_left _ _) (hlvl b)
        rw [hfFun a M ha, hfFun b M hb, hfFun (a * b) M ((F M).mul_mem ha hb)]
        exact congrArg Subtype.val (map_mul (σ M) ⟨a.1, ha⟩ ⟨b.1, hb⟩)
      map_zero' := (hfFun 0 1 (F 1).zero_mem).trans (congrArg Subtype.val (map_zero (σ 1)))
      map_add' := fun a b => by
        let M := lvl a * lvl b
        have ha : a.1 ∈ F M := hFle (dvd_mul_right _ _) (hlvl a)
        have hb : b.1 ∈ F M := hFle (dvd_mul_left _ _) (hlvl b)
        rw [hfFun a M ha, hfFun b M hb, hfFun (a + b) M ((F M).add_mem ha hb)]
        exact congrArg Subtype.val (map_add (σ M) ⟨a.1, ha⟩ ⟨b.1, hb⟩)
      commutes' := fun r =>
        (hfFun (algebraMap ℚ_[5] U r) 1 ((F 1).algebraMap_mem r)).trans
          (congrArg Subtype.val ((σ 1).commutes r)) }
  obtain ⟨g, hg⟩ := extend_algHom_to_absGal fU
  exact ⟨g, fun N x =>
    (hg ⟨x.1, Set.mem_iUnion.mpr ⟨N, x.2⟩⟩).trans
      (hfFun ⟨x.1, Set.mem_iUnion.mpr ⟨N, x.2⟩⟩ N x.2)⟩

lemma lift_zHat_to_absGal (z : ZHat) :
    ∃ g : AbsGal5, resAut g = frobIso (Multiplicative.ofAdd z) ∧
      ∀ (N : ℕ+) (ζ : Kbar), ζ ∈ teichSet N → g ζ = ζ ^ (5 ^ (z.1 N).val) := by
  obtain ⟨g, hg⟩ := directed_union_algHom unramField (fun h => unramField_le h)
    (fun N => (unram_gal_frob N (z.1 N)).choose)
    (fun M N hMN x => interField_aut_compat (unramField_le hMN)
      (unram_gal_frob M (z.1 M)).choose (unram_gal_frob N (z.1 N)).choose le_rfl
      (fun η hη => ⟨IntermediateField.subset_adjoin ℚ_[5] (teichSet M) hη, by
        have hηN : η ∈ teichSet N :=
          (pow_five_pow_eq_of_mod hη (Dvd.dvd.modEq_zero_nat hMN)).trans (by simp)
        rw [(unram_gal_frob N (z.1 N)).choose_spec.1 _ hηN,
          (unram_gal_frob M (z.1 M)).choose_spec.1 _ hη]
        exact pow_five_pow_eq_of_mod hη (zHat_modEq z hMN)⟩) x)
  have hg_teich : ∀ (N : ℕ+) (ζ : Kbar), ζ ∈ teichSet N → g ζ = ζ ^ (5 ^ (z.1 N).val) :=
    fun N ζ hζ =>
      (hg N ⟨ζ, IntermediateField.subset_adjoin ℚ_[5] (teichSet N) hζ⟩).trans
        ((unram_gal_frob N (z.1 N)).choose_spec.1 _ hζ)
  refine ⟨g, AlgEquiv.ext fun y => ?_, hg_teich⟩
  obtain ⟨N, hy⟩ := res_exists_level y
  obtain ⟨S, e, hSmem, he⟩ := teich_res_bijective N
  let ζs := e.symm ⟨y, (hSmem y).mpr hy⟩
  have hζ : ζs.1 ∈ teichSet N := (mem_teichFinset N ζs.1).mp ζs.2
  have hyζ : y = resMap ⟨ζs.1, teich_norm_le_one hζ⟩ := by
    have := he ζs; rw [e.apply_symm_apply] at this; exact this
  rw [hyζ]
  change resMap ⟨g ζs.1, _⟩ = zHatToResAutFun z (resMap ⟨ζs.1, teich_norm_le_one hζ⟩)
  rw [zHatToResAutFun_eq _ _ N (hyζ ▸ hy), ← map_pow]
  congr 1; exact Subtype.ext (hg_teich N ζs.1 hζ)

lemma resAut_surjective : Function.Surjective resAut := fun τ => by
  obtain ⟨z, rfl⟩ := frobIso.surjective τ
  obtain ⟨g, hg, _⟩ := lift_zHat_to_absGal (Multiplicative.toAdd z)
  exact ⟨g, hg⟩

noncomputable def quotToZHatMulEquiv : (AbsGal5 ⧸ inertiaSub) ≃* Multiplicative ZHat :=
  ((QuotientGroup.quotientMulEquivOfEq resAut_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective resAut resAut_surjective)).trans frobIso.symm

lemma continuous_quotToZHat : Continuous quotToZHatMulEquiv := by
  let _ : ∀ N : ℕ+, TopologicalSpace (ZMod N) := fun _ => ⊥
  refine continuous_induced_rng.mpr (continuous_pi fun N => ?_)
  rw [continuous_coinduced_dom]
  have _ : DiscreteTopology (ZMod N) := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro a
  rw [isOpen_iff_forall_mem_open]
  intro g₀ hg₀
  obtain ⟨ζ, hζ, hord, _, _⟩ := exists_teichPrimGen N
  let E : IntermediateField K5 Kbar := IntermediateField.adjoin K5 {ζ}
  have : FiniteDimensional K5 E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hopen : IsOpen (E.fixingSubgroup : Set AbsGal5) := E.fixingSubgroup_isOpen
  refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' (E.fixingSubgroup : Set AbsGal5), ?_,
    hopen.preimage (continuous_const.mul continuous_id), by simp⟩
  intro g hg
  have hgζ : g ζ = g₀ ζ := by
    let ζE : E := ⟨ζ, IntermediateField.subset_adjoin K5 {ζ} rfl⟩
    have : g₀⁻¹ (g ζ) = ζ := hg ζE
    rw [← g₀.apply_symm_apply (g ζ)]; exact congrArg g₀ this
  change (Multiplicative.toAdd (frobIso.symm (resAut g))).1 N = a
  change (Multiplicative.toAdd (frobIso.symm (resAut g₀))).1 N = a at hg₀
  rw [← hg₀]
  have h1 := AlgEquiv.congr_fun (frobIso.apply_symm_apply (resAut g))
    (resMap ⟨ζ, teich_norm_le_one hζ⟩)
  have h2 := AlgEquiv.congr_fun (frobIso.apply_symm_apply (resAut g₀))
    (resMap ⟨ζ, teich_norm_le_one hζ⟩)
  have hrg : resAut g (resMap ⟨ζ, teich_norm_le_one hζ⟩) =
      resAut g₀ (resMap ⟨ζ, teich_norm_le_one hζ⟩) := by
    change resMap ⟨g ζ, _⟩ = resMap ⟨g₀ ζ, _⟩; congr 1; exact Subtype.ext hgζ
  have hξN : (resMap ⟨ζ, teich_norm_le_one hζ⟩) ^ (5 ^ (N : ℕ)) =
      resMap ⟨ζ, teich_norm_le_one hζ⟩ := by
    rw [← map_pow]; congr 1; exact Subtype.ext hζ
  change zHatToResAutFun _ _ = _ at h1 h2
  rw [zHatToResAutFun_eq _ _ N hξN] at h1
  rw [zHatToResAutFun_eq _ _ N hξN] at h2
  have heq_pow := h1.trans (hrg.trans h2.symm)
  have hmod := (resPrimGen_pow_eq_iff hord).mp heq_pow
  have : NeZero (N : ℕ) := ⟨N.2.ne'⟩
  apply ZMod.val_injective
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod

noncomputable def unramTopIso : Multiplicative ZHat ≃ₜ* (AbsGal5 ⧸ inertiaSub) := by
  have : Algebra.IsAlgebraic K5 Kbar :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[5]) K5 (A := Kbar)
  have : Normal K5 Kbar := ⟨fun _ => IsAlgClosed.splits _⟩
  have : IsGalois K5 Kbar := IsGalois.mk
  have : CompactSpace (AbsGal5 ⧸ inertiaSub) := Quot.compactSpace
  let hhomeo : (AbsGal5 ⧸ inertiaSub) ≃ₜ Multiplicative ZHat :=
    Continuous.homeoOfEquivCompactToT2 (f := quotToZHatMulEquiv.toEquiv) continuous_quotToZHat
  exact
    { quotToZHatMulEquiv.symm with
      continuous_toFun := hhomeo.symm.continuous
      continuous_invFun := hhomeo.continuous }

noncomputable def frobLift : AbsGal5 := (lift_zHat_to_absGal zHatOne).choose

lemma frobLift_resAut : resAut frobLift = frobIso (Multiplicative.ofAdd zHatOne) :=
  (lift_zHat_to_absGal zHatOne).choose_spec.1

lemma frobLift_teich (N : ℕ+) {ζ : Kbar} (hζ : ζ ∈ teichSet N) : frobLift ζ = ζ ^ 5 := by
  have h := (lift_zHat_to_absGal zHatOne).choose_spec.2 N ζ hζ
  by_cases h1 : (N : ℕ) = 1
  · have hN1 : N = 1 := Subtype.ext h1; subst hN1
    have hv : (zHatOne.1 1).val = 0 := by have : (zHatOne.1 1).val < 1 := ZMod.val_lt (zHatOne.1 1); omega
    have hζ1 : ζ ^ 5 = ζ := by simpa [teichSet] using hζ
    exact h.trans (by rw [hv, pow_zero, pow_one]; exact hζ1.symm)
  · have : Fact (1 < (N : ℕ)) := ⟨lt_of_le_of_ne N.2 (Ne.symm h1)⟩
    have hv : (zHatOne.1 N).val = 1 := ZMod.val_one (n := (N : ℕ))
    exact h.trans (by rw [hv, pow_one])

lemma unramTopIso_one :
    unramTopIso (Multiplicative.ofAdd zHatOne) = QuotientGroup.mk frobLift := by
  apply quotToZHatMulEquiv.injective
  change quotToZHatMulEquiv (quotToZHatMulEquiv.symm _) =
    frobIso.symm (resAut frobLift)
  rw [MulEquiv.apply_symm_apply, frobLift_resAut, MulEquiv.symm_apply_apply]

lemma inertia_fixes_unram (N : ℕ+) {g : AbsGal5} (hg : g ∈ inertiaSub)
    {x : Kbar} (hx : x ∈ unramField N) : g x = x := by
  let FixG : IntermediateField ℚ_[5] Kbar :=
    { carrier := { x : Kbar | g x = x }
      mul_mem' := fun {a b} ha hb => by change g (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one g
      add_mem' := fun {a b} ha hb => by change g (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero g
      inv_mem' := fun {a} ha => by change g a⁻¹ = a⁻¹; rw [map_inv₀, ha]
      algebraMap_mem' := fun r => g.commutes (algebraMap ℚ_[5] K5 r) }
  have hle : unramField N ≤ FixG :=
    IntermediateField.adjoin_le_iff.mpr fun ζ hζ => by
      change g ζ = ζ
      have hgζ : g ζ ∈ teichSet N := by
        change (g ζ) ^ (5 ^ (N : ℕ)) = g ζ; rw [← map_pow, show ζ ^ (5 ^ (N : ℕ)) = ζ from hζ]
      by_contra hne
      exact (lt_irrefl (1 : ℝ))
        (teich_dist_eq_one hgζ hζ hne ▸ hg ζ (teich_norm_le_one hζ))
  exact hle hx

lemma frobLift_mem_unram (N : ℕ+) {x : Kbar} (hx : x ∈ unramField N) :
    frobLift x ∈ unramField N := by
  let fQ : Kbar ≃ₐ[ℚ_[5]] Kbar :=
    { frobLift.toRingEquiv with
      commutes' := fun r => frobLift.commutes (algebraMap ℚ_[5] K5 r) }
  have hle : unramField N ≤ (unramField N).map fQ.symm.toAlgHom :=
    IntermediateField.adjoin_le_iff.mpr fun ζ hζ =>
      ⟨frobLift ζ, by
        rw [frobLift_teich N hζ]
        exact pow_mem (IntermediateField.subset_adjoin ℚ_[5] (teichSet N) hζ) 5,
       fQ.symm_apply_apply ζ⟩
  obtain ⟨w, hw, hwx⟩ := hle hx
  have : frobLift x = w := by rw [← hwx]; exact fQ.apply_symm_apply w
  rwa [this]

lemma frobLift_iterate_mem_unram (N : ℕ+) (j : ℕ) {x : Kbar} (hx : x ∈ unramField N) :
    (frobLift^[j]) x ∈ unramField N := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact frobLift_mem_unram N ih

lemma frobLift_iterate_fix_unram (N : ℕ+) {x : Kbar} (hx : x ∈ unramField N) :
    (frobLift^[(N : ℕ)]) x = x := by
  have hiter_teich : ∀ (j : ℕ) {ζ : Kbar}, ζ ∈ teichSet N → (frobLift^[j]) ζ = ζ ^ (5 ^ j) := by
    intro j; induction j with
    | zero => intro ζ _; simp
    | succ j ih =>
      intro ζ hζ
      rw [Function.iterate_succ_apply', ih hζ]
      have hζj : ζ ^ (5 ^ j) ∈ teichSet N := by
        change (ζ ^ (5 ^ j)) ^ (5 ^ (N : ℕ)) = ζ ^ (5 ^ j)
        rw [← pow_mul, mul_comm, pow_mul, show ζ ^ (5 ^ (N : ℕ)) = ζ from hζ]
      rw [frobLift_teich N hζj, ← pow_mul, ← pow_succ]
  let fixF : IntermediateField ℚ_[5] Kbar :=
    { carrier := { y : Kbar | (frobLift^[(N : ℕ)]) y = y }
      add_mem' := fun {a b} ha hb => by
        have : ∀ k (u v : Kbar), (frobLift^[k]) (u + v) = (frobLift^[k]) u + (frobLift^[k]) v :=
          fun k => Nat.rec (by simp) (fun _ ih u v =>
            by simp [Function.iterate_succ_apply', ih, map_add]) k
        change (frobLift^[(N : ℕ)]) (a + b) = a + b; rw [this, ha, hb]
      zero_mem' := by
        have : ∀ k, (frobLift^[k]) (0 : Kbar) = 0 :=
          Nat.rec rfl (fun _ ih => by simp [Function.iterate_succ_apply', ih])
        exact this _
      mul_mem' := fun {a b} ha hb => by
        have : ∀ k (u v : Kbar), (frobLift^[k]) (u * v) = (frobLift^[k]) u * (frobLift^[k]) v :=
          fun k => Nat.rec (by simp) (fun _ ih u v =>
            by simp [Function.iterate_succ_apply', ih, map_mul]) k
        change (frobLift^[(N : ℕ)]) (a * b) = a * b; rw [this, ha, hb]
      one_mem' := by
        have : ∀ k, (frobLift^[k]) (1 : Kbar) = 1 :=
          Nat.rec rfl (fun _ ih => by simp [Function.iterate_succ_apply', ih])
        exact this _
      inv_mem' := fun {a} ha => by
        have : ∀ k (u : Kbar), (frobLift^[k]) u⁻¹ = ((frobLift^[k]) u)⁻¹ :=
          fun k => Nat.rec (by simp) (fun _ ih u =>
            by simp [Function.iterate_succ_apply', ih, map_inv₀]) k
        change (frobLift^[(N : ℕ)]) a⁻¹ = a⁻¹; rw [this, ha]
      algebraMap_mem' := fun r => by
        have : ∀ k, (frobLift^[k]) (algebraMap ℚ_[5] Kbar r) = algebraMap ℚ_[5] Kbar r :=
          Nat.rec rfl (fun _ ih => by
            rw [Function.iterate_succ_apply', ih]
            exact frobLift.commutes (algebraMap ℚ_[5] K5 r))
        exact this _ }
  have hle : unramField N ≤ fixF := IntermediateField.adjoin_le_iff.mpr fun ζ hζ =>
    (hiter_teich (N : ℕ) hζ).trans hζ
  exact hle hx

lemma unram_fixed_by_frob_mem_Q5 (N : ℕ+) {x : Kbar} (hx : x ∈ unramField N)
    (hfix : frobLift x = x) : ∃ r : ℚ_[5], x = algebraMap ℚ_[5] Kbar r := by
  let xL : unramField N := ⟨x, hx⟩
  have hgal_fix : ∀ σ : unramField N ≃ₐ[ℚ_[5]] unramField N, σ xL = xL := by
    intro σ
    let φL : unramField N ≃ₐ[ℚ_[5]] unramField N :=
      AlgEquiv.ofBijective
        { toFun := fun y => ⟨frobLift y.1, frobLift_mem_unram N y.2⟩
          map_one' := Subtype.ext (map_one frobLift)
          map_mul' := fun a b => Subtype.ext (map_mul frobLift a.1 b.1)
          map_zero' := Subtype.ext (map_zero frobLift)
          map_add' := fun a b => Subtype.ext (map_add frobLift a.1 b.1)
          commutes' := fun r => Subtype.ext (frobLift.commutes (algebraMap ℚ_[5] K5 r)) }
        (AlgHom.bijective _)
    obtain ⟨ζ, hζ, hord, _, _⟩ := exists_teichPrimGen N
    let ζL : unramField N := ⟨ζ, IntermediateField.subset_adjoin ℚ_[5] (teichSet N) hζ⟩
    have hφpow : ∀ (k : ℕ) (η : unramField N), η.1 ∈ teichSet N →
        ((φL ^ k) η).1 = η.1 ^ (5 ^ k) := by
      intro k; induction k with
      | zero => intro η _; simp
      | succ k ih =>
        intro η hη
        rw [pow_succ']
        change frobLift (((φL ^ k) η).1) = η.1 ^ (5 ^ (k + 1))
        rw [ih η hη]
        have hηk : η.1 ^ (5 ^ k) ∈ teichSet N := by
          change (η.1 ^ (5 ^ k)) ^ (5 ^ (N : ℕ)) = η.1 ^ (5 ^ k)
          rw [← pow_mul, mul_comm, pow_mul, show η.1 ^ (5 ^ (N : ℕ)) = η.1 from hη]
        rw [frobLift_teich N hηk, ← pow_mul, ← pow_succ]
    have : NeZero (N : ℕ) := ⟨N.2.ne'⟩
    have hsub : ∀ a : ZMod N, (unram_gal_frob N a).choose = φL ^ a.val := fun a =>
      ((unram_gal_frob N a).choose_spec.2 (φL ^ a.val) (hφpow a.val)).symm
    obtain ⟨ge, hge_ext⟩ := extend_algHom_to_absGal ((unramField N).val.comp σ.toAlgHom)
    obtain ⟨a, ha, _⟩ := resAut_exists_unique_exp (resAut ge) N
    have hσeq : σ = φL ^ a.val := by
      rw [← hsub a]
      apply (unram_gal_frob N a).choose_spec.2
      intro η hη
      have hση : (σ η).1 ∈ teichSet N := by
        have hηL : η ^ (5 ^ (N : ℕ)) = η := Subtype.ext hη
        have hmp : (σ (η ^ (5 ^ (N : ℕ)))).1 = (σ η).1 ^ (5 ^ (N : ℕ)) := by rw [map_pow]; rfl
        exact hmp.symm.trans (congrArg (fun u : unramField N => (σ u).1) hηL)
      have hηa : η.1 ^ (5 ^ a.val) ∈ teichSet N := by
        change (η.1 ^ (5 ^ a.val)) ^ (5 ^ (N : ℕ)) = η.1 ^ (5 ^ a.val)
        rw [← pow_mul, mul_comm, pow_mul, show η.1 ^ _ = η.1 from hη]
      have hres : resMap ⟨(σ η).1, teich_norm_le_one hση⟩ =
          resMap ⟨η.1 ^ (5 ^ a.val), teich_norm_le_one hηa⟩ := by
        have hge : ge η.1 = (σ η).1 := hge_ext η
        have h1 : resAut ge (resMap ⟨η.1, teich_norm_le_one hη⟩) =
            resMap ⟨(σ η).1, teich_norm_le_one hση⟩ := by
          change resMap ⟨ge η.1, _⟩ = _; congr 1; exact Subtype.ext hge
        have hηr : (resMap ⟨η.1, teich_norm_le_one hη⟩) ^ (5 ^ (N : ℕ)) =
            resMap ⟨η.1, teich_norm_le_one hη⟩ := by
          rw [← map_pow]; congr 1; exact Subtype.ext hη
        rw [← h1, ha _ hηr, ← map_pow]; rfl
      by_contra hne
      have hd1 := teich_dist_eq_one hση hηa hne
      have hd2 : ‖(σ η).1 - η.1 ^ (5 ^ a.val)‖ < 1 :=
        (resMap_eq_iff ⟨(σ η).1, teich_norm_le_one hση⟩
          ⟨η.1 ^ (5 ^ a.val), teich_norm_le_one hηa⟩).mp hres
      linarith
    rw [hσeq]
    have hφx : φL xL = xL := Subtype.ext hfix
    generalize a.val = k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; change φL ((φL ^ k) xL) = xL; rw [ih, hφx]
  have : IsGalois ℚ_[5] (unramField N) := IsGalois.mk
  have hmem_bot : xL ∈ IntermediateField.fixedField
      (⊤ : Subgroup (unramField N ≃ₐ[ℚ_[5]] unramField N)) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ => hgal_fix σ
  rw [IsGalois.fixedField_top] at hmem_bot
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hmem_bot
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

lemma unram_trace_surj (N : ℕ+) (t : Kbar) (ht : t ∈ unramField N)
    (htf : frobLift t = t) (k : ℕ) (htnorm : ‖t‖ ≤ (1 / 5 : ℝ) ^ k) :
    ∃ δ : Kbar, δ ∈ unramField N ∧ ‖δ‖ ≤ (1 / 5 : ℝ) ^ k ∧
      ‖t + ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j]) δ‖ ≤ (1 / 5 : ℝ) ^ (k + 1) := by
  obtain ⟨rt, hrt⟩ := unram_fixed_by_frob_mem_Q5 N ht htf
  let u : ℚ_[5] := rt / (5 : ℚ_[5]) ^ k
  have hu : ‖u‖ ≤ 1 := by
    have h5 : ‖(5 : ℚ_[5])‖ = 1 / 5 := by simpa using (Padic.norm_p (p := 5))
    have hrt_n : ‖rt‖ ≤ (1 / 5 : ℝ) ^ k := by rwa [hrt, PadicAlgCl.norm_extends] at htnorm
    change ‖rt / (5 : ℚ_[5]) ^ k‖ ≤ 1
    rw [norm_div, norm_pow, h5]
    exact (div_le_one (by positivity)).mpr hrt_n
  let trPoly : ResField[X] := ∑ j ∈ Finset.range (N : ℕ), X ^ (5 ^ j)
  have htr_ne : trPoly ≠ 0 := by
    intro h0
    have := congrArg (fun p : ResField[X] => p.coeff (5 ^ ((N : ℕ) - 1))) h0
    have hmem : (N : ℕ) - 1 ∈ Finset.range (N : ℕ) := Finset.mem_range.mpr (Nat.sub_lt N.2 Nat.one_pos)
    have hinj : ∀ j ∈ Finset.range (N : ℕ), 5 ^ ((N : ℕ) - 1) = 5 ^ j → j = (N : ℕ) - 1 :=
      fun j _ h => (Nat.pow_right_injective (by norm_num : 1 < 5) h).symm
    simp only [trPoly, finsetSum_coeff, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single ((N : ℕ) - 1) (fun j hj hne => if_neg (fun he => hne (hinj j hj he)))
      (fun hn => absurd hmem hn), if_pos rfl] at this
    exact one_ne_zero this
  have htr_deg : trPoly.natDegree ≤ 5 ^ ((N : ℕ) - 1) := by
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    dsimp only [Function.comp]; rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hj; omega)
  obtain ⟨S, e, hSmem, he⟩ := teich_res_bijective N
  have hex_nonroot : ∃ y ∈ S, trPoly.eval y ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : S ⊆ trPoly.roots.toFinset := fun y hy =>
      Multiset.mem_toFinset.mpr ((mem_roots htr_ne).mpr (hall y hy))
    have h1 : S.card ≤ trPoly.natDegree :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (card_roots' trPoly))
    have hScard : S.card = 5 ^ (N : ℕ) := by
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_coe, card_teichFinset]
    have hlt : 5 ^ ((N : ℕ) - 1) < 5 ^ (N : ℕ) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.sub_lt N.2 Nat.one_pos)
    omega
  obtain ⟨y₀, hy₀S, hy₀_ne⟩ := hex_nonroot
  let ζ₀ := (e.symm ⟨y₀, hy₀S⟩).1
  have hζ₀ : ζ₀ ∈ teichSet N := (mem_teichFinset N ζ₀).mp (e.symm ⟨y₀, hy₀S⟩).2
  have hζ₀_res : resMap ⟨ζ₀, teich_norm_le_one hζ₀⟩ = y₀ := by
    have := he (e.symm ⟨y₀, hy₀S⟩); rw [e.apply_symm_apply] at this; exact this.symm
  let s₀ : Kbar := ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j]) ζ₀
  have hs₀_mem : s₀ ∈ unramField N :=
    (unramField N).sum_mem fun j _ =>
      frobLift_iterate_mem_unram N j (IntermediateField.subset_adjoin ℚ_[5] (teichSet N) hζ₀)
  have hs₀_fix : frobLift s₀ = s₀ := by
    dsimp [s₀]; rw [map_sum]
    have h1 := Finset.sum_range_succ (fun j => (frobLift^[j]) ζ₀) (N : ℕ)
    have h2 := Finset.sum_range_succ' (fun j => (frobLift^[j]) ζ₀) (N : ℕ)
    have hfN : (frobLift^[(N : ℕ)]) ζ₀ = ζ₀ :=
      frobLift_iterate_fix_unram N (IntermediateField.subset_adjoin ℚ_[5] (teichSet N) hζ₀)
    simp only [Function.iterate_zero, id_eq, hfN] at h1 h2
    have h3 : ∑ j ∈ Finset.range (N : ℕ), frobLift ((frobLift^[j]) ζ₀) =
        ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j + 1]) ζ₀ :=
      Finset.sum_congr rfl fun j _ => (Function.iterate_succ_apply' frobLift j ζ₀).symm
    rw [h3]
    exact add_right_cancel (h2.symm.trans h1)
  obtain ⟨rs₀, hrs₀⟩ := unram_fixed_by_frob_mem_Q5 N hs₀_mem hs₀_fix
  have hs₀_norm : ‖rs₀‖ = 1 := by
    rw [← PadicAlgCl.norm_extends, ← hrs₀]
    have hle : ‖s₀‖ ≤ 1 := ultra_sum _ _ zero_le_one fun j _ => by
      have : ∀ m, ‖(frobLift^[m]) ζ₀‖ = ‖ζ₀‖ :=
        Nat.rec rfl (fun _ ih => by rw [Function.iterate_succ_apply', norm_gal_eq, ih])
      rw [this]; exact teich_norm_le_one hζ₀
    apply le_antisymm hle
    by_contra hlt; push Not at hlt
    have hrm0 : resMap ⟨s₀, hle⟩ = 0 := (resMap_eq_zero_iff _).mpr hlt
    have hrm_eq : resMap ⟨s₀, hle⟩ = trPoly.eval y₀ := by
      have hiter : ∀ j : ℕ, (frobLift^[j]) ζ₀ = ζ₀ ^ (5 ^ j) := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih]
          have : ζ₀ ^ (5 ^ j) ∈ teichSet N := by
            change (ζ₀ ^ (5 ^ j)) ^ (5 ^ (N : ℕ)) = ζ₀ ^ (5 ^ j)
            rw [← pow_mul, mul_comm, pow_mul, show ζ₀ ^ _ = ζ₀ from hζ₀]
          rw [frobLift_teich N this, ← pow_mul, ← pow_succ]
      have : resMap ⟨s₀, hle⟩ =
          ∑ j ∈ Finset.range (N : ℕ), (resMap ⟨ζ₀, teich_norm_le_one hζ₀⟩) ^ (5 ^ j) := by
        trans ∑ j ∈ Finset.range (N : ℕ), resMap ⟨ζ₀ ^ (5 ^ j),
            by change ‖ζ₀ ^ _‖ ≤ 1; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (teich_norm_le_one hζ₀)⟩
        · rw [← map_sum]; congr 1; ext; simp [s₀, hiter]
        · refine Finset.sum_congr rfl fun j _ => ?_; rw [← map_pow]; rfl
      rw [this, hζ₀_res]; simp [trPoly, eval_finsetSum]
    exact hy₀_ne (hrm_eq.symm.trans hrm0)
  have hrs₀_ne : rs₀ ≠ 0 := fun h => by simp [h] at hs₀_norm
  let c : ℚ_[5] := -rt / rs₀
  let δ : Kbar := algebraMap ℚ_[5] Kbar c * ζ₀
  refine ⟨δ, mul_mem ((unramField N).algebraMap_mem c)
    (IntermediateField.subset_adjoin ℚ_[5] (teichSet N) hζ₀), ?_, ?_⟩
  · rw [norm_mul, PadicAlgCl.norm_extends, norm_div, norm_neg, hs₀_norm, div_one]
    have hrt_n : ‖rt‖ ≤ (1 / 5 : ℝ) ^ k := by rwa [hrt, PadicAlgCl.norm_extends] at htnorm
    calc ‖rt‖ * ‖ζ₀‖ ≤ ‖rt‖ * 1 := mul_le_mul_of_nonneg_left (teich_norm_le_one hζ₀) (norm_nonneg _)
      _ = ‖rt‖ := mul_one _
      _ ≤ (1 / 5 : ℝ) ^ k := hrt_n
  · have hfix_c : ∀ j : ℕ, (frobLift^[j]) (algebraMap ℚ_[5] Kbar c * ζ₀) =
        algebraMap ℚ_[5] Kbar c * (frobLift^[j]) ζ₀ := by
      intro j; induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, map_mul,
          show frobLift (algebraMap ℚ_[5] Kbar c) = algebraMap ℚ_[5] Kbar c from
            frobLift.commutes (algebraMap ℚ_[5] K5 c), ← Function.iterate_succ_apply' frobLift j]
    have hsum : ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j]) δ = -t := by
      simp_rw [δ, hfix_c, ← Finset.mul_sum]
      change algebraMap ℚ_[5] Kbar c * s₀ = -t
      rw [hrs₀, hrt, ← map_mul, ← map_neg]
      congr 1; dsimp [c]; exact div_mul_cancel₀ (-rt) hrs₀_ne
    rw [hsum, add_neg_cancel, norm_zero]; positivity

def W5 : WeierstrassCurve K5 :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 0 }

instance instIsEllipticW5 : W5.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  apply IsUnit.mk0
  have hΔ : W5.Δ = (-64 : K5) := by
    simp [W5, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]; norm_num

abbrev W5Pt : Type := (W5.toAffine.baseChange Kbar).Point

lemma exists_w_in_unram (N : ℕ+) {z : Kbar} (hz : z ∈ unramField N) (hzn : ‖z‖ ≤ 1 / 5) :
    ∃ w : Kbar, w ∈ unramField N ∧ ‖w‖ ≤ ‖z‖ ^ 3 ∧ w = z ^ 3 + z * w ^ 2 := by
  have : CompleteSpace (unramField N) := FiniteDimensional.complete ℚ_[5] (unramField N)
  let seq : ℕ → unramField N := fun n =>
    Nat.rec 0 (fun _ w => ⟨z, hz⟩ ^ 3 + ⟨z, hz⟩ * w ^ 2) n
  have hnorm_sub (x : unramField N) : ‖x‖ = ‖x.1‖ := rfl
  have hbd : ∀ n : ℕ, ‖(seq n).1‖ ≤ ‖z‖ ^ 3 := by
    intro n; induction n with
    | zero => change ‖(0 : Kbar)‖ ≤ ‖z‖ ^ 3; rw [norm_zero]; positivity
    | succ n ih =>
      change ‖z ^ 3 + z * (seq n).1 ^ 2‖ ≤ ‖z‖ ^ 3
      refine le_trans (ultra_add _ _) (max_le (by rw [norm_pow]) ?_)
      rw [norm_mul, norm_pow]
      have hz1 : ‖z‖ ≤ 1 := by linarith
      calc ‖z‖ * ‖(seq n).1‖ ^ 2 ≤ ‖z‖ * (‖z‖ ^ 3) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ih 2) (norm_nonneg _)
        _ = ‖z‖ ^ 4 * ‖z‖ ^ 3 := by ring
        _ ≤ 1 * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz1) (by positivity)
        _ = ‖z‖ ^ 3 := one_mul _
  have hstep : ∀ n : ℕ, ‖(seq (n + 1)).1 - (seq n).1‖ ≤ (1 / 25 : ℝ) ^ n * ‖z‖ ^ 3 := by
    intro n; induction n with
    | zero =>
      simp only [pow_zero, one_mul, Nat.zero_add]
      change ‖(seq 1).1 - 0‖ ≤ ‖z‖ ^ 3; rw [sub_zero]; exact hbd 1
    | succ n ih =>
      have hdiff : (seq (n + 2)).1 - (seq (n + 1)).1 =
          z * ((seq (n + 1)).1 + (seq n).1) * ((seq (n + 1)).1 - (seq n).1) := by
        change (z ^ 3 + z * (seq (n + 1)).1 ^ 2) - (z ^ 3 + z * (seq n).1 ^ 2) = _; ring
      rw [hdiff, norm_mul, norm_mul]
      have hz3_le : ‖z‖ ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hzn 3
      have hsum : ‖(seq (n + 1)).1 + (seq n).1‖ ≤ (1 / 5 : ℝ) ^ 3 :=
        le_trans (ultra_add _ _) (max_le (le_trans (hbd (n + 1)) hz3_le)
          (le_trans (hbd n) hz3_le))
      have hfac : ‖z‖ * ‖(seq (n + 1)).1 + (seq n).1‖ ≤ 1 / 25 :=
        calc ‖z‖ * ‖(seq (n + 1)).1 + (seq n).1‖
            ≤ (1 / 5) * (1 / 5) ^ 3 := mul_le_mul hzn hsum (norm_nonneg _) (by norm_num)
          _ ≤ 1 / 25 := by norm_num
      calc ‖z‖ * ‖(seq (n + 1)).1 + (seq n).1‖ * ‖(seq (n + 1)).1 - (seq n).1‖
          ≤ (1 / 25) * ((1 / 25) ^ n * ‖z‖ ^ 3) :=
            mul_le_mul hfac ih (norm_nonneg _) (by norm_num)
        _ = (1 / 25 : ℝ) ^ (n + 1) * ‖z‖ ^ 3 := by ring
  have hcau : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 25) (‖z‖ ^ 3) (by norm_num) (fun n => by
      have hn1 : dist (seq n) (seq (n + 1)) = ‖(seq (n + 1)).1 - (seq n).1‖ := dist_eq_norm' _ _
      rw [hn1, mul_comm]
      exact hstep n)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have hw_val : Filter.Tendsto (fun n => (seq n).1) Filter.atTop (nhds w.1) :=
    (continuous_subtype_val.tendsto w).comp hw
  have hbd_w : ‖w.1‖ ≤ ‖z‖ ^ 3 :=
    le_of_tendsto (continuous_norm.tendsto w.1 |>.comp hw_val) (Filter.Eventually.of_forall hbd)
  have heq_w : w.1 = z ^ 3 + z * w.1 ^ 2 := by
    have hlhs : Filter.Tendsto (fun n => (seq (n + 1)).1) Filter.atTop (nhds w.1) :=
      hw_val.comp (Filter.tendsto_add_atTop_nat 1)
    have hrhs : Filter.Tendsto (fun n => z ^ 3 + z * (seq n).1 ^ 2) Filter.atTop
        (nhds (z ^ 3 + z * w.1 ^ 2)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hw_val.pow 2))
    exact tendsto_nhds_unique hlhs hrhs
  exact ⟨w.1, w.2, hbd_w, heq_w⟩

lemma w_unique {z w₁ w₂ : Kbar} (hz : ‖z‖ ≤ 1 / 5) (hw₁ : ‖w₁‖ ≤ 1 / 5) (hw₂ : ‖w₂‖ ≤ 1 / 5)
    (h₁ : w₁ = z ^ 3 + z * w₁ ^ 2) (h₂ : w₂ = z ^ 3 + z * w₂ ^ 2) : w₁ = w₂ := by
  have hdiff : w₁ - w₂ = z * (w₁ + w₂) * (w₁ - w₂) :=
    calc w₁ - w₂ = (z ^ 3 + z * w₁ ^ 2) - (z ^ 3 + z * w₂ ^ 2) := by rw [← h₁, ← h₂]
      _ = z * (w₁ + w₂) * (w₁ - w₂) := by ring
  have hnorm : ‖w₁ - w₂‖ ≤ (1 / 25 : ℝ) * ‖w₁ - w₂‖ := by
    conv_lhs => rw [hdiff]
    rw [norm_mul, norm_mul]
    have hs : ‖w₁ + w₂‖ ≤ 1 / 5 := le_trans (ultra_add _ _) (max_le hw₁ hw₂)
    calc ‖z‖ * ‖w₁ + w₂‖ * ‖w₁ - w₂‖
        ≤ (1 / 5) * (1 / 5) * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hz hs (norm_nonneg _) (by norm_num))
            (norm_nonneg _)
      _ = (1 / 25) * ‖w₁ - w₂‖ := by ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

lemma w_norm_le_cube {z w : Kbar} (hz : ‖z‖ ≤ 1 / 5) (hw : ‖w‖ ≤ 1 / 5)
    (h : w = z ^ 3 + z * w ^ 2) : ‖w‖ = ‖z‖ ^ 3 := by
  by_cases hw0 : w = 0
  · subst hw0
    have hz3 : z ^ 3 = 0 := by simpa using h.symm
    have hz0 : z = 0 := eq_zero_of_pow_eq_zero hz3
    simp [hz0]
  · have hlt : ‖z * w ^ 2‖ < ‖w‖ := by
      rw [norm_mul, norm_pow, sq, ← mul_assoc]
      have hzw : ‖z‖ * ‖w‖ ≤ 1 / 25 :=
        calc ‖z‖ * ‖w‖ ≤ (1 / 5) * (1 / 5) := mul_le_mul hz hw (norm_nonneg _) (by norm_num)
          _ = 1 / 25 := by norm_num
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      nlinarith
    have heq : z ^ 3 = w + -(z * w ^ 2) := by linear_combination -h
    have := congrArg norm heq
    rw [norm_pow, ultra_eq_of_lt (by rwa [norm_neg])] at this
    exact this.symm

def HasFG (z : Kbar) : Prop :=
  ‖z‖ ≤ 1 / 5 ∧ ∃ w : Kbar, ‖w‖ ≤ 1 / 5 ∧ w = z ^ 3 + z * w ^ 2

noncomputable def wOf {z : Kbar} (h : HasFG z) : Kbar := h.2.choose

lemma wOf_le {z : Kbar} (h : HasFG z) : ‖wOf h‖ ≤ 1 / 5 := h.2.choose_spec.1
lemma wOf_eq {z : Kbar} (h : HasFG z) : wOf h = z ^ 3 + z * (wOf h) ^ 2 := h.2.choose_spec.2
lemma wOf_norm {z : Kbar} (h : HasFG z) : ‖wOf h‖ = ‖z‖ ^ 3 :=
  w_norm_le_cube h.1 (wOf_le h) (wOf_eq h)

lemma wOf_eq_zero_iff {z : Kbar} (h : HasFG z) : wOf h = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, wOf_norm h, pow_eq_zero_iff (by norm_num : 3 ≠ 0), norm_eq_zero]

lemma hasFG_unram (N : ℕ+) {z : Kbar} (hz : z ∈ unramField N) (hzn : ‖z‖ ≤ 1 / 5) : HasFG z := by
  obtain ⟨w, _, hwb, hwe⟩ := exists_w_in_unram N hz hzn
  refine ⟨hzn, w, le_trans hwb ?_, hwe⟩
  calc ‖z‖ ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hzn 3
    _ ≤ 1 / 5 := by norm_num

lemma hasFG_zero : HasFG 0 := ⟨by simp, 0, by simp, by ring⟩
lemma hasFG_neg {z : Kbar} (h : HasFG z) : HasFG (-z) :=
  ⟨by simpa using h.1, -wOf h, by simpa using wOf_le h, by
    have := wOf_eq h; linear_combination -this⟩

lemma wOf_neg {z : Kbar} (h : HasFG z) : wOf (hasFG_neg h) = -wOf h :=
  w_unique (by simpa using h.1) (wOf_le _) (by simpa using wOf_le h) (wOf_eq _)
    (by have := wOf_eq h; linear_combination -this)

lemma hasFG_gal (g : AbsGal5) {z : Kbar} (h : HasFG z) : HasFG (g z) :=
  ⟨by rw [norm_gal_eq]; exact h.1, g (wOf h), by rw [norm_gal_eq]; exact wOf_le h, by
    simpa [map_add, map_mul, map_pow] using congrArg g (wOf_eq h)⟩

lemma wOf_gal (g : AbsGal5) {z : Kbar} (h : HasFG z) : wOf (hasFG_gal g h) = g (wOf h) :=
  w_unique (by rw [norm_gal_eq]; exact h.1) (wOf_le _) (by rw [norm_gal_eq]; exact wOf_le h)
    (wOf_eq _) (by simpa [map_add, map_mul, map_pow] using congrArg g (wOf_eq h))

lemma wOf_sub_le {z₁ z₂ : Kbar} (h₁ : HasFG z₁) (h₂ : HasFG z₂) :
    ‖wOf h₂ - wOf h₁‖ ≤ (max ‖z₁‖ ‖z₂‖) ^ 2 * ‖z₂ - z₁‖ := by
  set M := max ‖z₁‖ ‖z₂‖
  have hM : M ≤ 1 / 5 := max_le h₁.1 h₂.1
  have hM0 : 0 ≤ M := le_trans (norm_nonneg z₁) (le_max_left _ _)
  have hid : (wOf h₂ - wOf h₁) * (1 - z₁ * (wOf h₂ + wOf h₁)) =
      (z₂ - z₁) * (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + (wOf h₂) ^ 2) := by
    have e1 := wOf_eq h₁; have e2 := wOf_eq h₂
    linear_combination e2 - e1
  have hunit : ‖1 - z₁ * (wOf h₂ + wOf h₁)‖ = 1 := by
    rw [sub_eq_add_neg, ultra_eq_of_lt, norm_one]
    rw [norm_neg, norm_one, norm_mul]
    have hw : ‖wOf h₂ + wOf h₁‖ ≤ (1 / 5) ^ 3 :=
      le_trans (ultra_add _ _) (max_le
        (by rw [wOf_norm]; exact pow_le_pow_left₀ (norm_nonneg _) h₂.1 3)
        (by rw [wOf_norm]; exact pow_le_pow_left₀ (norm_nonneg _) h₁.1 3))
    calc ‖z₁‖ * ‖wOf h₂ + wOf h₁‖ ≤ (1 / 5) * (1 / 5) ^ 3 :=
          mul_le_mul h₁.1 hw (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  have hq : ‖z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + (wOf h₂) ^ 2‖ ≤ M ^ 2 := by
    have hz1 : ‖z₁‖ ≤ M := le_max_left _ _
    have hz2 : ‖z₂‖ ≤ M := le_max_right _ _
    have h1 : ‖z₂ ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz2 2
    have h2 : ‖z₂ * z₁‖ ≤ M ^ 2 := by rw [norm_mul, sq]; exact mul_le_mul hz2 hz1 (norm_nonneg _) hM0
    have h3 : ‖z₁ ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz1 2
    have h4 : ‖(wOf h₂) ^ 2‖ ≤ M ^ 2 := by
      rw [norm_pow, wOf_norm]
      have hM1 : M ≤ 1 := by linarith
      calc (‖z₂‖ ^ 3) ^ 2 ≤ (M ^ 3) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz2 3) 2
        _ = M ^ 4 * M ^ 2 := by ring
        _ ≤ 1 * M ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ hM0 hM1) (by positivity)
        _ = M ^ 2 := one_mul _
    exact le_trans (ultra_add _ _) (max_le
      (le_trans (ultra_add _ _) (max_le (le_trans (ultra_add _ _) (max_le h1 h2)) h3)) h4)
  have := congrArg norm hid
  rw [norm_mul, hunit, mul_one, norm_mul, mul_comm ‖z₂ - z₁‖] at this
  rw [this]
  exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

lemma w5_nonsingular {x y : Kbar} (heq : y ^ 2 = x ^ 3 + x) :
    (W5.toAffine.baseChange Kbar).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [W5, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_one]
  refine ⟨by linear_combination heq, ?_⟩
  by_cases hy : y = 0
  · left
    intro hx
    have h1 : (3 : Kbar) * x ^ 2 + 1 = 0 := by linear_combination -hx
    have h2 : x ^ 3 + x = 0 := by rw [← heq, hy, zero_pow (by norm_num)]
    have : (2 : Kbar) * x = 0 := by linear_combination 3 * h2 - x * h1
    have hx0 : x = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
    simp [hx0] at h1
  · right
    intro h2y
    have : (2 : Kbar) * y = 0 := by linear_combination h2y
    exact hy ((mul_eq_zero.mp this).resolve_left (by norm_num))

noncomputable def fgPt {z : Kbar} (h : HasFG z) : W5Pt :=
  if hz : z = 0 then 0
  else
    have hw : wOf h ≠ 0 := (wOf_eq_zero_iff h).not.mpr hz
    WeierstrassCurve.Affine.Point.some (x := z / wOf h) (y := -1 / wOf h)
      (w5_nonsingular (by
        have he := wOf_eq h
        field_simp
        linear_combination he))

lemma fgPt_ext {z₁ z₂ : Kbar} {h₁ : HasFG z₁} {h₂ : HasFG z₂} (hz : z₁ = z₂) :
    fgPt h₁ = fgPt h₂ := by
  subst hz
  have hw : wOf h₁ = wOf h₂ := w_unique h₁.1 (wOf_le h₁) (wOf_le h₂) (wOf_eq h₁) (wOf_eq h₂)
  unfold fgPt
  split_ifs with h0
  · rfl
  · simp [hw]

lemma fgPt_inj {z₁ z₂ : Kbar} {h₁ : HasFG z₁} {h₂ : HasFG z₂} (heq : fgPt h₁ = fgPt h₂) :
    z₁ = z₂ := by
  unfold fgPt at heq
  by_cases hz1 : z₁ = 0 <;> by_cases hz2 : z₂ = 0
  · rw [hz1, hz2]
  · simp only [dif_pos hz1, dif_neg hz2] at heq; cases heq
  · simp only [dif_neg hz1, dif_pos hz2] at heq; cases heq
  · simp only [dif_neg hz1, dif_neg hz2, WeierstrassCurve.Affine.Point.some.injEq] at heq
    have hw1 : wOf h₁ ≠ 0 := (wOf_eq_zero_iff h₁).not.mpr hz1
    have hw2 : wOf h₂ ≠ 0 := (wOf_eq_zero_iff h₂).not.mpr hz2
    have hweq : wOf h₁ = wOf h₂ := by
      have := heq.2; field_simp at this; exact neg_inj.mp this.symm
    have hxeq := heq.1; rw [hweq] at hxeq
    exact (div_left_inj' hw2).mp hxeq

lemma fgPt_neg {z : Kbar} (h : HasFG z) : -fgPt h = fgPt (hasFG_neg h) := by
  unfold fgPt
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    simp only [dif_neg hz, dif_neg hnz, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    have hw : wOf h ≠ 0 := (wOf_eq_zero_iff h).not.mpr hz
    rw [wOf_neg h]
    refine ⟨by field_simp, ?_⟩
    simp only [WeierstrassCurve.Affine.negY, W5, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_zero]
    field_simp; ring

lemma fgPt_gal (g : AbsGal5) {z : Kbar} (h : HasFG z) :
    WeierstrassCurve.Affine.Point.map g.toAlgHom (fgPt h) = fgPt (hasFG_gal g h) := by
  unfold fgPt
  by_cases hz : z = 0
  · simp [hz]
  · have hgz : g z ≠ 0 := fun h0 => hz (g.injective (by simpa using h0))
    simp only [dif_neg hz, dif_neg hgz, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    rw [wOf_gal g h]
    simp [map_div₀, map_neg, map_one]

noncomputable def fgSlope {z₁ z₂ : Kbar} (h₁ : HasFG z₁) (h₂ : HasFG z₂) : Kbar :=
  if z₁ = z₂ then (3 * z₁ ^ 2 + (wOf h₁) ^ 2) / (1 - 2 * z₁ * wOf h₁)
  else (wOf h₂ - wOf h₁) / (z₂ - z₁)

lemma fgSlope_norm_le {z₁ z₂ : Kbar} (h₁ : HasFG z₁) (h₂ : HasFG z₂) :
    ‖fgSlope h₁ h₂‖ ≤ (max ‖z₁‖ ‖z₂‖) ^ 2 := by
  set M := max ‖z₁‖ ‖z₂‖
  have hM : M ≤ 1 / 5 := max_le h₁.1 h₂.1
  unfold fgSlope
  split_ifs with heq
  · have hden : ‖1 - 2 * z₁ * wOf h₁‖ = 1 := by
      rw [sub_eq_add_neg, ultra_eq_of_lt, norm_one]
      rw [norm_neg, norm_one, norm_mul, norm_mul, wOf_norm]
      have h2 : ‖(2 : Kbar)‖ ≤ 1 := norm_nat_le_one 2
      have hzw : ‖z₁‖ * ‖z₁‖ ^ 3 ≤ (1 / 5) ^ 4 := by
        calc ‖z₁‖ * ‖z₁‖ ^ 3 = ‖z₁‖ ^ 4 := by ring
          _ ≤ (1 / 5) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h₁.1 4
      calc ‖(2 : Kbar)‖ * ‖z₁‖ * ‖z₁‖ ^ 3 ≤ 1 * (1 / 5) ^ 4 := by
            rw [mul_assoc]; exact mul_le_mul h2 hzw (by positivity) zero_le_one
        _ < 1 := by norm_num
    rw [norm_div, hden, div_one]
    have hz1 : ‖z₁‖ ≤ M := le_max_left _ _
    refine le_trans (ultra_add _ _) (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      calc ‖(3 : Kbar)‖ * ‖z₁‖ ^ 2 ≤ 1 * M ^ 2 :=
            mul_le_mul (norm_nat_le_one 3) (pow_le_pow_left₀ (norm_nonneg _) hz1 2)
              (by positivity) zero_le_one
        _ = M ^ 2 := one_mul _
    · rw [norm_pow, wOf_norm]
      calc (‖z₁‖ ^ 3) ^ 2 = ‖z₁‖ ^ 4 * ‖z₁‖ ^ 2 := by ring
        _ ≤ 1 * M ^ 2 := mul_le_mul (pow_le_one₀ (norm_nonneg _) (by linarith [h₁.1]))
            (pow_le_pow_left₀ (norm_nonneg _) hz1 2) (by positivity) zero_le_one
        _ = M ^ 2 := one_mul _
  · rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq)))).mpr (wOf_sub_le h₁ h₂)

noncomputable def fgAdd {z₁ z₂ : Kbar} (h₁ : HasFG z₁) (h₂ : HasFG z₂) : Kbar :=
  let lam := fgSlope h₁ h₂
  let nu := wOf h₁ - lam * z₁
  z₁ + z₂ + 2 * lam * nu / (1 + lam ^ 2)

lemma fgAdd_approx {z₁ z₂ : Kbar} (h₁ : HasFG z₁) (h₂ : HasFG z₂) :
    ‖fgAdd h₁ h₂ - (z₁ + z₂)‖ ≤ (max ‖z₁‖ ‖z₂‖) ^ 5 ∧
      ‖fgAdd h₁ h₂ - (z₁ + z₂)‖ ≤ (1 / 5 : ℝ) ^ 4 * ‖z₂‖ := by
  set M := max ‖z₁‖ ‖z₂‖
  have hM : M ≤ 1 / 5 := max_le h₁.1 h₂.1
  have hM0 : 0 ≤ M := le_trans (norm_nonneg z₁) (le_max_left _ _)
  set lam := fgSlope h₁ h₂
  set nu := wOf h₁ - lam * z₁
  have hlam : ‖lam‖ ≤ M ^ 2 := fgSlope_norm_le h₁ h₂
  have hden : ‖1 + lam ^ 2‖ = 1 := by
    rw [ultra_eq_of_lt, norm_one]
    rw [norm_one, norm_pow]
    calc ‖lam‖ ^ 2 ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlam 2
      _ ≤ ((1 / 5 : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hM0 hM 2) 2
      _ < 1 := by norm_num
  have hnuM : ‖nu‖ ≤ M ^ 3 := by
    refine le_trans (ultra_sub _ _) (max_le ?_ ?_)
    · rw [wOf_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 3
    · rw [norm_mul]
      calc ‖lam‖ * ‖z₁‖ ≤ M ^ 2 * M := mul_le_mul hlam (le_max_left _ _) (norm_nonneg _) (by positivity)
        _ = M ^ 3 := by ring
  have hnu2 : nu = wOf h₂ - lam * z₂ := by
    dsimp [nu, lam, fgSlope]
    split_ifs with heq
    · have hw : wOf h₁ = wOf h₂ :=
        w_unique h₁.1 (wOf_le h₁) (heq ▸ wOf_le h₂) (wOf_eq h₁) (heq ▸ wOf_eq h₂)
      exact congrArg₂ (· - ·) hw (congrArg (_ * ·) heq)
    · have hne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      field_simp; ring
  have hnu_z2 : ‖nu‖ ≤ M ^ 2 * ‖z₂‖ := by
    rw [hnu2]
    refine le_trans (ultra_sub _ _) (max_le ?_ ?_)
    · rw [wOf_norm]
      calc ‖z₂‖ ^ 3 = ‖z₂‖ ^ 2 * ‖z₂‖ := by ring
        _ ≤ M ^ 2 * ‖z₂‖ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
  have herr : ‖fgAdd h₁ h₂ - (z₁ + z₂)‖ = ‖(2 : Kbar)‖ * ‖lam‖ * ‖nu‖ := by
    have : fgAdd h₁ h₂ - (z₁ + z₂) = 2 * lam * nu / (1 + lam ^ 2) := by dsimp [fgAdd]; ring
    rw [this, norm_div, hden, div_one, norm_mul, norm_mul]
  have h2 : ‖(2 : Kbar)‖ ≤ 1 := norm_nat_le_one 2
  rw [herr]
  refine ⟨?_, ?_⟩
  · calc ‖(2 : Kbar)‖ * ‖lam‖ * ‖nu‖
        ≤ 1 * M ^ 2 * M ^ 3 := mul_le_mul (mul_le_mul h2 hlam (norm_nonneg _) zero_le_one)
            hnuM (norm_nonneg _) (by positivity)
      _ = M ^ 5 := by ring
  · have hM2 : M ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hM0 hM 2
    calc ‖(2 : Kbar)‖ * ‖lam‖ * ‖nu‖
        ≤ 1 * (1 / 5) ^ 2 * ((1 / 5) ^ 2 * ‖z₂‖) :=
          mul_le_mul (mul_le_mul h2 (le_trans hlam hM2) (norm_nonneg _) zero_le_one)
            (le_trans hnu_z2 (mul_le_mul_of_nonneg_right hM2 (norm_nonneg _)))
            (norm_nonneg _) (by norm_num)
      _ = (1 / 5 : ℝ) ^ 4 * ‖z₂‖ := by ring

lemma hasFG_fgAdd {z₁ z₂ : Kbar} (h₁ : HasFG z₁) (h₂ : HasFG z₂) :
    HasFG (fgAdd h₁ h₂) ∧ ‖fgAdd h₁ h₂‖ ≤ max ‖z₁‖ ‖z₂‖ ∧
      wOf h₁ - fgSlope h₁ h₂ * z₁ - fgSlope h₁ h₂ * fgAdd h₁ h₂ =
        -(fgAdd h₁ h₂ ^ 3 + fgAdd h₁ h₂ *
          (fgSlope h₁ h₂ * (-fgAdd h₁ h₂) + (wOf h₁ - fgSlope h₁ h₂ * z₁)) ^ 2) ∧
      (1 + fgSlope h₁ h₂ ^ 2) * z₁ * z₂ * (-fgAdd h₁ h₂) = wOf h₁ - fgSlope h₁ h₂ * z₁ := by
  set M := max ‖z₁‖ ‖z₂‖
  have hM : M ≤ 1 / 5 := max_le h₁.1 h₂.1
  have hM0 : 0 ≤ M := le_trans (norm_nonneg z₁) (le_max_left _ _)
  set lam := fgSlope h₁ h₂
  set nu := wOf h₁ - lam * z₁
  set z₃ := fgAdd h₁ h₂
  have hz3M : ‖z₃‖ ≤ M := by
    have : z₃ = (z₁ + z₂) + (z₃ - (z₁ + z₂)) := by ring
    rw [this]
    refine le_trans (ultra_add _ _) (max_le
      (le_trans (ultra_add _ _) (max_le (le_max_left _ _) (le_max_right _ _))) ?_)
    calc ‖z₃ - (z₁ + z₂)‖ ≤ M ^ 5 := (fgAdd_approx h₁ h₂).1
      _ = M ^ 4 * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (pow_le_one₀ hM0 (by linarith)) hM0
      _ = M := one_mul _
  have hlam : ‖lam‖ ≤ M ^ 2 := fgSlope_norm_le h₁ h₂
  have h1lam : 1 + lam ^ 2 ≠ 0 := by
    intro h0
    have h1 : ‖lam‖ ^ 2 = 1 := by
      rw [← norm_pow, show lam ^ 2 = -1 from eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    have hlt : ‖lam‖ ^ 2 < 1 :=
      calc ‖lam‖ ^ 2 ≤ ((1 / 5 : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (le_trans hlam (pow_le_pow_left₀ hM0 hM 2)) 2
        _ < 1 := by norm_num
    linarith
  let cub : Kbar[X] :=
    C (1 + lam ^ 2) * X ^ 3 + C (2 * lam * nu) * X ^ 2 + C (nu ^ 2 - lam) * X - C nu
  have hcub_ev : ∀ z : Kbar, cub.eval z = z ^ 3 + z * (lam * z + nu) ^ 2 - (lam * z + nu) := by
    intro z; simp [cub]; ring
  have hfac : cub = C (1 + lam ^ 2) * (X - C z₁) * (X - C z₂) * (X - C (-z₃)) := by
    have hr1 : cub.eval z₁ = 0 := by
      rw [hcub_ev, show lam * z₁ + nu = wOf h₁ from by dsimp [nu]; ring]
      exact sub_eq_zero.mpr (wOf_eq h₁).symm
    obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr hr1
    have hq2 : (X - C z₂) ∣ q₁ := by
      rw [dvd_iff_isRoot, IsRoot.def]
      by_cases h12 : z₁ = z₂
      · subst h12
        have hd1 := congrArg (fun p => (derivative p).eval z₁) hq₁
        simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
          one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
          add_zero] at hd1
        rw [← hd1]
        have hcd : (derivative cub).eval z₁ =
            3 * z₁ ^ 2 + (wOf h₁) ^ 2 - lam * (1 - 2 * z₁ * wOf h₁) := by
          have hwnu : nu = wOf h₁ - lam * z₁ := rfl
          have hdc : derivative cub =
              C (1 + lam ^ 2) * (C 3 * X ^ 2) + C (2 * lam * nu) * (C 2 * X) + C (nu ^ 2 - lam) := by
            dsimp only [cub]
            simp only [derivative_sub, derivative_add, derivative_C_mul, derivative_X_pow,
              derivative_X, derivative_C, Nat.cast_ofNat, mul_one, sub_zero]
            norm_num
          rw [hdc]
          simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, hwnu]
          ring
        have hlm : lam = (3 * z₁ ^ 2 + (wOf h₁) ^ 2) / (1 - 2 * z₁ * wOf h₁) := by
          simp [lam, fgSlope]
        have h12z : 1 - 2 * z₁ * wOf h₁ ≠ 0 := by
          intro h0
          have h1 : ‖2 * z₁ * wOf h₁‖ = 1 := by
            rw [show 2 * z₁ * wOf h₁ = 1 from (sub_eq_zero.mp h0).symm, norm_one]
          rw [norm_mul, norm_mul, wOf_norm] at h1
          have hlt : ‖(2 : Kbar)‖ * ‖z₁‖ * ‖z₁‖ ^ 3 < 1 :=
            calc ‖(2 : Kbar)‖ * ‖z₁‖ * ‖z₁‖ ^ 3
                ≤ 1 * (1 / 5) * (1 / 5) ^ 3 := mul_le_mul
                    (mul_le_mul (norm_nat_le_one 2) h₁.1 (norm_nonneg _) zero_le_one)
                    (pow_le_pow_left₀ (norm_nonneg _) h₁.1 3) (by positivity) (by norm_num)
              _ < 1 := by norm_num
          linarith
        rw [hcd, hlm, div_mul_cancel₀ _ h12z, sub_self]
      · have hr2 : cub.eval z₂ = 0 := by
          have hnu2 : lam * z₂ + nu = wOf h₂ := by
            dsimp [nu, lam, fgSlope]; rw [if_neg h12]
            have : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
            field_simp; ring
          rw [hcub_ev, hnu2]; exact sub_eq_zero.mpr (wOf_eq h₂).symm
        rw [hq₁, eval_mul, eval_sub, eval_X, eval_C] at hr2
        exact (mul_eq_zero.mp hr2).resolve_left (sub_ne_zero.mpr (Ne.symm h12))
    obtain ⟨q₂, hq₂⟩ := hq2
    rw [hq₂] at hq₁
    have hdeg_cub : cub.natDegree = 3 := by
      have hc3 : cub.coeff 3 = 1 + lam ^ 2 := by
        dsimp only [cub]
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        norm_num
      have hle : cub.natDegree ≤ 3 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        dsimp only [cub]
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp
      have hge : 3 ≤ cub.natDegree := le_natDegree_of_ne_zero (hc3 ▸ h1lam)
      omega
    have hq2_ne : q₂ ≠ 0 := fun h0 => by simp [h0] at hq₁; rw [hq₁] at hdeg_cub; simp at hdeg_cub
    have hdeg_q2 : q₂.natDegree = 1 := by
      have h1 := congrArg natDegree hq₁
      rw [hdeg_cub, natDegree_mul (X_sub_C_ne_zero z₁) (mul_ne_zero (X_sub_C_ne_zero z₂) hq2_ne),
        natDegree_mul (X_sub_C_ne_zero z₂) hq2_ne, natDegree_X_sub_C, natDegree_X_sub_C] at h1
      omega
    have hq2_eq : q₂ = C (q₂.coeff 1) * X + C (q₂.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_q2.le
    have hexpand : ∀ a b : Kbar, (X - C z₁) * ((X - C z₂) * (C a * X + C b)) =
        C a * X ^ 3 + C (b - (z₁ + z₂) * a) * X ^ 2 +
          C (z₁ * z₂ * a - (z₁ + z₂) * b) * X + C (z₁ * z₂ * b) := by
      intro a b; simp only [map_sub, map_add, map_mul]; ring
    have hc3 : q₂.coeff 1 = 1 + lam ^ 2 := by
      have h := congrArg (fun p => p.coeff 3) hq₁
      rw [hq2_eq, hexpand] at h
      dsimp only [cub] at h
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
      norm_num at h
      exact h.symm
    have hc2 : q₂.coeff 0 = (1 + lam ^ 2) * z₃ := by
      have h := congrArg (fun p => p.coeff 2) hq₁
      rw [hq2_eq, hc3, hexpand] at h
      dsimp only [cub] at h
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
      norm_num at h
      have hz3d : (1 + lam ^ 2) * z₃ = (z₁ + z₂) * (1 + lam ^ 2) + 2 * lam * nu := by
        have hz3eq : z₃ = z₁ + z₂ + 2 * lam * nu / (1 + lam ^ 2) := rfl
        rw [hz3eq, mul_add, mul_div_cancel₀ _ h1lam]; ring
      linear_combination -hz3d - h
    rw [hq₁, hq2_eq, hc3, hc2]; simp only [map_mul, map_neg]; ring
  have hr3 : z₃ ^ 3 + z₃ * (lam * (-z₃) + nu) ^ 2 + (lam * (-z₃) + nu) = 0 := by
    have h0 : cub.eval (-z₃) = 0 := by rw [hfac]; simp
    rw [hcub_ev] at h0; linear_combination -h0
  have hvieta0 : (1 + lam ^ 2) * z₁ * z₂ * (-z₃) = nu := by
    have := congrArg (fun p => p.eval 0) hfac
    simp only [cub, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, zero_sub,
      mul_neg] at this
    linear_combination this
  let w₃ : Kbar := -(lam * (-z₃) + nu)
  have hw3_le : ‖w₃‖ ≤ 1 / 5 := by
    rw [norm_neg]
    have hnu : ‖nu‖ ≤ M ^ 3 := le_trans (ultra_sub _ _) (max_le
      (by rw [wOf_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 3)
      (by
        rw [norm_mul]
        have hstep := mul_le_mul hlam (le_max_left ‖z₁‖ ‖z₂‖) (norm_nonneg z₁) (by positivity)
        linarith [show M ^ 2 * M = M ^ 3 from by ring]))
    have hlz : ‖lam * (-z₃)‖ ≤ M ^ 3 := by
      rw [norm_mul, norm_neg]
      calc ‖lam‖ * ‖z₃‖ ≤ M ^ 2 * M := mul_le_mul hlam hz3M (norm_nonneg _) (by positivity)
        _ = M ^ 3 := by ring
    exact le_trans (le_trans (ultra_add _ _) (max_le hlz hnu))
      (le_trans (pow_le_pow_left₀ hM0 hM 3) (by norm_num))
  have hw3_eq : w₃ = z₃ ^ 3 + z₃ * w₃ ^ 2 := by dsimp [w₃]; linear_combination -hr3
  exact ⟨⟨le_trans hz3M hM, w₃, hw3_le, hw3_eq⟩, hz3M, by linear_combination hr3, hvieta0⟩

lemma fgPt_add {z₁ z₂ : Kbar} (h₁ : HasFG z₁) (h₂ : HasFG z₂) :
    fgPt h₁ + fgPt h₂ = fgPt (hasFG_fgAdd h₁ h₂).1 := by
  obtain ⟨h₃, hz3M, hr3, hvieta0⟩ := hasFG_fgAdd h₁ h₂
  set lam := fgSlope h₁ h₂
  set nu := wOf h₁ - lam * z₁
  set z₃ := fgAdd h₁ h₂
  have hnu2 : wOf h₂ = lam * z₂ + nu := by
    dsimp [nu, lam, fgSlope]
    split_ifs with heq
    · subst heq
      rw [w_unique h₁.1 (wOf_le h₁) (wOf_le h₂) (wOf_eq h₁) (wOf_eq h₂)]; ring
    · have : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      field_simp; ring
  have hw3 : wOf h₃ = -(lam * (-z₃) + nu) := by
    refine w_unique h₃.1 (wOf_le h₃) ?_ (wOf_eq h₃) (by linear_combination -hr3)
    have hM : max ‖z₁‖ ‖z₂‖ ≤ 1 / 5 := max_le h₁.1 h₂.1
    have hlam : ‖lam‖ ≤ (1 / 5) ^ 2 :=
      le_trans (fgSlope_norm_le h₁ h₂)
        (pow_le_pow_left₀ (le_trans (norm_nonneg z₁) (le_max_left _ _)) hM 2)
    rw [norm_neg]
    refine le_trans (ultra_add _ _) (max_le ?_ ?_)
    · rw [norm_mul, norm_neg]
      calc ‖lam‖ * ‖z₃‖ ≤ (1 / 5) ^ 2 * (1 / 5) := mul_le_mul hlam h₃.1 (norm_nonneg _) (by norm_num)
        _ ≤ 1 / 5 := by norm_num
    · refine le_trans (ultra_sub _ _) (max_le (wOf_le h₁) ?_)
      rw [norm_mul]
      calc ‖lam‖ * ‖z₁‖ ≤ (1 / 5) ^ 2 * (1 / 5) := mul_le_mul hlam h₁.1 (norm_nonneg _) (by norm_num)
        _ ≤ 1 / 5 := by norm_num
  by_cases hz1 : z₁ = 0
  · have hw1 : wOf h₁ = 0 := (wOf_eq_zero_iff h₁).mpr hz1
    have hnu0 : nu = 0 := by show wOf h₁ - lam * z₁ = 0; rw [hw1, hz1]; ring
    have hz32 : z₃ = z₂ := by show z₁ + z₂ + 2 * lam * nu / (1 + lam ^ 2) = z₂; rw [hnu0, hz1]; ring
    have hp1 : fgPt h₁ = 0 := by simp [fgPt, hz1]
    rw [hp1, zero_add]; exact fgPt_ext hz32.symm
  · by_cases hz2 : z₂ = 0
    · have hnu0 : nu = 0 := by rw [← hvieta0, hz2]; ring
      have hz31 : z₃ = z₁ := by show z₁ + z₂ + 2 * lam * nu / (1 + lam ^ 2) = z₁; rw [hnu0, hz2]; ring
      have hp2 : fgPt h₂ = 0 := by simp [fgPt, hz2]
      rw [hp2, add_zero]; exact fgPt_ext hz31.symm
    · by_cases hz3 : z₃ = 0
      · have hnu0 : nu = 0 := by rw [← hvieta0, hz3]; ring
        have hz12 : z₁ + z₂ = 0 := by
          have hz30 : z₁ + z₂ + 2 * lam * nu / (1 + lam ^ 2) = 0 := hz3
          rw [hnu0] at hz30; linear_combination hz30
        have hz21 : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hz12
        have hp2 : fgPt h₂ = -fgPt h₁ := by
          rw [fgPt_neg]; exact fgPt_ext hz21
        have hp3 : fgPt h₃ = 0 := by simp [fgPt, hz3]
        rw [hp2, hp3, add_neg_cancel]
      ·
        have h1lam : 1 + lam ^ 2 ≠ 0 := by
          intro h0
          have h1 : ‖lam‖ ^ 2 = 1 := by
            rw [← norm_pow, show lam ^ 2 = -1 from eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
          have hlt : ‖lam‖ ^ 2 < 1 := by
            have := le_trans (fgSlope_norm_le h₁ h₂)
              (pow_le_pow_left₀ (le_trans (norm_nonneg z₁) (le_max_left _ _)) (max_le h₁.1 h₂.1) 2)
            nlinarith [norm_nonneg lam]
          linarith
        have hnu_ne : nu ≠ 0 := by
          rw [← hvieta0]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1lam hz1) hz2) (neg_ne_zero.mpr hz3)
        have hw1 : wOf h₁ ≠ 0 := (wOf_eq_zero_iff h₁).not.mpr hz1
        have hw2 : wOf h₂ ≠ 0 := (wOf_eq_zero_iff h₂).not.mpr hz2
        have hw3_ne : wOf h₃ ≠ 0 := (wOf_eq_zero_iff h₃).not.mpr hz3
        set x₁ := z₁ / wOf h₁; set y₁ := -1 / wOf h₁
        set x₂ := z₂ / wOf h₂; set y₂ := -1 / wOf h₂
        set x₃ := z₃ / wOf h₃; set y₃ := -1 / wOf h₃
        have hw1_nu : wOf h₁ = lam * z₁ + nu := by dsimp [nu]; ring
        set s := lam / nu
        have hx3_eq : x₃ = s ^ 2 - x₁ - x₂ := by
          have hs_num : x₁ + x₂ + x₃ = s ^ 2 := by
            have hz3_def : (1 + lam ^ 2) * z₃ = (1 + lam ^ 2) * (z₁ + z₂) + 2 * lam * nu := by
              have hz3eq : z₃ = z₁ + z₂ + 2 * lam * nu / (1 + lam ^ 2) := rfl
              rw [hz3eq, mul_add, mul_div_cancel₀ _ h1lam]
            let xcub : Kbar[X] :=
              X ^ 3 - C (s ^ 2) * X ^ 2 + C (1 + 2 * lam / nu ^ 2) * X - C (1 / nu ^ 2)
            have hxcub_ev : ∀ x : Kbar, xcub.eval x = x ^ 3 + x - (s * x - 1 / nu) ^ 2 := by
              intro x; simp [xcub, s]; field_simp; ring
            have hline1 : s * x₁ - 1 / nu = y₁ := by
              dsimp [s, x₁, y₁]; field_simp; linear_combination -hw1_nu
            have hline2 : s * x₂ - 1 / nu = y₂ := by
              dsimp [s, x₂, y₂]; field_simp; linear_combination -hnu2
            have hline3 : s * x₃ - 1 / nu = -y₃ := by
              dsimp [s, x₃, y₃]; field_simp; linear_combination -hw3
            have hrx1 : xcub.eval x₁ = 0 := by
              rw [hxcub_ev, hline1]; dsimp [x₁, y₁]; have := wOf_eq h₁; field_simp; linear_combination -this
            have hrx2 : xcub.eval x₂ = 0 := by
              rw [hxcub_ev, hline2]; dsimp [x₂, y₂]; have := wOf_eq h₂; field_simp; linear_combination -this
            have hrx3 : xcub.eval x₃ = 0 := by
              rw [hxcub_ev, hline3, neg_sq]; dsimp [x₃, y₃]; have := wOf_eq h₃; field_simp; linear_combination -this
            have hprod_w : wOf h₁ * wOf h₂ * (-wOf h₃) = nu ^ 2 * (z₁ * z₂ * (-z₃)) := by
              have h1e : z₁ ^ 3 + z₁ * (lam * z₁ + nu) ^ 2 - (lam * z₁ + nu) = 0 := by
                rw [← hw1_nu]; linear_combination -(wOf_eq h₁)
              have hsym2 : (1 + lam ^ 2) * (z₁ * z₂ + z₁ * (-z₃) + z₂ * (-z₃)) = nu ^ 2 - lam := by
                have : z₁ * ((1 + lam ^ 2) * (z₁ * z₂ + z₁ * (-z₃) + z₂ * (-z₃)) - (nu ^ 2 - lam)) = 0 := by
                  linear_combination -h1e - z₁ ^ 2 * hz3_def + hvieta0
                exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz1)
              rw [hw1_nu, hnu2, show -wOf h₃ = lam * (-z₃) + nu from by rw [hw3, neg_neg]]
              have hcalc : (1 + lam ^ 2) *
                  ((lam * z₁ + nu) * (lam * z₂ + nu) * (lam * (-z₃) + nu) -
                    nu ^ 2 * (z₁ * z₂ * (-z₃))) = 0 := by
                linear_combination
                  (lam ^ 3 - nu ^ 2) * hvieta0 +
                  (lam ^ 2 * nu) * hsym2 -
                  (lam * nu ^ 2) * hz3_def
              exact sub_eq_zero.mp ((mul_eq_zero.mp hcalc).resolve_left h1lam)
            have hsym2 : (1 + lam ^ 2) * (z₁ * z₂ + z₁ * (-z₃) + z₂ * (-z₃)) = nu ^ 2 - lam := by
              have h1e : z₁ ^ 3 + z₁ * (lam * z₁ + nu) ^ 2 - (lam * z₁ + nu) = 0 := by
                rw [← hw1_nu]; linear_combination -(wOf_eq h₁)
              have : z₁ * ((1 + lam ^ 2) * (z₁ * z₂ + z₁ * (-z₃) + z₂ * (-z₃)) - (nu ^ 2 - lam)) = 0 := by
                linear_combination -h1e - z₁ ^ 2 * hz3_def + hvieta0
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz1)
            have hnum : (1 + lam ^ 2) *
                (z₁ * wOf h₂ * (-wOf h₃) + z₂ * wOf h₁ * (-wOf h₃) + (-z₃) * wOf h₁ * wOf h₂ -
                  lam ^ 2 * (z₁ * z₂ * (-z₃))) = 0 := by
              rw [hw1_nu, hnu2, show -wOf h₃ = lam * (-z₃) + nu from by rw [hw3, neg_neg]]
              linear_combination
                (2 * lam ^ 2) * hvieta0 + (2 * lam * nu) * hsym2 - (nu ^ 2) * hz3_def
            have hnum' : z₁ * wOf h₂ * (-wOf h₃) + z₂ * wOf h₁ * (-wOf h₃) + (-z₃) * wOf h₁ * wOf h₂ =
                lam ^ 2 * (z₁ * z₂ * (-z₃)) :=
              sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left h1lam)
            dsimp [x₁, x₂, x₃, s]
            have hsum_frac : z₁ / wOf h₁ + z₂ / wOf h₂ + z₃ / wOf h₃ =
                (z₁ * wOf h₂ * (-wOf h₃) + z₂ * wOf h₁ * (-wOf h₃) + (-z₃) * wOf h₁ * wOf h₂) /
                  (wOf h₁ * wOf h₂ * (-wOf h₃)) := by
              field_simp; ring
            rw [hsum_frac, hnum', hprod_w]
            have hzz : z₁ * z₂ * (-z₃) ≠ 0 :=
              mul_ne_zero (mul_ne_zero hz1 hz2) (neg_ne_zero.mpr hz3)
            field_simp
          linear_combination hs_num
        have hy3_eq : y₃ = -(s * (x₃ - x₁) + y₁) := by
          have hl1 : s * x₁ - 1 / nu = y₁ := by
            dsimp [s, x₁, y₁]; field_simp; linear_combination -hw1_nu
          have hl3 : s * x₃ - 1 / nu = -y₃ := by
            dsimp [s, x₃, y₃]; field_simp; linear_combination -hw3
          linear_combination hl3 - hl1
        unfold fgPt
        simp only [dif_neg hz1, dif_neg hz2, dif_neg (show fgAdd h₁ h₂ ≠ 0 from hz3)]
        by_cases hx12 : x₁ = x₂
        ·
          have hy12 : y₁ = y₂ := by
            have he1 : y₁ ^ 2 = x₁ ^ 3 + x₁ := by
              dsimp [x₁, y₁]; have := wOf_eq h₁; field_simp; linear_combination this
            have he2 : y₂ ^ 2 = x₂ ^ 3 + x₂ := by
              dsimp [x₂, y₂]; have := wOf_eq h₂; field_simp; linear_combination this
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he1.trans (hx12 ▸ he2.symm)) with h | h
            · exact h
            · exfalso
              have hw12 : wOf h₂ = -wOf h₁ := by dsimp [y₁, y₂] at h; field_simp at h; linear_combination -h
              have hz12 : z₂ = -z₁ := by
                have hx' : z₁ / wOf h₁ = z₂ / wOf h₂ := hx12
                rw [hw12] at hx'; field_simp at hx'; linear_combination hx'
              have hne12 : z₁ ≠ z₂ := fun he => hz1 (by
                have : (2 : Kbar) * z₁ = 0 := by linear_combination he + hz12
                exact (mul_eq_zero.mp this).resolve_left (by norm_num))
              have hlam_eq : lam = wOf h₁ / z₁ := by
                dsimp [lam, fgSlope]; rw [if_neg hne12, hw12, hz12]
                have : -z₁ - z₁ = -(2 * z₁) := by ring
                have h2z : -z₁ - z₁ ≠ 0 := by rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hz1)
                field_simp
              exact hnu_ne (by dsimp [nu]; rw [hlam_eq]; field_simp; ring)
          have hweq : wOf h₁ = wOf h₂ := by
            have hy' : -1 / wOf h₁ = -1 / wOf h₂ := hy12
            field_simp at hy'; exact neg_inj.mp hy'.symm
          have hzeq : z₁ = z₂ := by dsimp [x₁, x₂] at hx12; rw [hweq] at hx12; exact (div_left_inj' hw2).mp hx12
          have hy1_ne : y₁ ≠ (W5.toAffine.baseChange Kbar).negY x₁ y₁ := by
            simp only [WeierstrassCurve.Affine.negY, W5, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
              WeierstrassCurve.map_a₃, map_zero, sub_zero]
            intro h
            have hy0 : y₁ = 0 := (mul_eq_zero.mp (show (2 : Kbar) * y₁ = 0 by linear_combination h)).resolve_left (by norm_num)
            dsimp [y₁] at hy0; exact (div_ne_zero (by norm_num) hw1) hy0
          have hsl : (W5.toAffine.baseChange Kbar).slope x₁ x₁ y₁ y₁ = s := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy1_ne]
            simp only [WeierstrassCurve.Affine.negY, W5, WeierstrassCurve.Affine.baseChange,
              WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
              WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, map_zero, map_one]
            have hlam1 : lam = (3 * z₁ ^ 2 + (wOf h₁) ^ 2) / (1 - 2 * z₁ * wOf h₁) := by
              simp [lam, fgSlope, hzeq]
            have h12z : 1 - 2 * z₁ * wOf h₁ ≠ 0 := fun h0 => by
              have h1 : ‖(2 : Kbar) * z₁ * wOf h₁‖ = 1 := by
                rw [show (2 : Kbar) * z₁ * wOf h₁ = 1 from (sub_eq_zero.mp h0).symm, norm_one]
              have hle2 : ‖(2 : Kbar)‖ ≤ 1 := norm_nat_le_one 2
              have hlt : ‖(2 : Kbar) * z₁ * wOf h₁‖ ≤ 1 * (1 / 5) * (1 / 5) := by
                rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul hle2 h₁.1 (norm_nonneg _) (by norm_num))
                  (wOf_le h₁) (norm_nonneg _) (by norm_num)
              linarith
            have hnu1' : nu = -2 * wOf h₁ / (1 - 2 * z₁ * wOf h₁) := by
              rw [eq_div_iff h12z]
              show (wOf h₁ - lam * z₁) * (1 - 2 * z₁ * wOf h₁) = -2 * wOf h₁
              rw [hlam1, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ h12z]
              have hwe1 := wOf_eq h₁
              linear_combination 3 * hwe1
            dsimp only [s, x₁, y₁]
            rw [hlam1, hnu1', div_div_div_cancel_right₀ h12z]
            have h2w : -2 * wOf h₁ ≠ 0 := mul_ne_zero (by norm_num) hw1
            have hden : -1 / wOf h₁ - (-(-1 / wOf h₁) - 0 * (z₁ / wOf h₁) - 0) =
                -2 / wOf h₁ := by ring
            rw [hden]
            have h2dw : (-2 : Kbar) / wOf h₁ ≠ 0 := div_ne_zero (by norm_num) hw1
            field_simp; ring
          have heq12 : z₂ / wOf h₂ = x₁ ∧ -1 / wOf h₂ = y₁ := ⟨hx12.symm, hy12.symm⟩
          simp only [heq12.1, heq12.2]
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy1_ne,
            WeierstrassCurve.Affine.Point.some.injEq]
          change (W5.toAffine.baseChange Kbar).addX x₁ x₁
              ((W5.toAffine.baseChange Kbar).slope x₁ x₁ y₁ y₁) = x₃ ∧
            (W5.toAffine.baseChange Kbar).addY x₁ x₁ y₁
              ((W5.toAffine.baseChange Kbar).slope x₁ x₁ y₁ y₁) = y₃
          rw [hsl]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
            W5, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, map_zero]
          exact ⟨by rw [hx3_eq, hx12]; ring, by rw [hy3_eq, hx3_eq, hx12]; ring⟩
        · have hsl : (W5.toAffine.baseChange Kbar).slope x₁ x₂ y₁ y₂ = s := by
            rw [WeierstrassCurve.Affine.slope_of_X_ne hx12]
            have hne12 : z₁ ≠ z₂ := fun he => hx12 (by
              have hw : wOf h₁ = wOf h₂ := by
                subst he; exact w_unique h₁.1 (wOf_le h₁) (wOf_le h₂) (wOf_eq h₁) (wOf_eq h₂)
              simp [x₁, x₂, he])
            have hlam12 : lam = (wOf h₂ - wOf h₁) / (z₂ - z₁) := by simp [lam, fgSlope, hne12]
            have hnu12 : nu = (z₂ * wOf h₁ - z₁ * wOf h₂) / (z₂ - z₁) := by
              show wOf h₁ - lam * z₁ = _; rw [hlam12]
              have : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne12)
              field_simp; ring
            have hzdiff : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne12)
            dsimp only [s, x₁, x₂, y₁, y₂]
            rw [hlam12, hnu12, div_div_div_cancel_right₀ hzdiff]
            have hd1 : -1 / wOf h₁ - -1 / wOf h₂ =
                -(wOf h₂ - wOf h₁) / (wOf h₁ * wOf h₂) := by field_simp; ring
            have hd2 : z₁ / wOf h₁ - z₂ / wOf h₂ =
                -(z₂ * wOf h₁ - z₁ * wOf h₂) / (wOf h₁ * wOf h₂) := by field_simp; ring
            rw [hd1, hd2, div_div_div_cancel_right₀ (mul_ne_zero hw1 hw2), neg_div_neg_eq]
          rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx12,
            WeierstrassCurve.Affine.Point.some.injEq]
          change (W5.toAffine.baseChange Kbar).addX x₁ x₂
              ((W5.toAffine.baseChange Kbar).slope x₁ x₂ y₁ y₂) = x₃ ∧
            (W5.toAffine.baseChange Kbar).addY x₁ x₂ y₁
              ((W5.toAffine.baseChange Kbar).slope x₁ x₂ y₁ y₂) = y₃
          rw [hsl]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
            W5, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, map_zero]
          exact ⟨by rw [hx3_eq]; ring, by rw [hy3_eq, hx3_eq]; ring⟩

lemma fg_diff_isometry {a b : Kbar} (ha : HasFG a) (hb : HasFG b) :
    ‖fgAdd ha (hasFG_neg hb)‖ = ‖a - b‖ := by
  set d := fgAdd ha (hasFG_neg hb)
  have hd : HasFG d := (hasFG_fgAdd ha (hasFG_neg hb)).1
  have hsum : fgPt hb + fgPt hd = fgPt ha := by
    rw [← fgPt_add ha (hasFG_neg hb), ← fgPt_neg hb]; abel
  have ha_eq : a = fgAdd hb hd := fgPt_inj (hsum.symm.trans (fgPt_add hb hd))
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]
    have hab : a = b := by
      have hd0p : fgPt hd = 0 :=
        (fgPt_ext (h₂ := hasFG_zero) hd0).trans (by simp [fgPt])
      rw [hd0p, add_zero] at hsum
      exact fgPt_inj hsum.symm
    simp [hab]
  · have herr := (fgAdd_approx hb hd).2
    rw [← ha_eq] at herr
    have hlt : ‖a - (b + d)‖ < ‖d‖ := by
      have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      calc ‖a - (b + d)‖ ≤ (1 / 5 : ℝ) ^ 4 * ‖d‖ := herr
        _ < 1 * ‖d‖ := mul_lt_mul_of_pos_right (by norm_num) hpos
        _ = ‖d‖ := one_mul _
    have hsplit : a - b = d + (a - (b + d)) := by ring
    rw [hsplit, ultra_eq_of_lt hlt]

lemma fg_nsmul_approx {a : Kbar} (ha : HasFG a) (m : ℕ) :
    ∃ (u : Kbar) (hu : HasFG u), m • fgPt ha = fgPt hu ∧
      ‖u‖ ≤ ‖a‖ ∧ ‖u - (m : Kbar) * a‖ ≤ ‖a‖ ^ 5 := by
  induction m with
  | zero => exact ⟨0, hasFG_zero, by simp [fgPt], by simp, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu, hpt, hule, herr⟩ := ih
    let u' := fgAdd hu ha
    have hu' : HasFG u' := (hasFG_fgAdd hu ha).1
    have hu'_le : ‖u'‖ ≤ ‖a‖ := le_trans (hasFG_fgAdd hu ha).2.1 (max_le hule le_rfl)
    refine ⟨u', hu', by rw [succ_nsmul, hpt, fgPt_add], hu'_le, ?_⟩
    have hsplit : u' - ((m + 1 : ℕ) : Kbar) * a =
        (u' - (u + a)) + (u - (m : Kbar) * a) := by push_cast; ring
    rw [hsplit]
    refine le_trans (ultra_add _ _) (max_le ?_ herr)
    exact le_trans (fgAdd_approx hu ha).1
      (pow_le_pow_left₀ (le_trans (norm_nonneg u) (le_max_left _ _)) (max_le hule le_rfl) 5)

lemma fg_finset_sum_approx (n : ℕ) (z : ℕ → Kbar) (hz : ∀ j, HasFG (z j))
    {C : ℝ} (hC0 : 0 ≤ C) (hzn : ∀ j < n, ‖z j‖ ≤ C) :
    ∃ (s : Kbar) (hs : HasFG s),
      ∑ j ∈ Finset.range n, fgPt (hz j) = fgPt hs ∧
      ‖s‖ ≤ C ∧ ‖s - ∑ j ∈ Finset.range n, z j‖ ≤ C ^ 5 := by
  induction n with
  | zero => exact ⟨0, hasFG_zero, by simp [fgPt], by rwa [norm_zero], by simpa using pow_nonneg hC0 5⟩
  | succ n ih =>
    obtain ⟨s, hs, hsum, hsle, herr⟩ := ih (fun j hj => hzn j (Nat.lt_succ_of_lt hj))
    let s' := fgAdd hs (hz n)
    have hs' : HasFG s' := (hasFG_fgAdd hs (hz n)).1
    have hM : max ‖s‖ ‖z n‖ ≤ C := max_le hsle (hzn n (Nat.lt_succ_self n))
    refine ⟨s', hs', by rw [Finset.sum_range_succ, hsum, fgPt_add],
      le_trans (hasFG_fgAdd hs (hz n)).2.1 hM, ?_⟩
    rw [Finset.sum_range_succ, show s' - (∑ j ∈ Finset.range n, z j + z n) =
      (s' - (s + z n)) + (s - ∑ j ∈ Finset.range n, z j) from by ring]
    exact le_trans (ultra_add _ _) (max_le
      (le_trans (fgAdd_approx hs (hz n)).1
        (pow_le_pow_left₀ (le_trans (norm_nonneg s) (le_max_left _ _)) hM 5)) herr)

lemma hasFG_five : HasFG (5 : Kbar) :=
  hasFG_unram 1 (by simp)
    (by rw [norm_five])

noncomputable def ptP1 : W5Pt := fgPt hasFG_five

lemma ptP1_gal (g : AbsGal5) : WeierstrassCurve.Affine.Point.map g.toAlgHom ptP1 = ptP1 := by
  unfold ptP1
  rw [fgPt_gal]
  exact fgPt_ext (map_natCast g 5)

lemma ptP1_nontorsion (n : ℕ) (hn : 0 < n) : n • ptP1 ≠ 0 := by
  have five_smul_step : ∀ {a : Kbar} (ha : HasFG a), 0 < ‖a‖ →
      ∃ (b : Kbar) (hb : HasFG b), 5 • fgPt ha = fgPt hb ∧ ‖b‖ = (1 / 5 : ℝ) * ‖a‖ := by
    intro a ha hapos
    obtain ⟨b, hb, hpt, _, herr⟩ := fg_nsmul_approx ha 5
    refine ⟨b, hb, hpt, ?_⟩
    have h5a : ‖(5 : Kbar) * a‖ = (1 / 5 : ℝ) * ‖a‖ := by rw [norm_mul, norm_five]
    have hlt : ‖b - (5 : Kbar) * a‖ < ‖(5 : Kbar) * a‖ := by
      rw [h5a]
      have ha4 : ‖a‖ ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) ha.1 4
      calc ‖b - (5 : Kbar) * a‖ ≤ ‖a‖ ^ 5 := herr
        _ = ‖a‖ ^ 4 * ‖a‖ := by ring
        _ ≤ (1 / 5 : ℝ) ^ 4 * ‖a‖ := mul_le_mul_of_nonneg_right ha4 hapos.le
        _ < (1 / 5 : ℝ) * ‖a‖ := mul_lt_mul_of_pos_right (by norm_num) hapos
    rw [show b = (5 : Kbar) * a + (b - (5 : Kbar) * a) from by ring, ultra_eq_of_lt hlt, h5a]
  have coprime_smul_step : ∀ {a : Kbar} (ha : HasFG a), 0 < ‖a‖ →
      ∀ {m : ℕ}, ¬ 5 ∣ m → m • fgPt ha ≠ 0 := by
    intro a ha hapos m hm h0
    obtain ⟨b, hb, hpt, _, herr⟩ := fg_nsmul_approx ha m
    have hb0 : b = 0 := fgPt_inj (hpt.symm.trans (h0.trans (by simp [fgPt] : (0 : W5Pt) = fgPt hasFG_zero)))
    rw [hb0, zero_sub, norm_neg, norm_mul, norm_nat_eq_one_of_not_dvd hm, one_mul] at herr
    have ha4 : ‖a‖ ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) ha.1 4
    have hlt : ‖a‖ ^ 5 < ‖a‖ :=
      calc ‖a‖ ^ 5 = ‖a‖ ^ 4 * ‖a‖ := by ring
        _ ≤ (1 / 5 : ℝ) ^ 4 * ‖a‖ := mul_le_mul_of_nonneg_right ha4 hapos.le
        _ < 1 * ‖a‖ := mul_lt_mul_of_pos_right (by norm_num) hapos
        _ = ‖a‖ := one_mul _
    linarith
  have main_step : ∀ k : ℕ, 0 < k → ∀ {a : Kbar} (ha : HasFG a), 0 < ‖a‖ → k • fgPt ha ≠ 0 := by
    intro k
    refine Nat.strong_induction_on k fun k ih hk {a} ha hapos => ?_
    by_cases h5 : 5 ∣ k
    · obtain ⟨k', rfl⟩ := h5
      obtain ⟨b, hb, hpt, hbn⟩ := five_smul_step ha hapos
      rw [mul_nsmul, hpt]
      exact ih k' (by omega) (by omega) hb (by rw [hbn]; positivity)
    · exact coprime_smul_step ha hapos h5
  exact main_step n hn hasFG_five (by rw [norm_five]; norm_num)

lemma frobLift_iter_add (j : ℕ) (a b : Kbar) :
    (frobLift^[j]) (a + b) = (frobLift^[j]) a + (frobLift^[j]) b := by
  induction j with
  | zero => rfl
  | succ j ih => simp [Function.iterate_succ_apply', ih, map_add]

lemma frobLift_iter_mul (j : ℕ) (a b : Kbar) :
    (frobLift^[j]) (a * b) = (frobLift^[j]) a * (frobLift^[j]) b := by
  induction j with
  | zero => rfl
  | succ j ih => simp [Function.iterate_succ_apply', ih, map_mul]

lemma frobLift_iter_norm (j : ℕ) (a : Kbar) : ‖(frobLift^[j]) a‖ = ‖a‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', norm_gal_eq, ih]

lemma fgAdd_mem_unram (N : ℕ+) {z₁ z₂ : Kbar} (h₁ : HasFG z₁) (h₂ : HasFG z₂)
    (hz₁ : z₁ ∈ unramField N) (hz₂ : z₂ ∈ unramField N) :
    fgAdd h₁ h₂ ∈ unramField N := by
  have hw1 : wOf h₁ ∈ unramField N := by
    obtain ⟨w, hwM, hwb, hwe⟩ := exists_w_in_unram N hz₁ h₁.1
    have hwl : ‖w‖ ≤ 1 / 5 := le_trans hwb (le_trans (pow_le_pow_left₀ (norm_nonneg _) h₁.1 3) (by norm_num))
    rwa [w_unique h₁.1 (wOf_le h₁) hwl (wOf_eq h₁) hwe]
  have hw2 : wOf h₂ ∈ unramField N := by
    obtain ⟨w, hwM, hwb, hwe⟩ := exists_w_in_unram N hz₂ h₂.1
    have hwl : ‖w‖ ≤ 1 / 5 := le_trans hwb (le_trans (pow_le_pow_left₀ (norm_nonneg _) h₂.1 3) (by norm_num))
    rwa [w_unique h₂.1 (wOf_le h₂) hwl (wOf_eq h₂) hwe]
  have hlam : fgSlope h₁ h₂ ∈ unramField N := by
    unfold fgSlope
    split_ifs
    · exact div_mem (add_mem (mul_mem (by exact (unramField N).natCast_mem 3) (pow_mem hz₁ 2))
        (pow_mem hw1 2)) (sub_mem (one_mem _)
        (mul_mem (mul_mem ((unramField N).natCast_mem 2) hz₁) hw1))
    · exact div_mem (sub_mem hw2 hw1) (sub_mem hz₂ hz₁)
  unfold fgAdd
  exact add_mem (add_mem hz₁ hz₂)
    (div_mem (mul_mem (mul_mem ((unramField N).natCast_mem 2) hlam)
      (sub_mem hw1 (mul_mem hlam hz₁))) (add_mem (one_mem _) (pow_mem hlam 2)))

lemma fg_trace_coord (N : ℕ+) {z : Kbar} (hzM : z ∈ unramField N) (hzn : ‖z‖ ≤ 1 / 5) :
    ∃ (t : Kbar) (ht : HasFG t),
      t ∈ unramField N ∧ frobLift t = t ∧ ‖t‖ ≤ ‖z‖ ∧
      ∑ j ∈ Finset.range (N : ℕ),
        (WeierstrassCurve.Affine.Point.map frobLift.toAlgHom)^[j] (fgPt (hasFG_unram N hzM hzn)) =
        fgPt ht ∧
      ‖t - ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j]) z‖ ≤ ‖z‖ ^ 5 := by
  have hzj : ∀ j, HasFG ((frobLift^[j]) z) := fun j =>
    hasFG_unram N (frobLift_iterate_mem_unram N j hzM) (by rw [frobLift_iter_norm]; exact hzn)
  have hpt_iter : ∀ j : ℕ,
      (WeierstrassCurve.Affine.Point.map frobLift.toAlgHom)^[j] (fgPt (hasFG_unram N hzM hzn)) =
      fgPt (hzj j) := by
    intro j; induction j with
    | zero => exact fgPt_ext rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, fgPt_gal]
      exact fgPt_ext (Function.iterate_succ_apply' frobLift j z).symm
  have hrec : ∀ m : ℕ, ∃ (tm : Kbar) (htm : HasFG tm),
      tm ∈ unramField N ∧ ‖tm‖ ≤ ‖z‖ ∧
      ∑ j ∈ Finset.range m, fgPt (hzj j) = fgPt htm ∧
      ‖tm - ∑ j ∈ Finset.range m, (frobLift^[j]) z‖ ≤ ‖z‖ ^ 5 := by
    intro m; induction m with
    | zero => exact ⟨0, hasFG_zero, zero_mem _, by simp, by simp [fgPt],
        by simp⟩
    | succ m ih =>
      obtain ⟨tm, htm, htmM, htm_le, hsum, herr⟩ := ih
      let tm' := fgAdd htm (hzj m)
      have htm' : HasFG tm' := (hasFG_fgAdd htm (hzj m)).1
      have hM : max ‖tm‖ ‖(frobLift^[m]) z‖ ≤ ‖z‖ :=
        max_le htm_le (by rw [frobLift_iter_norm])
      refine ⟨tm', htm', fgAdd_mem_unram N htm (hzj m) htmM (frobLift_iterate_mem_unram N m hzM),
        le_trans (hasFG_fgAdd htm (hzj m)).2.1 hM,
        by rw [Finset.sum_range_succ, hsum, fgPt_add], ?_⟩
      rw [Finset.sum_range_succ, show tm' - (∑ j ∈ Finset.range m, (frobLift^[j]) z + (frobLift^[m]) z) =
        (tm' - (tm + (frobLift^[m]) z)) + (tm - ∑ j ∈ Finset.range m, (frobLift^[j]) z) from by ring]
      exact le_trans (ultra_add _ _) (max_le
        (le_trans (fgAdd_approx htm (hzj m)).1
          (pow_le_pow_left₀ (le_trans (norm_nonneg tm) (le_max_left _ _)) hM 5)) herr)
  obtain ⟨t, ht, htM, htle, hsum, herr⟩ := hrec (N : ℕ)
  have hsum' : ∑ j ∈ Finset.range (N : ℕ),
      (WeierstrassCurve.Affine.Point.map frobLift.toAlgHom)^[j] (fgPt (hasFG_unram N hzM hzn)) =
      fgPt ht := by simp_rw [hpt_iter]; exact hsum
  have htf : frobLift t = t := by
    apply fgPt_inj (h₁ := hasFG_gal frobLift ht) (h₂ := ht)
    rw [← fgPt_gal frobLift ht, ← hsum', map_sum]
    set F : W5Pt →+ W5Pt := WeierstrassCurve.Affine.Point.map frobLift.toAlgHom
    have hFN : (F^[(N : ℕ)]) (fgPt (hasFG_unram N hzM hzn)) = fgPt (hasFG_unram N hzM hzn) := by
      rw [hpt_iter]; exact fgPt_ext (frobLift_iterate_fix_unram N hzM)
    have h1 := Finset.sum_range_succ (fun j => (F^[j]) (fgPt (hasFG_unram N hzM hzn))) (N : ℕ)
    have h2 := Finset.sum_range_succ' (fun j => (F^[j]) (fgPt (hasFG_unram N hzM hzn))) (N : ℕ)
    simp only [Function.iterate_zero, id_eq, hFN] at h1 h2
    have h3 : ∑ j ∈ Finset.range (N : ℕ), F ((F^[j]) (fgPt (hasFG_unram N hzM hzn))) =
        ∑ j ∈ Finset.range (N : ℕ), (F^[j + 1]) (fgPt (hasFG_unram N hzM hzn)) :=
      Finset.sum_congr rfl fun j _ => (Function.iterate_succ_apply' F j _).symm
    change ∑ j ∈ Finset.range (N : ℕ), F ((F^[j]) (fgPt (hasFG_unram N hzM hzn))) =
      ∑ j ∈ Finset.range (N : ℕ), (F^[j]) (fgPt (hasFG_unram N hzM hzn))
    rw [h3]
    exact add_right_cancel (h2.symm.trans h1)
  exact ⟨t, ht, htM, htf, htle, hsum', herr⟩

lemma exists_universal_five_norm_W5 (r : ℕ) :
    ∃ Q : W5Pt,
      (∀ g ∈ inertiaSub, WeierstrassCurve.Affine.Point.map g.toAlgHom Q = Q) ∧
      ((WeierstrassCurve.Affine.Point.map frobLift.toAlgHom)^[5 ^ r]) Q = Q ∧
      ∑ j ∈ Finset.range (5 ^ r),
        ((WeierstrassCurve.Affine.Point.map frobLift.toAlgHom)^[j]) Q = ptP1 := by
  let N : ℕ+ := ⟨5 ^ r, by positivity⟩
  set F : W5Pt →+ W5Pt := WeierstrassCurve.Affine.Point.map frobLift.toAlgHom
  have step : ∀ (k : ℕ) (z : Kbar) (hzM : z ∈ unramField N) (hzn : ‖z‖ ≤ 1 / 5),
      ‖(fg_trace_coord N hzM hzn).choose - (5 : Kbar)‖ ≤ (1 / 5 : ℝ) ^ (k + 1) →
      ∃ (z' : Kbar) (hz'M : z' ∈ unramField N) (hz'n : ‖z'‖ ≤ 1 / 5),
        ‖z' - z‖ ≤ (1 / 5 : ℝ) ^ (k + 1) ∧
        ‖(fg_trace_coord N hz'M hz'n).choose - (5 : Kbar)‖ ≤ (1 / 5 : ℝ) ^ (k + 2) := by
    intro k z hzM hzn hterr
    set t := (fg_trace_coord N hzM hzn).choose
    obtain ⟨ht, htM, htf, _, htpt, _⟩ := (fg_trace_coord N hzM hzn).choose_spec
    have hdiff_M : t - (5 : Kbar) ∈ unramField N :=
      sub_mem htM (natCast_mem _ 5)
    have hdiff_f : frobLift (t - (5 : Kbar)) = t - (5 : Kbar) := by
      rw [map_sub, htf, map_ofNat]
    obtain ⟨δ, hδM, hδn, hδtr⟩ := unram_trace_surj N (t - 5) hdiff_M hdiff_f (k + 1) hterr
    have hδ15 : ‖δ‖ ≤ 1 / 5 :=
      le_trans hδn (le_trans (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) ≤ 1) (by omega : 1 ≤ k + 1)) (by norm_num))
    have hz_fg := hasFG_unram N hzM hzn
    have hδ_fg := hasFG_unram N hδM hδ15
    let z' := fgAdd hz_fg hδ_fg
    have hz'M : z' ∈ unramField N := fgAdd_mem_unram N hz_fg hδ_fg hzM hδM
    have hz'n : ‖z'‖ ≤ 1 / 5 := le_trans (hasFG_fgAdd hz_fg hδ_fg).2.1 (max_le hzn hδ15)
    have hzz' : ‖z' - z‖ ≤ (1 / 5 : ℝ) ^ (k + 1) := by
      rw [show z' - z = (z' - (z + δ)) + δ from by ring]
      refine le_trans (ultra_add _ _) (max_le ?_ hδn)
      calc ‖z' - (z + δ)‖ ≤ (1 / 5 : ℝ) ^ 4 * ‖δ‖ := (fgAdd_approx hz_fg hδ_fg).2
        _ ≤ 1 * (1 / 5 : ℝ) ^ (k + 1) := mul_le_mul (by norm_num) hδn (norm_nonneg _) zero_le_one
        _ = (1 / 5 : ℝ) ^ (k + 1) := one_mul _
    refine ⟨z', hz'M, hz'n, hzz', ?_⟩
    set t' := (fg_trace_coord N hz'M hz'n).choose
    obtain ⟨ht', _, _, _, ht'pt, _⟩ := (fg_trace_coord N hz'M hz'n).choose_spec
    set s := (fg_trace_coord N hδM hδ15).choose
    obtain ⟨hs, _, _, hsle, hspt, hserr⟩ := (fg_trace_coord N hδM hδ15).choose_spec
    have ht'_eq : t' = fgAdd ht hs := by
      apply fgPt_inj (h₁ := ht') (h₂ := (hasFG_fgAdd ht hs).1)
      rw [← ht'pt, ← fgPt_add ht hs, ← htpt, ← hspt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have haddF : ∀ m (P Q : W5Pt), (F^[m]) (P + Q) = (F^[m]) P + (F^[m]) Q :=
        fun m => Nat.rec (by simp) (fun _ ih P Q =>
          by simp [Function.iterate_succ_apply', ih, map_add]) m
      rw [← haddF, fgPt_add]
    rw [ht'_eq, show fgAdd ht hs - (5 : Kbar) =
      (fgAdd ht hs - (t + s)) + (s - ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j]) δ) +
        ((t - 5) + ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j]) δ) from by ring]
    have he1 : ‖fgAdd ht hs - (t + s)‖ ≤ (1 / 5 : ℝ) ^ (k + 2) :=
      calc ‖fgAdd ht hs - (t + s)‖ ≤ (1 / 5 : ℝ) ^ 4 * ‖s‖ := (fgAdd_approx ht hs).2
        _ ≤ (1 / 5 : ℝ) ^ 4 * (1 / 5 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (le_trans hsle hδn) (by norm_num)
        _ ≤ (1 / 5 : ℝ) ^ 1 * (1 / 5 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 5 : ℝ) ^ (k + 2) := by ring
    have he2 : ‖s - ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j]) δ‖ ≤ (1 / 5 : ℝ) ^ (k + 2) :=
      calc ‖s - ∑ j ∈ Finset.range (N : ℕ), (frobLift^[j]) δ‖ ≤ ‖δ‖ ^ 5 := hserr
        _ ≤ ((1 / 5 : ℝ) ^ (k + 1)) ^ 5 := pow_le_pow_left₀ (norm_nonneg _) hδn 5
        _ = (1 / 5 : ℝ) ^ (5 * k + 5) := by rw [← pow_mul]; ring_nf
        _ ≤ (1 / 5 : ℝ) ^ (k + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact le_trans (ultra_add _ _) (max_le (le_trans (ultra_add _ _) (max_le he1 he2)) hδtr)
  let State (k : ℕ) : Type :=
    { z : Kbar // ∃ (hzM : z ∈ unramField N) (hzn : ‖z‖ ≤ 1 / 5),
        ‖(fg_trace_coord N hzM hzn).choose - (5 : Kbar)‖ ≤ (1 / 5 : ℝ) ^ (k + 1) }
  let recSeq : ∀ k : ℕ, State k := fun k =>
    Nat.rec (motive := State)
      ⟨0, zero_mem _, by simp, by
        set t0 := (fg_trace_coord N (zero_mem _) (by simp : ‖(0 : Kbar)‖ ≤ 1 / 5)).choose
        have ht0 : ‖t0‖ ≤ ‖(0 : Kbar)‖ :=
          (fg_trace_coord N (zero_mem _) (by simp)).choose_spec.2.2.2.1
        have h0 : t0 = 0 := norm_eq_zero.mp (le_antisymm (by simpa using ht0) (norm_nonneg _))
        rw [h0, zero_sub, norm_neg, norm_five, pow_one]⟩
      (fun m prev =>
        let hM := prev.2.choose
        let hn := prev.2.choose_spec.choose
        let herr := prev.2.choose_spec.choose_spec
        let nxt := step m prev.1 hM hn herr
        ⟨nxt.choose, nxt.choose_spec.choose, nxt.choose_spec.choose_spec.choose,
          nxt.choose_spec.choose_spec.choose_spec.2⟩)
      k
  have hstep_dist : ∀ k : ℕ, ‖(recSeq (k + 1)).1 - (recSeq k).1‖ ≤ (1 / 5 : ℝ) ^ (k + 1) :=
    fun k => (step k (recSeq k).1 (recSeq k).2.choose (recSeq k).2.choose_spec.choose
      (recSeq k).2.choose_spec.choose_spec).choose_spec.choose_spec.choose_spec.1
  let seqL : ℕ → unramField N := fun k => ⟨(recSeq k).1, (recSeq k).2.choose⟩
  have : CompleteSpace (unramField N) := FiniteDimensional.complete ℚ_[5] (unramField N)
  have hcau : CauchySeq seqL :=
    cauchySeq_of_le_geometric (1 / 5) (1 / 5) (by norm_num) fun k => by
      rw [dist_eq_norm']
      change ‖(recSeq (k + 1)).1 - (recSeq k).1‖ ≤ (1 / 5 : ℝ) * (1 / 5 : ℝ) ^ k
      rw [← pow_succ']
      exact hstep_dist k
  obtain ⟨zLim, hzLim⟩ := cauchySeq_tendsto_of_complete hcau
  have hzLim_val : Filter.Tendsto (fun k => (recSeq k).1) Filter.atTop (nhds zLim.1) :=
    (continuous_subtype_val.tendsto zLim).comp hzLim
  have hzLim_n : ‖zLim.1‖ ≤ 1 / 5 :=
    le_of_tendsto (continuous_norm.tendsto zLim.1 |>.comp hzLim_val)
      (Filter.Eventually.of_forall fun k => (recSeq k).2.choose_spec.choose)
  have htail_dist : ∀ k : ℕ, ‖zLim.1 - (recSeq k).1‖ ≤ (1 / 5 : ℝ) ^ (k + 1) := by
    intro k
    have hfin : ∀ m : ℕ, ‖(recSeq (k + m)).1 - (recSeq k).1‖ ≤ (1 / 5 : ℝ) ^ (k + 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [show (recSeq (k + (m + 1))).1 - (recSeq k).1 =
          ((recSeq (k + m + 1)).1 - (recSeq (k + m)).1) + ((recSeq (k + m)).1 - (recSeq k).1)
          from by rw [show k + (m + 1) = k + m + 1 from by omega]; ring]
        refine le_trans (ultra_add _ _) (max_le ?_ ih)
        exact le_trans (hstep_dist (k + m))
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have htend : Filter.Tendsto (fun m => ‖(recSeq (k + m)).1 - (recSeq k).1‖) Filter.atTop
        (nhds ‖zLim.1 - (recSeq k).1‖) := by
      have hsh : Filter.Tendsto (fun m => (recSeq (k + m)).1) Filter.atTop (nhds zLim.1) := by
        exact (hzLim_val.comp (Filter.tendsto_add_atTop_nat k)).congr fun m =>
        congrArg (fun n => (recSeq n).1) (Nat.add_comm m k)
      exact (continuous_norm.tendsto _).comp (hsh.sub tendsto_const_nhds)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)
  let hfgLim := hasFG_unram N zLim.2 hzLim_n
  refine ⟨fgPt hfgLim, ?_, ?_, ?_⟩
  · intro g hg
    rw [fgPt_gal]; exact fgPt_ext (inertia_fixes_unram N hg zLim.2)
  · have hiter : ∀ j : ℕ, (F^[j]) (fgPt hfgLim) =
        fgPt (hasFG_unram N (frobLift_iterate_mem_unram N j zLim.2)
          (by rw [frobLift_iter_norm]; exact hzLim_n)) := by
      intro j; induction j with
      | zero => exact fgPt_ext rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, fgPt_gal]
        exact fgPt_ext (Function.iterate_succ_apply' frobLift j zLim.1).symm
    change (F^[(N : ℕ)]) (fgPt hfgLim) = fgPt hfgLim
    rw [hiter]; exact fgPt_ext (frobLift_iterate_fix_unram N zLim.2)
  · set tLim := (fg_trace_coord N zLim.2 hzLim_n).choose
    obtain ⟨htLim, _, _, _, htLim_pt, _⟩ := (fg_trace_coord N zLim.2 hzLim_n).choose_spec
    suffices htLim5 : tLim = 5 by exact htLim_pt.trans (fgPt_ext htLim5)
    apply sub_eq_zero.mp; apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have hbound : ∀ k : ℕ, ‖tLim - (5 : Kbar)‖ ≤ (1 / 5 : ℝ) ^ (k + 1) := by
      intro k
      have hkM := (recSeq k).2.choose
      have hkn := (recSeq k).2.choose_spec.choose
      have hkerr := (recSeq k).2.choose_spec.choose_spec
      set tk := (fg_trace_coord N hkM hkn).choose
      obtain ⟨htk, _, _, _, htk_pt, _⟩ := (fg_trace_coord N hkM hkn).choose_spec
      have hfgk := hasFG_unram N hkM hkn
      let dk := fgAdd hfgLim (hasFG_neg hfgk)
      have hdkM : dk ∈ unramField N :=
        fgAdd_mem_unram N hfgLim (hasFG_neg hfgk) zLim.2 (neg_mem hkM)
      have hdk_norm : ‖dk‖ = ‖zLim.1 - (recSeq k).1‖ := fg_diff_isometry hfgLim hfgk
      have hdkn : ‖dk‖ ≤ 1 / 5 := by
        rw [hdk_norm]
        exact le_trans (htail_dist k)
          (le_trans (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 5)
              (by norm_num : (1 / 5 : ℝ) ≤ 1) (by omega : 1 ≤ k + 1))
            (by norm_num))
      set sk := (fg_trace_coord N hdkM hdkn).choose
      obtain ⟨hsk, _, _, hsk_le, hsk_pt, _⟩ := (fg_trace_coord N hdkM hdkn).choose_spec
      have hdiff_t : ‖tLim - tk‖ ≤ (1 / 5 : ℝ) ^ (k + 1) := by
        rw [← fg_diff_isometry htLim htk]
        have heq_sk : fgAdd htLim (hasFG_neg htk) = sk := by
          apply fgPt_inj (h₁ := (hasFG_fgAdd htLim (hasFG_neg htk)).1) (h₂ := hsk)
          rw [← fgPt_add htLim (hasFG_neg htk), ← fgPt_neg htk, ← htLim_pt, ← htk_pt, ← hsk_pt,
            ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsubF : ∀ m (P Q : W5Pt), (F^[m]) P - (F^[m]) Q = (F^[m]) (P - Q) :=
            fun m => Nat.rec (by simp) (fun _ ih P Q =>
              by simp [Function.iterate_succ_apply', ← ih, map_sub]) m
          rw [hsubF, sub_eq_add_neg, fgPt_neg, fgPt_add]
        rw [heq_sk]
        exact le_trans hsk_le (hdk_norm ▸ htail_dist k)
      rw [show tLim - (5 : Kbar) = (tLim - tk) + (tk - (5 : Kbar)) from by ring]
      exact le_trans (ultra_add _ _) (max_le hdiff_t hkerr)
    have ht0 : Filter.Tendsto (fun k : ℕ => (1 / 5 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    exact ge_of_tendsto ht0 (Filter.Eventually.of_forall hbound)

end

end M2

namespace M3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped BigOperators Classical MonObj

abbrev P3 (K : Type) [CommRing K] : Type := MvPolynomial (Fin 3) K

lemma homog_sum {K : Type} [CommRing K] {p : P3 K} {n : ℕ} (hp : p.IsHomogeneous n)
    {m : Fin 3 →₀ ℕ} (hm : MvPolynomial.coeff m p ≠ 0) : ∑ i : Fin 3, m i = n := by
  have h := hp hm
  change (m.sum fun i c => c • (1 : Fin 3 → ℕ) i) = n at h
  rw [← h, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

lemma homog_comp_eq_zero_of_ne {K : Type} [CommRing K] {p : P3 K} {m n : ℕ}
    (hp : p.IsHomogeneous m) (hmn : m ≠ n) : MvPolynomial.homogeneousComponent n p = 0 := by
  rw [MvPolynomial.homogeneousComponent_of_mem hp, if_neg hmn.symm]

noncomputable def cubicPoly (K : Type) [CommRing K] : P3 K :=
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3 -
    MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2

lemma cubicPoly_homog (K : Type) [CommRing K] :
    (cubicPoly K).IsHomogeneous 3 := by
  unfold cubicPoly
  have h0 : (MvPolynomial.X (0 : Fin 3) : P3 K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 0
  have h1 : (MvPolynomial.X (1 : Fin 3) : P3 K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 1
  have h2 : (MvPolynomial.X (2 : Fin 3) : P3 K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 2
  have t1 : (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 : P3 K).IsHomogeneous 3 :=
    (h1.pow 2).mul h2
  have t2 : (MvPolynomial.X 0 ^ 3 : P3 K).IsHomogeneous 3 := h0.pow 3
  have t3 : (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 : P3 K).IsHomogeneous 3 :=
    h0.mul (h2.pow 2)
  exact (t1.sub t2).sub t3

noncomputable def cubicIdeal (K : Type) [CommRing K] : Ideal (P3 K) :=
  Ideal.span {cubicPoly K}

lemma homogeneousComponent_mem_cubicIdeal {K : Type} [CommRing K] {p : P3 K}
    (hp : p ∈ cubicIdeal K) (n : ℕ) :
    MvPolynomial.homogeneousComponent n p ∈ cubicIdeal K := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  have hdecomp : q = ∑ i ∈ Finset.range (q.totalDegree + 1),
      MvPolynomial.homogeneousComponent i q := by
    simpa using (MvPolynomial.sum_homogeneousComponent q).symm
  rw [hdecomp, Finset.mul_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hterm : (cubicPoly K * MvPolynomial.homogeneousComponent i q).IsHomogeneous (3 + i) :=
    (cubicPoly_homog K).mul (MvPolynomial.homogeneousComponent_isHomogeneous i q)
  by_cases hni : 3 + i = n
  · subst hni
    rw [MvPolynomial.homogeneousComponent_of_mem hterm, if_pos rfl]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · rw [homog_comp_eq_zero_of_ne hterm hni]
    exact Submodule.zero_mem _

abbrev ECoord (K : Type) [CommRing K] : Type := P3 K ⧸ cubicIdeal K

noncomputable def eMk (K : Type) [CommRing K] : P3 K →ₐ[K] ECoord K :=
  Ideal.Quotient.mkₐ K (cubicIdeal K)

noncomputable def EGrad (K : Type) [CommRing K] (n : ℕ) : Submodule K (ECoord K) :=
  (MvPolynomial.homogeneousSubmodule (Fin 3) K n).map (eMk K).toLinearMap

noncomputable def eCoordDecompMap (K : Type) [CommRing K] :
    ECoord K →+ DirectSum ℕ (fun n => EGrad K n) :=
  QuotientAddGroup.lift (cubicIdeal K).toAddSubgroup
    { toFun := fun p =>
        ∑ i ∈ Finset.range (p.totalDegree + 1),
          DirectSum.of (fun n => EGrad K n) i
            ⟨eMk K (MvPolynomial.homogeneousComponent i p),
              ⟨MvPolynomial.homogeneousComponent i p,
                MvPolynomial.homogeneousComponent_isHomogeneous i p, rfl⟩⟩
      map_zero' := by
        simp only [MvPolynomial.totalDegree_zero, zero_add, Finset.range_one, Finset.sum_singleton]
        refine Eq.trans ?_ (map_zero (DirectSum.of (fun n => EGrad K n) 0))
        congr 1; apply Subtype.ext; simp
      map_add' := fun p q => by
        let N := max p.totalDegree q.totalDegree + 1
        have hsum : ∀ (f : P3 K), f.totalDegree < N →
            ∑ i ∈ Finset.range (f.totalDegree + 1),
              DirectSum.of (fun n => EGrad K n) i
                ⟨eMk K (MvPolynomial.homogeneousComponent i f),
                  ⟨_, MvPolynomial.homogeneousComponent_isHomogeneous i f, rfl⟩⟩ =
            ∑ i ∈ Finset.range N,
              DirectSum.of (fun n => EGrad K n) i
                ⟨eMk K (MvPolynomial.homogeneousComponent i f),
                  ⟨_, MvPolynomial.homogeneousComponent_isHomogeneous i f, rfl⟩⟩ := fun f hf =>
          Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni => by
            have h0 : MvPolynomial.homogeneousComponent i f = 0 :=
              MvPolynomial.homogeneousComponent_eq_zero i f (by
                have := Finset.mem_range.not.mp hni; omega)
            refine Eq.trans ?_ (map_zero (DirectSum.of (fun n => EGrad K n) i))
            congr 1; apply Subtype.ext; simp [h0]
        rw [hsum p (by omega), hsum q (by omega),
          hsum (p + q) (lt_of_le_of_lt (MvPolynomial.totalDegree_add p q) (by omega)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_add (DirectSum.of (fun n => EGrad K n) i)]
        congr 1; apply Subtype.ext
        change eMk K (MvPolynomial.homogeneousComponent i (p + q)) = _
        rw [map_add, map_add]; rfl }
    (fun p hp => show ∑ i ∈ Finset.range (p.totalDegree + 1), _ = 0 from
      Finset.sum_eq_zero fun i _ => by
        have h0 : eMk K (MvPolynomial.homogeneousComponent i p) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_cubicIdeal hp i)
        refine Eq.trans ?_ (map_zero (DirectSum.of (fun n => EGrad K n) i))
        congr 1; exact Subtype.ext h0)

noncomputable instance instDecompEGrad (K : Type) [CommRing K] :
    DirectSum.Decomposition (EGrad K) where
  decompose' := eCoordDecompMap K
  left_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change DirectSum.coeAddMonoidHom (EGrad K) (eCoordDecompMap K (eMk K p)) = eMk K p
    change DirectSum.coeAddMonoidHom (EGrad K) (∑ i ∈ Finset.range (p.totalDegree + 1), _) = _
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum]
    exact congrArg (eMk K) (MvPolynomial.sum_homogeneousComponent p)
  right_inv d := by
    refine DirectSum.induction_on d (by simp) (fun n x => ?_) (fun a b ha hb => by
      rw [map_add, map_add, ha, hb])
    rcases x with ⟨_, p, hp, rfl⟩
    have hph : p.IsHomogeneous n := hp
    rw [DirectSum.coeAddMonoidHom_of]
    change eCoordDecompMap K (eMk K p) =
      DirectSum.of (fun m => EGrad K m) n ⟨eMk K p, p, hp, rfl⟩
    change ∑ i ∈ Finset.range (p.totalDegree + 1),
      DirectSum.of (fun m => EGrad K m) i
        ⟨eMk K (MvPolynomial.homogeneousComponent i p), _⟩ = _
    by_cases hp0 : p = 0
    · subst hp0
      simp only [MvPolynomial.totalDegree_zero, zero_add, Finset.range_one, Finset.sum_singleton]
      have h0l : DirectSum.of (fun m => EGrad K m) 0
          ⟨eMk K (MvPolynomial.homogeneousComponent 0 0),
            _, MvPolynomial.homogeneousComponent_isHomogeneous 0 0, rfl⟩ = 0 := by
        refine Eq.trans ?_ (map_zero (DirectSum.of (fun m => EGrad K m) 0))
        congr 1; apply Subtype.ext; simp
      have h0r : DirectSum.of (fun m => EGrad K m) n ⟨eMk K 0, 0, hp, rfl⟩ = 0 := by
        convert map_zero (DirectSum.of (fun m => EGrad K m) n)
        exact Subtype.ext (map_zero (eMk K))
      exact h0l.trans h0r.symm
    · have htd : p.totalDegree = n := hph.totalDegree hp0
      rw [Finset.sum_eq_single n]
      · congr 1; apply Subtype.ext
        change eMk K (MvPolynomial.homogeneousComponent n p) = eMk K p
        rw [MvPolynomial.homogeneousComponent_of_mem hph, if_pos rfl]
      · intro i _ hin
        have h0 : MvPolynomial.homogeneousComponent i p = 0 :=
          homog_comp_eq_zero_of_ne hph hin.symm
        refine Eq.trans ?_ (map_zero (DirectSum.of (fun m => EGrad K m) i))
        congr 1; apply Subtype.ext; simp [h0]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

noncomputable instance instGradedMonoidEGrad (K : Type) [CommRing K] :
    SetLike.GradedMonoid (EGrad K) where
  one_mem := ⟨1, MvPolynomial.isHomogeneous_one (Fin 3) K, map_one (eMk K)⟩
  mul_mem i j _ _ ha hb := by
    rcases ha with ⟨p, hp, rfl⟩
    rcases hb with ⟨q, hq, rfl⟩
    exact ⟨p * q, MvPolynomial.IsHomogeneous.mul hp hq, map_mul (eMk K) p q⟩

noncomputable instance instGradedAlgebraEGrad (K : Type) [CommRing K] :
    GradedAlgebra (EGrad K) where

noncomputable def eVar (K : Type) [CommRing K] (i : Fin 3) : ECoord K :=
  eMk K (MvPolynomial.X i)

lemma eVar_mem_one (K : Type) [CommRing K] (i : Fin 3) : eVar K i ∈ EGrad K 1 :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X K i, rfl⟩

@[simp] lemma v3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] lemma v3_mk0 {α : Type*} (a b c : α) (h : 0 < 3) :
    (![a, b, c] : Fin 3 → α) ⟨0, h⟩ = a := rfl
@[simp] lemma v3_mk1 {α : Type*} (a b c : α) (h : 1 < 3) :
    (![a, b, c] : Fin 3 → α) ⟨1, h⟩ = b := rfl

lemma eVar_pow_mem (K : Type) [CommRing K] (i : Fin 3) (n : ℕ) :
    eVar K i ^ n ∈ EGrad K n := by
  simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded n (eVar_mem_one K i)

lemma eVar_cubic (K : Type) [CommRing K] :
    eVar K 1 ^ 2 * eVar K 2 - eVar K 0 ^ 3 - eVar K 0 * eVar K 2 ^ 2 = 0 := by
  change eMk K (cubicPoly K) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

lemma deg0_bijective (K : Type) [Field K] :
    Function.Bijective (algebraMap K (EGrad K 0)) := by
  refine ⟨?_, fun y => ?_⟩
  · have : Nontrivial (EGrad K 0) := by
      refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
      have h1mem : (1 : P3 K) ∈ cubicIdeal K :=
        Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h01).symm
      have h0c := homogeneousComponent_mem_cubicIdeal h1mem 0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h0c
      have h10 : MvPolynomial.homogeneousComponent 0 (1 : P3 K) = 1 := by
        rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one (Fin 3) K),
          if_pos rfl]
      rw [h10] at hq
      have hev := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) hq
      simp [cubicPoly] at hev
    exact (algebraMap K (EGrad K 0)).injective
  · rcases y with ⟨_, p, hp, rfl⟩
    have hph : p.IsHomogeneous 0 := hp
    refine ⟨MvPolynomial.constantCoeff p, Subtype.ext ?_⟩
    have hpeq : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.constantCoeff_eq]
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        by_contra hne
        have hdeg : ∑ i : Fin 3, m i = 0 := homog_sum hph hne
        exact hm (Finsupp.ext fun i =>
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans hdeg.le))
    change algebraMap K (ECoord K) (MvPolynomial.constantCoeff p) = eMk K p
    conv_rhs => rw [hpeq]
    exact ((eMk K).commutes (MvPolynomial.constantCoeff p)).symm

instance instFiniteTypeECoord (K : Type) [CommRing K] :
    Algebra.FiniteType (EGrad K 0) (ECoord K) := by
  refine ⟨⟨Finset.univ.image (eVar K), eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine MvPolynomial.induction_on (motive := fun q =>
      eMk K q ∈ Algebra.adjoin (EGrad K 0) (Finset.univ.image (eVar K) : Set (ECoord K))) p
    (fun c => by
      let c0 : EGrad K 0 := ⟨eMk K (MvPolynomial.C c),
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 3) c, rfl⟩⟩
      exact Subalgebra.algebraMap_mem
        (Algebra.adjoin (EGrad K 0) (Finset.univ.image (eVar K) : Set (ECoord K))) c0)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun a i ha => by
      rw [map_mul]
      exact mul_mem ha (Algebra.subset_adjoin (Finset.mem_image_of_mem (eVar K) (Finset.mem_univ i))))

noncomputable def EScheme (K : Type) [Field K] : Scheme.{0} :=
  Proj (EGrad K)

noncomputable def deg0SpecIso (K : Type) [Field K] :
    Spec (CommRingCat.of (EGrad K 0)) ≅ Spec (CommRingCat.of K) :=
  let e := RingEquiv.ofBijective (algebraMap K (EGrad K 0)) (deg0_bijective K)
  { hom := Spec.map (CommRingCat.ofHom e.toRingHom)
    inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    hom_inv_id := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
          RingHom.ext e.apply_symm_apply,
        CommRingCat.ofHom_id, Spec.map_id]
    inv_hom_id := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
          RingHom.ext e.symm_apply_apply,
        CommRingCat.ofHom_id, Spec.map_id] }

noncomputable def eHom (K : Type) [Field K] : EScheme K ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (EGrad K) ≫ (deg0SpecIso K).hom

noncomputable def EOver (K : Type) [Field K] : Over (Spec (CommRingCat.of K)) :=
  Over.mk (eHom K)

instance instIsProperEOver (K : Type) [Field K] : IsProper (EOver K).hom := by
  change IsProper (Proj.toSpecZero (EGrad K) ≫ (deg0SpecIso K).hom)
  infer_instance

def isCubicTriple {R : Type*} [CommRing R] (v : Fin 3 → R) : Prop :=
  v 1 ^ 2 * v 2 - v 0 ^ 3 - v 0 * v 2 ^ 2 = 0

def blLaw1 {R : Type*} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R
  | 0 => p 1 * q 1 * (p 0 * q 1 + q 0 * p 1) - p 0 * q 0 * (p 1 * q 2 + q 1 * p 2) -
      (p 0 * q 1 + q 0 * p 1) * (p 0 * q 2 + q 0 * p 2) + (p 1 * q 2 + q 1 * p 2) * p 2 * q 2
  | 1 => p 1 ^ 2 * q 1 ^ 2 + 3 * p 0 ^ 2 * q 0 ^ 2 - p 0 ^ 2 * q 2 ^ 2 -
      4 * p 0 * q 0 * p 2 * q 2 - q 0 ^ 2 * p 2 ^ 2 - p 2 ^ 2 * q 2 ^ 2
  | 2 => 3 * p 0 * q 0 * (p 0 * q 1 + q 0 * p 1) + p 1 * q 1 * (p 1 * q 2 + q 1 * p 2) +
      (p 0 * q 1 + q 0 * p 1) * p 2 * q 2 + (p 0 * q 2 + q 0 * p 2) * (p 1 * q 2 + q 1 * p 2)

def blLaw2 {R : Type*} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R
  | 0 => p 1 ^ 2 * q 0 * q 2 - q 1 ^ 2 * p 0 * p 2 +
      (p 0 * q 2 - q 0 * p 2) * (p 0 * q 2 + q 0 * p 2 - 2 * p 1 * q 1)
  | 1 => p 1 * q 1 * (p 1 * q 2 - q 1 * p 2) + 3 * p 0 * q 0 * (p 0 * q 1 - q 0 * p 1) +
      2 * (p 0 * q 1 - q 0 * p 1) * p 2 * q 2 - (p 0 * p 1 * q 2 ^ 2 - q 0 * q 1 * p 2 ^ 2)
  | 2 => (p 1 * q 2 - q 1 * p 2) * (p 1 * q 2 + q 1 * p 2) -
      (p 0 * q 2 - q 0 * p 2) * (3 * p 0 * q 0 + p 2 * q 2)

lemma blLaw1_scale {R : Type*} [CommRing R] (u w : R) (p q : Fin 3 → R) (i : Fin 3) :
    blLaw1 (fun k => u * p k) (fun k => w * q k) i = u ^ 2 * w ^ 2 * blLaw1 p q i := by
  fin_cases i <;> simp only [blLaw1] <;> ring

lemma blLaw2_scale {R : Type*} [CommRing R] (u w : R) (p q : Fin 3 → R) (i : Fin 3) :
    blLaw2 (fun k => u * p k) (fun k => w * q k) i = u ^ 2 * w ^ 2 * blLaw2 p q i := by
  fin_cases i <;> simp only [blLaw2] <;> ring

lemma blLaw1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p q : Fin 3 → R)
    (i : Fin 3) :
    φ (blLaw1 p q i) = blLaw1 (fun k => φ (p k)) (fun k => φ (q k)) i := by
  fin_cases i <;> simp [blLaw1, map_ofNat]

lemma blLaw2_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p q : Fin 3 → R)
    (i : Fin 3) :
    φ (blLaw2 p q i) = blLaw2 (fun k => φ (p k)) (fun k => φ (q k)) i := by
  fin_cases i <;> simp [blLaw2, map_ofNat]

lemma blLaw1_cubic {R : Type*} [CommRing R] {p q : Fin 3 → R}
    (hp : isCubicTriple p) (hq : isCubicTriple q) : isCubicTriple (blLaw1 p q) := by
  unfold isCubicTriple blLaw1 at *
  linear_combination
    (
      -(2 * p 2 ^ 3 * q 1 * q 2 ^ 5) - p 2 ^ 3 * q 1 ^ 5 * q 2
      - 13 * p 2 ^ 3 * q 0 * q 1 ^ 3 * q 2 ^ 2 - p 2 ^ 3 * q 0 ^ 3 * q 1 ^ 3
      + 2 * p 2 ^ 3 * q 0 ^ 4 * q 1 * q 2 - p 1 * p 2 ^ 2 * q 2 ^ 6
      - 5 * p 1 * p 2 ^ 2 * q 1 ^ 4 * q 2 ^ 2 - 20 * p 1 * p 2 ^ 2 * q 0 * q 1 ^ 2 * q 2 ^ 3
      - p 1 * p 2 ^ 2 * q 0 ^ 2 * q 2 ^ 4 - 3 * p 1 * p 2 ^ 2 * q 0 ^ 2 * q 1 ^ 4
      + 4 * p 1 * p 2 ^ 2 * q 0 ^ 3 * q 1 ^ 2 * q 2 + p 1 * p 2 ^ 2 * q 0 ^ 4 * q 2 ^ 2
      + p 1 * p 2 ^ 2 * q 0 ^ 6 - 5 * p 1 ^ 2 * p 2 * q 1 ^ 3 * q 2 ^ 3
      - 7 * p 1 ^ 2 * p 2 * q 0 * q 1 * q 2 ^ 4 - 9 * p 1 ^ 2 * p 2 * q 0 ^ 2 * q 1 ^ 3 * q 2
      + 6 * p 1 ^ 2 * p 2 * q 0 ^ 3 * q 1 * q 2 ^ 2 - 3 * p 1 ^ 2 * p 2 * q 0 ^ 5 * q 1
      - p 1 ^ 3 * q 1 ^ 2 * q 2 ^ 4 + p 1 ^ 3 * q 1 ^ 6
      - 6 * p 1 ^ 3 * q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2 + 3 * p 1 ^ 3 * q 0 ^ 4 * q 1 ^ 2
      - 25 * p 0 * p 2 ^ 2 * q 1 ^ 3 * q 2 ^ 3 + 5 * p 0 * p 2 ^ 2 * q 0 * q 1 * q 2 ^ 4
      + 3 * p 0 * p 2 ^ 2 * q 0 ^ 2 * q 1 ^ 3 * q 2
      - 2 * p 0 * p 2 ^ 2 * q 0 ^ 3 * q 1 * q 2 ^ 2 + 9 * p 0 * p 2 ^ 2 * q 0 ^ 5 * q 1
      - 14 * p 0 * p 1 * p 2 * q 1 ^ 2 * q 2 ^ 4 + 2 * p 0 * p 1 * p 2 * q 0 * q 2 ^ 5
      - 18 * p 0 * p 1 * p 2 * q 0 * q 1 ^ 4 * q 2 - 12 * p 0 * p 1 * p 2 * q 0 ^ 3 * q 2 ^ 3
      - 18 * p 0 * p 1 * p 2 * q 0 ^ 4 * q 1 ^ 2 + 18 * p 0 * p 1 * p 2 * q 0 ^ 5 * q 2
      - 2 * p 0 * p 1 ^ 2 * q 1 * q 2 ^ 5 - 18 * p 0 * p 1 ^ 2 * q 0 * q 1 ^ 3 * q 2 ^ 2
      + 12 * p 0 * p 1 ^ 2 * q 0 ^ 2 * q 1 * q 2 ^ 3 + 6 * p 0 * p 1 ^ 2 * q 0 ^ 3 * q 1 ^ 3
      - 18 * p 0 * p 1 ^ 2 * q 0 ^ 4 * q 1 * q 2 - 2 * p 0 ^ 2 * p 2 * q 1 * q 2 ^ 5
      - 6 * p 0 ^ 2 * p 2 * q 1 ^ 5 * q 2 - 12 * p 0 ^ 2 * p 2 * q 0 * q 1 ^ 3 * q 2 ^ 2
      - 12 * p 0 ^ 2 * p 2 * q 0 ^ 2 * q 1 * q 2 ^ 3 - 12 * p 0 ^ 2 * p 2 * q 0 ^ 3 * q 1 ^ 3
      + 54 * p 0 ^ 2 * p 2 * q 0 ^ 4 * q 1 * q 2 - p 0 ^ 2 * p 1 * q 2 ^ 6
      - 9 * p 0 ^ 2 * p 1 * q 1 ^ 4 * q 2 ^ 2 + 12 * p 0 ^ 2 * p 1 * q 0 * q 1 ^ 2 * q 2 ^ 3
      - 9 * p 0 ^ 2 * p 1 * q 0 ^ 2 * q 2 ^ 4 + 9 * p 0 ^ 2 * p 1 * q 0 ^ 2 * q 1 ^ 4
      - 60 * p 0 ^ 2 * p 1 * q 0 ^ 3 * q 1 ^ 2 * q 2 + 33 * p 0 ^ 2 * p 1 * q 0 ^ 4 * q 2 ^ 2
      + 9 * p 0 ^ 2 * p 1 * q 0 ^ 6 - p 0 ^ 3 * q 1 ^ 3 * q 2 ^ 3
      - 3 * p 0 ^ 3 * q 0 * q 1 * q 2 ^ 4 - 69 * p 0 ^ 3 * q 0 ^ 2 * q 1 ^ 3 * q 2
      + 78 * p 0 ^ 3 * q 0 ^ 3 * q 1 * q 2 ^ 2 + 33 * p 0 ^ 3 * q 0 ^ 5 * q 1
    ) * hp +
    (
      -(p 2 ^ 6 * q 1 * q 2 ^ 2) - p 2 ^ 6 * q 0 ^ 2 * q 1 - 2 * p 1 * p 2 ^ 5 * q 2 ^ 3
      - 2 * p 1 * p 2 ^ 5 * q 0 * q 1 ^ 2 - 2 * p 1 * p 2 ^ 5 * q 0 ^ 2 * q 2
      + p 1 ^ 6 * q 1 ^ 3 - p 0 * p 2 ^ 5 * q 1 ^ 3 - 12 * p 0 * p 2 ^ 5 * q 0 * q 1 * q 2
      - 12 * p 0 * p 1 * p 2 ^ 4 * q 1 ^ 2 * q 2 - 20 * p 0 * p 1 * p 2 ^ 4 * q 0 * q 2 ^ 2
      - 4 * p 0 * p 1 * p 2 ^ 4 * q 0 ^ 3 - 26 * p 0 ^ 2 * p 2 ^ 4 * q 1 * q 2 ^ 2
      - 6 * p 0 ^ 2 * p 2 ^ 4 * q 0 ^ 2 * q 1 - 14 * p 0 ^ 2 * p 1 * p 2 ^ 3 * q 2 ^ 3
      - 6 * p 0 ^ 2 * p 1 * p 2 ^ 3 * q 0 * q 1 ^ 2
      - 30 * p 0 ^ 2 * p 1 * p 2 ^ 3 * q 0 ^ 2 * q 2 - 3 * p 0 ^ 2 * p 1 ^ 4 * q 1 * q 2 ^ 2
      + 9 * p 0 ^ 2 * p 1 ^ 4 * q 0 ^ 2 * q 1 - 7 * p 0 ^ 3 * p 2 ^ 3 * q 1 ^ 3
      - 44 * p 0 ^ 3 * p 2 ^ 3 * q 0 * q 1 * q 2 - 8 * p 0 ^ 3 * p 1 * p 2 ^ 2 * q 1 ^ 2 * q 2
      - 24 * p 0 ^ 3 * p 1 * p 2 ^ 2 * q 0 * q 2 ^ 2 + 8 * p 0 ^ 3 * p 1 * p 2 ^ 2 * q 0 ^ 3
      - 2 * p 0 ^ 3 * p 1 ^ 3 * q 2 ^ 3 + 6 * p 0 ^ 3 * p 1 ^ 3 * q 0 * q 1 ^ 2
      - 18 * p 0 ^ 3 * p 1 ^ 3 * q 0 ^ 2 * q 2 - 25 * p 0 ^ 4 * p 2 ^ 2 * q 1 * q 2 ^ 2
      - 33 * p 0 ^ 4 * p 2 ^ 2 * q 0 ^ 2 * q 1 - 12 * p 0 ^ 4 * p 1 * p 2 * q 2 ^ 3
      - 36 * p 0 ^ 4 * p 1 * p 2 * q 0 * q 1 ^ 2 + 36 * p 0 ^ 4 * p 1 * p 2 * q 0 ^ 2 * q 2
      + 3 * p 0 ^ 4 * p 1 ^ 2 * q 1 ^ 3 - 36 * p 0 ^ 4 * p 1 ^ 2 * q 0 * q 1 * q 2
      - 6 * p 0 ^ 5 * p 2 * q 1 ^ 3 - 12 * p 0 ^ 5 * p 1 * q 1 ^ 2 * q 2
      + 12 * p 0 ^ 5 * p 1 * q 0 * q 2 ^ 2 - 36 * p 0 ^ 5 * p 1 * q 0 ^ 3
      - 60 * p 0 ^ 6 * q 0 ^ 2 * q 1
    ) * hq

lemma blLaw2_cubic {R : Type*} [CommRing R] {p q : Fin 3 → R}
    (hp : isCubicTriple p) (hq : isCubicTriple q) : isCubicTriple (blLaw2 p q) := by
  unfold isCubicTriple blLaw2 at *
  linear_combination
    (
      -(p 2 ^ 3 * q 1 ^ 6) - 6 * p 2 ^ 3 * q 0 * q 1 ^ 4 * q 2
      + 3 * p 2 ^ 3 * q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2 + 5 * p 2 ^ 3 * q 0 ^ 3 * q 2 ^ 3
      + 12 * p 2 ^ 3 * q 0 ^ 4 * q 1 ^ 2 - 3 * p 2 ^ 3 * q 0 ^ 5 * q 2
      + 2 * p 1 * p 2 ^ 2 * q 1 ^ 5 * q 2 + 4 * p 1 * p 2 ^ 2 * q 0 * q 1 ^ 3 * q 2 ^ 2
      - 12 * p 1 * p 2 ^ 2 * q 0 ^ 2 * q 1 * q 2 ^ 3 - 8 * p 1 * p 2 ^ 2 * q 0 ^ 3 * q 1 ^ 3
      + 12 * p 1 * p 2 ^ 2 * q 0 ^ 4 * q 1 * q 2 + 9 * p 1 ^ 2 * p 2 * q 0 * q 1 ^ 2 * q 2 ^ 3
      + 3 * p 1 ^ 2 * p 2 * q 0 ^ 2 * q 2 ^ 4 - 12 * p 1 ^ 2 * p 2 * q 0 ^ 3 * q 1 ^ 2 * q 2
      + 3 * p 1 ^ 2 * p 2 * q 0 ^ 4 * q 2 ^ 2 - 2 * p 1 ^ 3 * q 1 ^ 3 * q 2 ^ 3
      - 6 * p 1 ^ 3 * q 0 * q 1 * q 2 ^ 4 - 6 * p 1 ^ 3 * q 0 ^ 3 * q 1 * q 2 ^ 2
      - 9 * p 0 * p 2 ^ 2 * q 1 ^ 4 * q 2 ^ 2 + 9 * p 0 * p 2 ^ 2 * q 0 * q 1 ^ 2 * q 2 ^ 3
      + 3 * p 0 * p 2 ^ 2 * q 0 ^ 2 * q 2 ^ 4 + 9 * p 0 * p 2 ^ 2 * q 0 ^ 2 * q 1 ^ 4
      - 24 * p 0 * p 2 ^ 2 * q 0 ^ 3 * q 1 ^ 2 * q 2 + 27 * p 0 * p 2 ^ 2 * q 0 ^ 4 * q 2 ^ 2
      - 6 * p 0 * p 1 * p 2 * q 1 ^ 3 * q 2 ^ 3 - 6 * p 0 * p 1 * p 2 * q 0 * q 1 * q 2 ^ 4
      + 36 * p 0 * p 1 * p 2 * q 0 ^ 2 * q 1 ^ 3 * q 2
      - 54 * p 0 * p 1 * p 2 * q 0 ^ 3 * q 1 * q 2 ^ 2 + 6 * p 0 * p 1 ^ 2 * q 1 ^ 2 * q 2 ^ 4
      + 6 * p 0 * p 1 ^ 2 * q 0 * q 2 ^ 5 + 36 * p 0 * p 1 ^ 2 * q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2
      + 6 * p 0 * p 1 ^ 2 * q 0 ^ 3 * q 2 ^ 3 + 3 * p 0 ^ 2 * p 2 * q 1 ^ 2 * q 2 ^ 4
      - 36 * p 0 ^ 2 * p 2 * q 0 * q 1 ^ 4 * q 2
      + 36 * p 0 ^ 2 * p 2 * q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2
      + 12 * p 0 ^ 2 * p 2 * q 0 ^ 3 * q 2 ^ 3 + 9 * p 0 ^ 2 * p 2 * q 0 ^ 4 * q 1 ^ 2
      + 36 * p 0 ^ 2 * p 2 * q 0 ^ 5 * q 2 - 6 * p 0 ^ 2 * p 1 * q 1 * q 2 ^ 5
      - 36 * p 0 ^ 2 * p 1 * q 0 * q 1 ^ 3 * q 2 ^ 2
      - 18 * p 0 ^ 2 * p 1 * q 0 ^ 4 * q 1 * q 2 + p 0 ^ 3 * q 2 ^ 6
      + 12 * p 0 ^ 3 * q 1 ^ 4 * q 2 ^ 2 + 21 * p 0 ^ 3 * q 0 * q 1 ^ 2 * q 2 ^ 3
      - 24 * p 0 ^ 3 * q 0 ^ 2 * q 2 ^ 4 - 12 * p 0 ^ 3 * q 0 ^ 3 * q 1 ^ 2 * q 2
      - 6 * p 0 ^ 3 * q 0 ^ 4 * q 2 ^ 2 + 27 * p 0 ^ 3 * q 0 ^ 6
    ) * hp +
    (
      -(p 2 ^ 6 * q 0 ^ 3) + 6 * p 1 * p 2 ^ 5 * q 0 ^ 2 * q 1 + p 1 ^ 6 * q 2 ^ 3
      - 12 * p 0 * p 2 ^ 5 * q 0 * q 1 ^ 2 - 3 * p 0 * p 2 ^ 5 * q 0 ^ 2 * q 2
      + 8 * p 0 * p 1 * p 2 ^ 4 * q 1 ^ 3 + 12 * p 0 * p 1 * p 2 ^ 4 * q 0 * q 1 * q 2
      - 12 * p 0 ^ 2 * p 2 ^ 4 * q 1 ^ 2 * q 2 - 3 * p 0 ^ 2 * p 2 ^ 4 * q 0 * q 2 ^ 2
      - 9 * p 0 ^ 2 * p 2 ^ 4 * q 0 ^ 3 + 6 * p 0 ^ 2 * p 1 * p 2 ^ 3 * q 1 * q 2 ^ 2
      + 36 * p 0 ^ 2 * p 1 * p 2 ^ 3 * q 0 ^ 2 * q 1 - 9 * p 0 ^ 2 * p 1 ^ 4 * q 0 * q 2 ^ 2
      - 2 * p 0 ^ 3 * p 2 ^ 3 * q 2 ^ 3 - 48 * p 0 ^ 3 * p 2 ^ 3 * q 0 * q 1 ^ 2
      - 15 * p 0 ^ 3 * p 2 ^ 3 * q 0 ^ 2 * q 2 + 8 * p 0 ^ 3 * p 1 * p 2 ^ 2 * q 1 ^ 3
      + 24 * p 0 ^ 3 * p 1 * p 2 ^ 2 * q 0 * q 1 * q 2 + 6 * p 0 ^ 3 * p 1 ^ 3 * q 1 * q 2 ^ 2
      + 6 * p 0 ^ 4 * p 2 ^ 2 * q 0 * q 2 ^ 2 - 27 * p 0 ^ 4 * p 2 ^ 2 * q 0 ^ 3
      - 18 * p 0 ^ 4 * p 1 * p 2 * q 1 * q 2 ^ 2 + 54 * p 0 ^ 4 * p 1 * p 2 * q 0 ^ 2 * q 1
      - 6 * p 0 ^ 4 * p 1 ^ 2 * q 2 ^ 3 + 27 * p 0 ^ 4 * p 1 ^ 2 * q 0 ^ 2 * q 2
      + 6 * p 0 ^ 5 * p 2 * q 2 ^ 3 - 36 * p 0 ^ 5 * p 2 * q 0 * q 1 ^ 2
      - 36 * p 0 ^ 5 * p 2 * q 0 ^ 2 * q 2 - 36 * p 0 ^ 5 * p 1 * q 0 * q 1 * q 2
      + 12 * p 0 ^ 6 * q 1 ^ 2 * q 2 + 33 * p 0 ^ 6 * q 0 * q 2 ^ 2 - 27 * p 0 ^ 6 * q 0 ^ 3
    ) * hq

lemma blLaw_cross {R : Type*} [CommRing R] {p q : Fin 3 → R}
    (hp : isCubicTriple p) (hq : isCubicTriple q) (i j : Fin 3) :
    blLaw1 p q i * blLaw2 p q j = blLaw1 p q j * blLaw2 p q i := by
  unfold isCubicTriple at hp hq
  fin_cases i <;> fin_cases j <;> (simp only [Fin.isValue, blLaw1, blLaw2]; try rfl)
  · linear_combination
      (
        -(p 2 * q 0 * q 2 ^ 3) + 3 * p 2 * q 0 ^ 2 * q 1 ^ 2 + 3 * p 2 * q 0 ^ 3 * q 2
        + p 1 * q 1 * q 2 ^ 3 - 3 * p 1 * q 0 * q 1 ^ 3 - 3 * p 1 * q 0 ^ 2 * q 1 * q 2
        - p 0 * q 2 ^ 4 + 6 * p 0 * q 0 ^ 2 * q 2 ^ 2 + 3 * p 0 * q 0 ^ 4
      ) * hp +
      (
        p 2 ^ 4 * q 0 - p 1 * p 2 ^ 3 * q 1 + p 0 * p 2 ^ 3 * q 2 + 3 * p 0 * p 1 ^ 3 * q 1
        - 6 * p 0 ^ 2 * p 2 ^ 2 * q 0 + 3 * p 0 ^ 2 * p 1 * p 2 * q 1
        - 3 * p 0 ^ 2 * p 1 ^ 2 * q 2 - 3 * p 0 ^ 3 * p 2 * q 2 - 3 * p 0 ^ 4 * q 0
      ) * hq
  · linear_combination
      (
        p 2 * q 1 * q 2 ^ 3 - 3 * p 2 * q 0 * q 1 ^ 3 - 3 * p 2 * q 0 ^ 2 * q 1 * q 2
        + p 1 * q 2 ^ 4 - 3 * p 1 * q 0 * q 1 ^ 2 * q 2 - 3 * p 1 * q 0 ^ 2 * q 2 ^ 2
        + 3 * p 0 * q 1 ^ 3 * q 2 - 3 * p 0 * q 0 * q 1 * q 2 ^ 2 - 3 * p 0 * q 0 ^ 3 * q 1
      ) * hp +
      (
        -(p 2 ^ 4 * q 1) - p 1 * p 2 ^ 3 * q 2 + 3 * p 0 * p 1 ^ 3 * q 2
        + 6 * p 0 ^ 2 * p 2 ^ 2 * q 1 + 3 * p 0 ^ 2 * p 1 * p 2 * q 2 + 3 * p 0 ^ 4 * q 1
      ) * hq
  · linear_combination
      (
        p 2 * q 0 * q 2 ^ 3 - 3 * p 2 * q 0 ^ 2 * q 1 ^ 2 - 3 * p 2 * q 0 ^ 3 * q 2
        - p 1 * q 1 * q 2 ^ 3 + 3 * p 1 * q 0 * q 1 ^ 3 + 3 * p 1 * q 0 ^ 2 * q 1 * q 2
        + p 0 * q 2 ^ 4 - 6 * p 0 * q 0 ^ 2 * q 2 ^ 2 - 3 * p 0 * q 0 ^ 4
      ) * hp +
      (
        -(p 2 ^ 4 * q 0) + p 1 * p 2 ^ 3 * q 1 - p 0 * p 2 ^ 3 * q 2 - 3 * p 0 * p 1 ^ 3 * q 1
        + 6 * p 0 ^ 2 * p 2 ^ 2 * q 0 - 3 * p 0 ^ 2 * p 1 * p 2 * q 1
        + 3 * p 0 ^ 2 * p 1 ^ 2 * q 2 + 3 * p 0 ^ 3 * p 2 * q 2 + 3 * p 0 ^ 4 * q 0
      ) * hq
  · linear_combination
      (
        -(p 2 * q 2 ^ 4) + 3 * p 2 * q 0 * q 1 ^ 2 * q 2 + 3 * p 2 * q 0 ^ 2 * q 2 ^ 2
        - 3 * p 0 * q 1 ^ 2 * q 2 ^ 2 + 9 * p 0 * q 0 ^ 2 * q 1 ^ 2 + 12 * p 0 * q 0 ^ 3 * q 2
      ) * hp +
      (
        p 2 ^ 4 * q 2 + 3 * p 0 * p 2 ^ 3 * q 0 - 6 * p 0 ^ 2 * p 2 ^ 2 * q 2
        - 9 * p 0 ^ 2 * p 1 ^ 2 * q 0 - 9 * p 0 ^ 3 * p 2 * q 0 - 3 * p 0 ^ 4 * q 2
      ) * hq
  · linear_combination
      (
        -(p 2 * q 1 * q 2 ^ 3) + 3 * p 2 * q 0 * q 1 ^ 3 + 3 * p 2 * q 0 ^ 2 * q 1 * q 2
        - p 1 * q 2 ^ 4 + 3 * p 1 * q 0 * q 1 ^ 2 * q 2 + 3 * p 1 * q 0 ^ 2 * q 2 ^ 2
        - 3 * p 0 * q 1 ^ 3 * q 2 + 3 * p 0 * q 0 * q 1 * q 2 ^ 2 + 3 * p 0 * q 0 ^ 3 * q 1
      ) * hp +
      (
        p 2 ^ 4 * q 1 + p 1 * p 2 ^ 3 * q 2 - 3 * p 0 * p 1 ^ 3 * q 2
        - 6 * p 0 ^ 2 * p 2 ^ 2 * q 1 - 3 * p 0 ^ 2 * p 1 * p 2 * q 2 - 3 * p 0 ^ 4 * q 1
      ) * hq
  · linear_combination
      (
        p 2 * q 2 ^ 4 - 3 * p 2 * q 0 * q 1 ^ 2 * q 2 - 3 * p 2 * q 0 ^ 2 * q 2 ^ 2
        + 3 * p 0 * q 1 ^ 2 * q 2 ^ 2 - 9 * p 0 * q 0 ^ 2 * q 1 ^ 2 - 12 * p 0 * q 0 ^ 3 * q 2
      ) * hp +
      (
        -(p 2 ^ 4 * q 2) - 3 * p 0 * p 2 ^ 3 * q 0 + 6 * p 0 ^ 2 * p 2 ^ 2 * q 2
        + 9 * p 0 ^ 2 * p 1 ^ 2 * q 0 + 9 * p 0 ^ 3 * p 2 * q 0 + 3 * p 0 ^ 4 * q 2
      ) * hq

def blSix {R : Type*} [CommRing R] (p q : Fin 3 → R) : Fin 6 → R
  | ⟨0, _⟩ => blLaw1 p q 0
  | ⟨1, _⟩ => blLaw1 p q 1
  | ⟨2, _⟩ => blLaw1 p q 2
  | ⟨3, _⟩ => blLaw2 p q 0
  | ⟨4, _⟩ => blLaw2 p q 1
  | ⟨5, _⟩ => blLaw2 p q 2

lemma blSix_of_lt {R : Type*} [CommRing R] (p q : Fin 3 → R) (m : Fin 6) (hm : m.1 < 3) :
    blSix p q m = blLaw1 p q ⟨m.1, hm⟩ := by
  rcases m with ⟨n, hn⟩; interval_cases n <;> rfl

lemma blSix_of_ge {R : Type*} [CommRing R] (p q : Fin 3 → R) (m : Fin 6) (hm : ¬ m.1 < 3) :
    blSix p q m = blLaw2 p q ⟨m.1 - 3, by omega⟩ := by
  rcases m with ⟨n, hn⟩; interval_cases n <;> rfl

lemma blSix_field_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {p q : Fin 3 → F}
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hpnz : ∃ i, p i ≠ 0) (hqnz : ∃ i, q i ≠ 0) :
    ∃ m : Fin 6, blSix p q m ≠ 0 := by
  have norm_pt : ∀ {v : Fin 3 → F}, isCubicTriple v → (∃ i, v i ≠ 0) →
      (∃ u : F, u ≠ 0 ∧ v = fun i => u * (![0, 1, 0] : Fin 3 → F) i) ∨
      (∃ (u x y : F), u ≠ 0 ∧ y ^ 2 = x ^ 3 + x ∧ v = fun i => u * (![x, y, 1] : Fin 3 → F) i) := by
    intro v hv ⟨i, hi⟩
    by_cases hv2 : v 2 = 0
    · left
      have hv0 : v 0 = 0 := eq_zero_of_pow_eq_zero (n := 3) (by
        unfold isCubicTriple at hv; rw [hv2] at hv; linear_combination -hv)
      have hv1 : v 1 ≠ 0 := by fin_cases i <;> simp_all
      refine ⟨v 1, hv1, funext fun k => by fin_cases k <;> simp [hv0, hv2]⟩
    · right
      refine ⟨v 2, v 0 / v 2, v 1 / v 2, hv2, ?_, funext fun k => ?_⟩
      · unfold isCubicTriple at hv; field_simp; linear_combination hv
      · fin_cases k <;> simp [mul_div_cancel₀ _ hv2]
  have reduce_scale : ∀ {u w : F} {p' q' : Fin 3 → F}, u ≠ 0 → w ≠ 0 →
      (∃ m : Fin 6, blSix p' q' m ≠ 0) →
      ∃ m : Fin 6, blSix (fun i => u * p' i) (fun i => w * q' i) m ≠ 0 := by
    intro u w p' q' hu hw ⟨m, hm⟩
    have huw : u ^ 2 * w ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hw)
    refine ⟨m, ?_⟩
    fin_cases m <;> simp only [blSix, blLaw1_scale, blLaw2_scale] <;> exact mul_ne_zero huw hm
  rcases norm_pt hp hpnz with ⟨u, hu, rfl⟩ | ⟨u, x₁, y₁, hu, he1, rfl⟩ <;>
    rcases norm_pt hq hqnz with ⟨w, hw, rfl⟩ | ⟨w, x₂, y₂, hw, he2, rfl⟩
  · refine reduce_scale hu hw ⟨⟨1, by omega⟩, ?_⟩
    simp [blSix, blLaw1]
  · refine reduce_scale hu hw ⟨⟨5, by omega⟩, ?_⟩
    simp [blSix, blLaw2]
  · refine reduce_scale hu hw ⟨⟨5, by omega⟩, ?_⟩
    simp [blSix, blLaw2]
  · refine reduce_scale hu hw ?_
    by_cases hx : x₁ ≠ x₂
    · refine ⟨⟨5, by omega⟩, ?_⟩
      have hval : blSix (![x₁, y₁, 1] : Fin 3 → F) ![x₂, y₂, 1] ⟨5, by omega⟩ =
          (x₁ - x₂) ^ 3 := by
        simp only [blSix, blLaw2, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two]
        linear_combination he1 - he2
      rw [hval]; exact pow_ne_zero 3 (sub_ne_zero.mpr hx)
    · push Not at hx; subst hx
      by_cases hy : y₁ ≠ y₂
      · have hneg : y₂ = -y₁ :=
          (sq_eq_sq_iff_eq_or_eq_neg.mp (he2.trans he1.symm)).resolve_left hy.symm
        have hy10 : y₁ ≠ 0 := fun h0 => hy (by rw [hneg, h0, neg_zero])
        refine ⟨⟨4, by omega⟩, ?_⟩
        have hval : blSix (![x₁, y₁, 1] : Fin 3 → F) ![x₁, y₂, 1] ⟨4, by omega⟩ =
            -8 * y₁ ^ 3 := by
          have h0 : (![x₁, y₁, 1] : Fin 3 → F) 0 = x₁ := rfl
          have h1 : (![x₁, y₁, 1] : Fin 3 → F) 1 = y₁ := rfl
          have h2' : (![x₁, y₁, 1] : Fin 3 → F) 2 = 1 := rfl
          have g0 : (![x₁, y₂, 1] : Fin 3 → F) 0 = x₁ := rfl
          have g1 : (![x₁, y₂, 1] : Fin 3 → F) 1 = y₂ := rfl
          have g2 : (![x₁, y₂, 1] : Fin 3 → F) 2 = 1 := rfl
          dsimp only [blSix, blLaw2]; rw [h0, h1, h2', g0, g1, g2, hneg]
          linear_combination 6 * y₁ * he1
        have h8 : (-8 : F) ≠ 0 := by
          rw [show (-8 : F) = -(2 ^ 3) from by norm_num]; exact neg_ne_zero.mpr (pow_ne_zero 3 h2)
        rw [hval]; exact mul_ne_zero h8 (pow_ne_zero 3 hy10)
      · push Not at hy; subst hy
        by_cases hy0 : y₁ ≠ 0
        · refine ⟨⟨2, by omega⟩, ?_⟩
          have hval : blSix (![x₁, y₁, 1] : Fin 3 → F) ![x₁, y₁, 1] ⟨2, by omega⟩ =
              8 * y₁ ^ 3 := by
            simp only [blSix, blLaw1, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two]
            linear_combination -6 * y₁ * he1
          have h8 : (8 : F) ≠ 0 := by
            rw [show (8 : F) = 2 ^ 3 from by norm_num]; exact pow_ne_zero 3 h2
          rw [hval]; exact mul_ne_zero h8 (pow_ne_zero 3 hy0)
        · push Not at hy0
          have hx3 : x₁ ^ 3 + x₁ = 0 := by rw [← he1, hy0, zero_pow (by norm_num)]
          refine ⟨⟨1, by omega⟩, ?_⟩
          have hval : blSix (![x₁, y₁, 1] : Fin 3 → F) ![x₁, y₁, 1] ⟨1, by omega⟩ =
              3 * x₁ ^ 4 - 6 * x₁ ^ 2 - 1 := by
            simp only [blSix, blLaw1, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, hy0]
            ring
          rw [hval]; intro h0
          by_cases hx0 : x₁ = 0
          · rw [hx0] at h0; norm_num at h0
          · have hx2 : x₁ ^ 2 + 1 = 0 := mul_left_cancel₀ hx0 (by linear_combination hx3)
            have h8 : (8 : F) = 0 := by linear_combination h0 + (-3 * x₁ ^ 2 + 9) * hx2
            exact pow_ne_zero 3 h2 (by rw [show (2 : F) ^ 3 = 8 from by norm_num]; exact h8)

lemma blSix_span_eq_top {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {p q : Fin 3 → R}
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤) :
    Ideal.span (Set.range (blSix p q)) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let π : R →+* R ⧸ 𝔪 := Ideal.Quotient.mk 𝔪
  have h2F : (2 : R ⧸ 𝔪) ≠ 0 := (h2.map π).ne_zero
  have hpF : isCubicTriple (fun i => π (p i)) := by
    unfold isCubicTriple at hp ⊢
    simpa [map_sub, map_mul, map_pow] using congrArg π hp
  have hqF : isCubicTriple (fun i => π (q i)) := by
    unfold isCubicTriple at hq ⊢
    simpa [map_sub, map_mul, map_pow] using congrArg π hq
  have hpnz : ∃ i, π (p i) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : Ideal.span (Set.range p) ≤ 𝔪 := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.mp (hall i))
    exact h𝔪.ne_top (top_le_iff.mp (hps ▸ hsub))
  have hqnz : ∃ i, π (q i) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : Ideal.span (Set.range q) ≤ 𝔪 := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.mp (hall i))
    exact h𝔪.ne_top (top_le_iff.mp (hqs ▸ hsub))
  obtain ⟨m, hm⟩ := blSix_field_ne_zero h2F hpF hqF hpnz hqnz
  apply hm
  have hmap : π (blSix p q m) = blSix (fun i => π (p i)) (fun i => π (q i)) m := by
    fin_cases m <;> simp [blSix, blLaw1_map, blLaw2_map]
  rw [← hmap]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨m, rfl⟩))

noncomputable def ringHomOfTriple {K : Type} [Field K] {R : Type*} [CommRing R]
    (κ : K →+* R) (v : Fin 3 → R) (hv : isCubicTriple v) : ECoord K →+* R :=
  Ideal.Quotient.lift (cubicIdeal K) (MvPolynomial.eval₂Hom κ v) (fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul]
    have h0 : MvPolynomial.eval₂Hom κ v (cubicPoly K) = 0 := by
      unfold cubicPoly; unfold isCubicTriple at hv; simpa [map_sub, map_mul, map_pow] using hv
    rw [h0, zero_mul])

@[simp] lemma ringHomOfTriple_eVar {K : Type} [Field K] {R : Type*} [CommRing R]
    (κ : K →+* R) (v : Fin 3 → R) (hv : isCubicTriple v) (i : Fin 3) :
    ringHomOfTriple κ v hv (eVar K i) = v i := by
  change MvPolynomial.eval₂Hom κ v (MvPolynomial.X i) = v i
  simp

lemma irrelevant_map_eq_top {K : Type} [Field K] {R : Type*} [CommRing R]
    (κ : K →+* R) (v : Fin 3 → R) (hv : isCubicTriple v)
    (hspan : Ideal.span (Set.range v) = ⊤) :
    (HomogeneousIdeal.irrelevant (EGrad K)).toIdeal.map (ringHomOfTriple κ v hv) = ⊤ := by
  rw [eq_top_iff, ← hspan, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [← ringHomOfTriple_eVar κ v hv i]
  refine Ideal.mem_map_of_mem _ ?_
  exact HomogeneousIdeal.mem_irrelevant_of_mem (EGrad K) Nat.one_pos (eVar_mem_one K i)

noncomputable def kToΓ {K : Type} [Field K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) : K →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ tHom.appTop).hom

lemma isUnit_two_Γ {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) : IsUnit (2 : Γ(T, ⊤)) := by
  simpa [map_ofNat] using (Ne.isUnit (two_ne_zero : (2 : K) ≠ 0)).map (kToΓ tHom)

lemma basicOpen_iSup_of_span_top {T : Scheme.{0}} {α : Type*} (v : α → Γ(T, ⊤))
    (hspan : Ideal.span (Set.range v) = ⊤) : ⨆ i : α, T.basicOpen (v i) = ⊤ := by
  rw [eq_top_iff]; intro y _; rw [TopologicalSpace.Opens.mem_iSup]
  by_contra hall; push Not at hall
  refine (T.toSpecΓ y).isPrime.ne_top (top_le_iff.mp ?_)
  rw [← hspan, Ideal.span_le]; rintro _ ⟨i, rfl⟩
  have hy : y ∉ T.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (v i) := by
    rw [T.toSpecΓ_preimage_basicOpen]; exact hall i
  exact not_not.mp (show ¬ v i ∉ (T.toSpecΓ y).asIdeal from hy)

lemma isUnit_basicOpen_res (T : Scheme.{0}) (r : Γ(T, ⊤)) :
    IsUnit ((T.basicOpen r).ι.appTop.hom r) := by
  have h : IsUnit ((T.presheaf.map (homOfLE (T.basicOpen_le r)).op).hom r) :=
    T.toRingedSpace.isUnit_res_basicOpen r
  have hle : (T.basicOpen r).ι ''ᵁ ⊤ ≤ T.basicOpen r := by simp
  have heq : (T.basicOpen r).ι.appTop =
      T.presheaf.map (homOfLE (T.basicOpen_le r)).op ≫ T.presheaf.map (homOfLE hle).op := by
    rw [Scheme.Opens.ι_appTop]
    exact ((T.presheaf.map_comp _ _).symm.trans
      (congrArg T.presheaf.map (Subsingleton.elim _ _))).symm
  rw [heq]; exact h.map (T.presheaf.map (homOfLE hle).op).hom

lemma opens_inf_glue_ext {T Z : Scheme.{0}} {U₁ U₂ : T.Opens}
    {g₁ : U₁.toScheme ⟶ Z} {g₂ : U₂.toScheme ⟶ Z}
    (h : T.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ g₁ =
      T.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ g₂) :
    pullback.fst U₁.ι U₂.ι ≫ g₁ = pullback.snd U₁.ι U₂.ι ≫ g₂ := by
  have hpb := isPullback_opens_inf U₁ U₂
  rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc,
    hpb.isoPullback_hom_snd_assoc, h]

lemma isIntegral_of_iso {X Y : Scheme.{0}} (e : X ≅ Y) [IsIntegral X] : IsIntegral Y := by
  have : Nonempty Y := Nonempty.map e.hom inferInstance
  exact isIntegral_of_isOpenImmersion e.inv

noncomputable def mkEMor {K : Type} [Field K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (v : Fin 3 → Γ(T, ⊤))
    (hv : isCubicTriple v) (hspan : Ideal.span (Set.range v) = ⊤) :
    T ⟶ EScheme K :=
  Proj.fromOfGlobalSections (EGrad K) (ringHomOfTriple (kToΓ tHom) v hv)
    (irrelevant_map_eq_top (kToΓ tHom) v hv hspan)

lemma mkEMor_over {K : Type} [Field K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (v : Fin 3 → Γ(T, ⊤))
    (hv : isCubicTriple v) (hspan : Ideal.span (Set.range v) = ⊤) :
    mkEMor tHom v hv hspan ≫ eHom K = tHom := by
  change (Proj.fromOfGlobalSections (EGrad K) (ringHomOfTriple (kToΓ tHom) v hv)
      (irrelevant_map_eq_top (kToΓ tHom) v hv hspan) ≫ Proj.toSpecZero (EGrad K)) ≫
      (deg0SpecIso K).hom = tHom
  rw [Proj.fromOfGlobalSections_toSpecZero, Category.assoc]
  dsimp only [deg0SpecIso]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcomp : ((ringHomOfTriple (kToΓ tHom) v hv).comp
      (algebraMap (EGrad K 0) (ECoord K))).comp
        (RingEquiv.ofBijective (algebraMap K (EGrad K 0)) (deg0_bijective K)).toRingHom =
      kToΓ tHom := by
    ext c
    change MvPolynomial.eval₂Hom (kToΓ tHom) v (MvPolynomial.C c) = kToΓ tHom c
    simp
  change T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom _) = tHom
  rw [hcomp]
  change T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ tHom.appTop) = tHom
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  simp

lemma mkEMor_congr {K : Type} [Field K] {T : Scheme.{0}}
    {h₁ h₂ : T ⟶ Spec (CommRingCat.of K)} {v₁ v₂ : Fin 3 → Γ(T, ⊤)}
    {hv₁ : isCubicTriple v₁} {hv₂ : isCubicTriple v₂}
    {hs₁ : Ideal.span (Set.range v₁) = ⊤} {hs₂ : Ideal.span (Set.range v₂) = ⊤}
    (hh : h₁ = h₂) (hv : v₁ = v₂) :
    mkEMor h₁ v₁ hv₁ hs₁ = mkEMor h₂ v₂ hv₂ hs₂ := by
  subst hh; subst hv; rfl

lemma away_nat_comm {T' T : Scheme.{0}} (φ : T' ⟶ T) (r₁ : Γ(T, ⊤)) (r₂ : Γ(T', ⊤))
    (hpre : T'.basicOpen r₂ ≤ φ ⁻¹ᵁ T.basicOpen r₁)
    (hsub : Submonoid.powers r₁ ≤ (Submonoid.powers r₂).comap φ.appTop.hom) :
    φ.resLE (T.basicOpen r₁) (T'.basicOpen r₂) hpre ≫
      (T.isoOfEq (T.toSpecΓ_preimage_basicOpen r₁)).inv ≫
      (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen r₁) ≫ (basicOpenIsoSpecAway r₁).hom =
    (T'.isoOfEq (T'.toSpecΓ_preimage_basicOpen r₂)).inv ≫
      (T'.toSpecΓ ∣_ PrimeSpectrum.basicOpen r₂) ≫ (basicOpenIsoSpecAway r₂).hom ≫
      Spec.map (CommRingCat.ofHom (IsLocalization.map (Localization.Away r₂) φ.appTop.hom hsub)) := by
  have haway : ∀ {S : Scheme.{0}} (r : Γ(S, ⊤)),
      (basicOpenIsoSpecAway r).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (Localization.Away r))) =
      @Scheme.Opens.ι (Spec (CommRingCat.of Γ(S, ⊤))) (PrimeSpectrum.basicOpen r) := fun r => by
    simp [basicOpenIsoSpecAway]
  have hbase : ∀ {S : Scheme.{0}} (r : Γ(S, ⊤)),
      (S.isoOfEq (S.toSpecΓ_preimage_basicOpen r)).inv ≫
        (S.toSpecΓ ∣_ PrimeSpectrum.basicOpen r) ≫ (basicOpenIsoSpecAway r).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (Localization.Away r))) =
      (S.basicOpen r).ι ≫ S.toSpecΓ := fun {S} r => by
    rw [haway, show (S.toSpecΓ ∣_ PrimeSpectrum.basicOpen r) ≫
        @Scheme.Opens.ι (Spec (CommRingCat.of Γ(S, ⊤))) (PrimeSpectrum.basicOpen r) =
        (S.toSpecΓ ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Spec (.of Γ(S, ⊤))).Opens)).ι ≫ S.toSpecΓ
      from morphismRestrict_ι S.toSpecΓ (PrimeSpectrum.basicOpen r), Scheme.isoOfEq_inv_ι_assoc]
  have hb1 := hbase (S := T) r₁
  have hb2 := hbase (S := T') r₂
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (Localization.Away r₁))))]
  have hm : Spec.map (CommRingCat.ofHom
      (IsLocalization.map (Localization.Away r₂) φ.appTop.hom hsub)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (Localization.Away r₁))) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(T', ⊤) (Localization.Away r₂))) ≫
      Spec.map φ.appTop := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.map_comp,
      show CommRingCat.ofHom ((algebraMap Γ(T', ⊤) (Localization.Away r₂)).comp φ.appTop.hom) =
        φ.appTop ≫ CommRingCat.ofHom (algebraMap Γ(T', ⊤) (Localization.Away r₂)) from rfl,
      Spec.map_comp]
  simp only [Category.assoc, hm, hb1]
  rw [Scheme.Hom.resLE_comp_ι_assoc, Scheme.toSpecΓ_naturality, ← Category.assoc, ← hb2]
  simp only [Category.assoc]

lemma mkEMor_comp {K : Type} [Field K] {T' T : Scheme.{0}} (φ : T' ⟶ T)
    (tHom : T ⟶ Spec (CommRingCat.of K)) (v : Fin 3 → Γ(T, ⊤))
    (hv : isCubicTriple v) (hspan : Ideal.span (Set.range v) = ⊤) :
    φ ≫ mkEMor tHom v hv hspan =
      mkEMor (φ ≫ tHom) (fun i => φ.appTop.hom (v i))
        (by unfold isCubicTriple at hv ⊢; simpa [map_sub, map_mul, map_pow] using
              congrArg φ.appTop.hom hv)
        (by
          rw [eq_top_iff]
          have h1 : (Ideal.span (Set.range v)).map φ.appTop.hom = ⊤ := by rw [hspan, Ideal.map_top]
          rw [← h1, Ideal.map_span]
          refine Ideal.span_mono ?_
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩) := by
  have hcov' : ⨆ i : Fin 3, T'.basicOpen (φ.appTop.hom (v i)) = ⊤ := by
    refine basicOpen_iSup_of_span_top _ ?_
    rw [eq_top_iff, ← (show (Ideal.span (Set.range v)).map φ.appTop.hom = ⊤ by
      rw [hspan, Ideal.map_top]), Ideal.map_span]
    exact Ideal.span_mono (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩)
  refine Scheme.Cover.hom_ext (T'.openCoverOfIsOpenCover _ hcov') _ _ fun (i : Fin 3) => ?_
  set v' : Fin 3 → Γ(T', ⊤) := fun j => φ.appTop.hom (v j)
  have hv' : isCubicTriple v' := by
    unfold isCubicTriple at hv ⊢
    simpa [v', map_sub, map_mul, map_pow] using congrArg φ.appTop.hom hv
  have hspan' : Ideal.span (Set.range v') = ⊤ := by
    rw [eq_top_iff, ← (show (Ideal.span (Set.range v)).map φ.appTop.hom = ⊤ by
      rw [hspan, Ideal.map_top]), Ideal.map_span]
    exact Ideal.span_mono (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩)
  set f₁ := ringHomOfTriple (kToΓ tHom) v hv
  set f₂ := ringHomOfTriple (kToΓ (φ ≫ tHom)) v' hv'
  have hfcomp : φ.appTop.hom.comp f₁ = f₂ := by
    apply Ideal.Quotient.ringHom_ext; apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, f₁, f₂, ringHomOfTriple, Ideal.Quotient.lift_mk,
        MvPolynomial.eval₂Hom_C, kToΓ, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
    · intro j
      simp only [RingHom.comp_apply, f₁, f₂, ringHomOfTriple, Ideal.Quotient.lift_mk,
        MvPolynomial.eval₂Hom_X', v']
  have hf1i : f₁ (eVar K i) = v i := ringHomOfTriple_eVar _ _ _ i
  have hf2i : f₂ (eVar K i) = v' i := ringHomOfTriple_eVar _ _ _ i
  have hpre2 : T'.basicOpen (f₂ (eVar K i)) = φ ⁻¹ᵁ T.basicOpen (f₁ (eVar K i)) := by
    rw [Scheme.preimage_basicOpen, ← Scheme.Hom.appTop, hf1i, hf2i]; rfl
  have hrhs : (T'.basicOpen (f₂ (eVar K i))).ι ≫ mkEMor (φ ≫ tHom) v' hv' hspan' =
      Proj.toBasicOpenOfGlobalSections (EGrad K) f₂ rfl Nat.one_pos (eVar_mem_one K i) ≫
        (Proj.basicOpen (EGrad K) (eVar K i)).ι := by
    have h := Proj.fromOfGlobalSections_resLE (EGrad K) f₂
      (irrelevant_map_eq_top (kToΓ (φ ≫ tHom)) v' hv' hspan') Nat.one_pos (eVar_mem_one K i)
    exact (Scheme.Hom.resLE_comp_ι _ _).symm.trans (congrArg (· ≫ _) h)
  have hlhs : (T'.basicOpen (f₂ (eVar K i))).ι ≫ (φ ≫ mkEMor tHom v hv hspan) =
      (φ.resLE (T.basicOpen (f₁ (eVar K i))) (T'.basicOpen (f₂ (eVar K i))) hpre2.le ≫
        Proj.toBasicOpenOfGlobalSections (EGrad K) f₁ rfl Nat.one_pos (eVar_mem_one K i)) ≫
        (Proj.basicOpen (EGrad K) (eVar K i)).ι := by
    have h := Proj.fromOfGlobalSections_resLE (EGrad K) f₁
      (irrelevant_map_eq_top (kToΓ tHom) v hv hspan) Nat.one_pos (eVar_mem_one K i)
    rw [Category.assoc, ← h, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc]; rfl
  have hgoal : (T'.basicOpen (f₂ (eVar K i))).ι ≫ (φ ≫ mkEMor tHom v hv hspan) =
      (T'.basicOpen (f₂ (eVar K i))).ι ≫ mkEMor (φ ≫ tHom) v' hv' hspan' := by
    rw [hlhs, hrhs]
    congr 1
    have hsub12 : Submonoid.powers (f₁ (eVar K i)) ≤
        (Submonoid.powers (f₂ (eVar K i))).comap φ.appTop.hom :=
      Submonoid.powers_le.mpr (by
        change φ.appTop.hom (f₁ (eVar K i)) ∈ Submonoid.powers (f₂ (eVar K i))
        rw [← RingHom.comp_apply, hfcomp]; exact Submonoid.mem_powers _)
    have hring : (IsLocalization.map (Localization.Away (f₂ (eVar K i))) φ.appTop.hom hsub12).comp
        ((IsLocalization.map (M := Submonoid.powers (eVar K i))
          (T := Submonoid.powers (f₁ (eVar K i))) (Localization.Away (f₁ (eVar K i))) f₁
          (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
          (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
            (Localization.Away (eVar K i)))) =
        (IsLocalization.map (M := Submonoid.powers (eVar K i))
          (T := Submonoid.powers (f₂ (eVar K i))) (Localization.Away (f₂ (eVar K i))) f₂
          (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
          (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
            (Localization.Away (eVar K i))) := by
      rw [← RingHom.comp_assoc]; congr 1
      refine IsLocalization.ringHom_ext (Submonoid.powers (eVar K i)) (RingHom.ext fun a => ?_)
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        IsLocalization.map_eq, IsLocalization.map_eq, IsLocalization.map_eq,
        ← RingHom.comp_apply φ.appTop.hom f₁, hfcomp]
    have hstep := away_nat_comm φ (f₁ (eVar K i)) (f₂ (eVar K i)) hpre2.le hsub12
    let m12 := IsLocalization.map (S := Localization.Away (f₁ (eVar K i)))
      (M := Submonoid.powers (f₁ (eVar K i))) (T := Submonoid.powers (f₂ (eVar K i)))
      (Localization.Away (f₂ (eVar K i))) φ.appTop.hom hsub12
    let m1 := (IsLocalization.map (M := Submonoid.powers (eVar K i))
      (T := Submonoid.powers (f₁ (eVar K i))) (Localization.Away (f₁ (eVar K i))) f₁
      (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
      (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
        (Localization.Away (eVar K i)))
    have hsp : Spec.map (CommRingCat.ofHom (m12.comp m1)) =
        Spec.map (CommRingCat.ofHom m12) ≫ Spec.map (CommRingCat.ofHom m1) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    dsimp only [Proj.toBasicOpenOfGlobalSections]
    rw [← hring, hsp]
    have hc := congrArg (· ≫ Spec.map (CommRingCat.ofHom m1) ≫
      (Proj.basicOpenIsoSpec (EGrad K) (eVar K i) (eVar_mem_one K i) Nat.one_pos).inv) hstep
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hc
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    exact hc
  have hbo2 : T'.basicOpen (v' i) ≤ T'.basicOpen (f₂ (eVar K i)) := by rw [hf2i]
  have hfin : (T'.basicOpen (v' i)).ι ≫ (φ ≫ mkEMor tHom v hv hspan) =
      (T'.basicOpen (v' i)).ι ≫ mkEMor (φ ≫ tHom) v' hv' hspan' := by
    simpa only [Scheme.homOfLE_ι_assoc] using congrArg (T'.homOfLE hbo2 ≫ ·) hgoal
  exact hfin

lemma away_open_comm {T : Scheme.{0}} {r₁ r₂ : Γ(T, ⊤)} (hle : T.basicOpen r₂ ≤ T.basicOpen r₁)
    (locMap : Localization.Away r₂ →+* Localization.Away r₁)
    (hloc : ∀ r, locMap (algebraMap Γ(T, ⊤) (Localization.Away r₂) r) =
      algebraMap Γ(T, ⊤) (Localization.Away r₁) r) :
    T.homOfLE hle ≫ (T.isoOfEq (T.toSpecΓ_preimage_basicOpen r₁)).inv ≫
      (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen r₁) ≫ (basicOpenIsoSpecAway r₁).hom ≫
      Spec.map (CommRingCat.ofHom locMap) =
    (T.isoOfEq (T.toSpecΓ_preimage_basicOpen r₂)).inv ≫
      (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen r₂) ≫ (basicOpenIsoSpecAway r₂).hom := by
  have hbase : ∀ r : Γ(T, ⊤),
      (T.isoOfEq (T.toSpecΓ_preimage_basicOpen r)).inv ≫
        (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen r) ≫ (basicOpenIsoSpecAway r).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (Localization.Away r))) =
      (T.basicOpen r).ι ≫ T.toSpecΓ := fun r => by
    rw [show (basicOpenIsoSpecAway r).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (Localization.Away r))) =
        @Scheme.Opens.ι (Spec (CommRingCat.of Γ(T, ⊤))) (PrimeSpectrum.basicOpen r)
      from by simp [basicOpenIsoSpecAway],
      show (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen r) ≫ _ = _
      from morphismRestrict_ι T.toSpecΓ (PrimeSpectrum.basicOpen r),
      Scheme.isoOfEq_inv_ι_assoc]
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (Localization.Away r₂))))]
  have hsl : Spec.map (CommRingCat.ofHom locMap) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (Localization.Away r₂))) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (Localization.Away r₁))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext hloc
  simp only [Category.assoc, hsl, hbase, Scheme.homOfLE_ι_assoc]

lemma toBasicOpen_eq_of_locMap {K : Type} [Field K] {T : Scheme.{0}}
    (f₁ f₂ : ECoord K →+* Γ(T, ⊤)) (i : Fin 3)
    (hle : T.basicOpen (f₂ (eVar K i)) ≤ T.basicOpen (f₁ (eVar K i)))
    (locMap : Localization.Away (f₂ (eVar K i)) →+* Localization.Away (f₁ (eVar K i)))
    (hloc : ∀ r, locMap (algebraMap Γ(T, ⊤) _ r) = algebraMap Γ(T, ⊤) _ r)
    (hring : (IsLocalization.map (M := Submonoid.powers (eVar K i))
        (T := Submonoid.powers (f₁ (eVar K i))) (Localization.Away (f₁ (eVar K i))) f₁
        (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
        (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
          (Localization.Away (eVar K i))) =
      locMap.comp ((IsLocalization.map (M := Submonoid.powers (eVar K i))
        (T := Submonoid.powers (f₂ (eVar K i))) (Localization.Away (f₂ (eVar K i))) f₂
        (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
        (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
          (Localization.Away (eVar K i))))) :
    T.homOfLE hle ≫
      Proj.toBasicOpenOfGlobalSections (EGrad K) f₁ rfl Nat.one_pos (eVar_mem_one K i) =
    Proj.toBasicOpenOfGlobalSections (EGrad K) f₂ rfl Nat.one_pos (eVar_mem_one K i) := by
  have hstep := away_open_comm hle locMap hloc
  let m2 := (IsLocalization.map (M := Submonoid.powers (eVar K i))
    (T := Submonoid.powers (f₂ (eVar K i))) (Localization.Away (f₂ (eVar K i))) f₂
    (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
    (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
      (Localization.Away (eVar K i)))
  have hsp : Spec.map (CommRingCat.ofHom (locMap.comp m2)) =
      Spec.map (CommRingCat.ofHom locMap) ≫ Spec.map (CommRingCat.ofHom m2) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  dsimp only [Proj.toBasicOpenOfGlobalSections]
  rw [hring, hsp]
  have hc := congrArg (· ≫ Spec.map (CommRingCat.ofHom m2) ≫
    (Proj.basicOpenIsoSpec (EGrad K) (eVar K i) (eVar_mem_one K i) Nat.one_pos).inv) hstep
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hc
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  exact hc

lemma mkEMor_scale {K : Type} [Field K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (u : Γ(T, ⊤)ˣ) (v : Fin 3 → Γ(T, ⊤))
    (hv : isCubicTriple v) (hspan : Ideal.span (Set.range v) = ⊤) :
    mkEMor tHom (fun i => (u : Γ(T, ⊤)) * v i)
      (by unfold isCubicTriple at hv ⊢; linear_combination (u : Γ(T, ⊤)) ^ 3 * hv)
      (by
        rw [eq_top_iff, ← hspan, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        have : v i = (↑u⁻¹ : Γ(T, ⊤)) * ((u : Γ(T, ⊤)) * v i) := by simp
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) =
    mkEMor tHom v hv hspan := by
  set uv : Fin 3 → Γ(T, ⊤) := fun j => (u : Γ(T, ⊤)) * v j
  have huv_c0 : isCubicTriple uv := by
    unfold isCubicTriple at hv ⊢; linear_combination (u : Γ(T, ⊤)) ^ 3 * hv
  have huv_s0 : Ideal.span (Set.range uv) = ⊤ := by
    rw [eq_top_iff, ← hspan, Ideal.span_le]; rintro _ ⟨k, rfl⟩
    rw [show v k = (↑u⁻¹ : Γ(T, ⊤)) * uv k from by simp [uv]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  change mkEMor tHom uv huv_c0 huv_s0 = mkEMor tHom v hv hspan
  have hcov : ⨆ i : Fin 3, T.basicOpen (v i) = ⊤ := basicOpen_iSup_of_span_top v hspan
  refine Scheme.Cover.hom_ext (T.openCoverOfIsOpenCover _ hcov) _ _ fun (i : Fin 3) => ?_
  have huv_c : isCubicTriple uv := by
    unfold isCubicTriple at hv ⊢; dsimp only [uv]; linear_combination (u : Γ(T, ⊤)) ^ 3 * hv
  have huv_s : Ideal.span (Set.range uv) = ⊤ := by
    rw [eq_top_iff, ← hspan, Ideal.span_le]; rintro _ ⟨k, rfl⟩
    have hk : v k = (↑u⁻¹ : Γ(T, ⊤)) * uv k := by simp [uv]
    rw [hk]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  set f₁ := ringHomOfTriple (kToΓ tHom) uv huv_c0
  set f₂ := ringHomOfTriple (kToΓ tHom) v hv
  have hbo : T.basicOpen (uv i) = T.basicOpen (v i) := by
    change T.basicOpen ((u : Γ(T, ⊤)) * v i) = T.basicOpen (v i)
    rw [Scheme.basicOpen_mul, T.basicOpen_of_isUnit u.isUnit, top_inf_eq]
  have hf1_homog : ∀ {n : ℕ} {a : ECoord K}, a ∈ EGrad K n →
      f₁ a = (u : Γ(T, ⊤)) ^ n * f₂ a := by
    rintro n _ ⟨p, hp, rfl⟩
    have hph : p.IsHomogeneous n := hp
    change MvPolynomial.eval₂Hom (kToΓ tHom) uv p =
      (u : Γ(T, ⊤)) ^ n * MvPolynomial.eval₂Hom (kToΓ tHom) v p
    rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j : Fin 3, m j = n := homog_sum hph (MvPolynomial.mem_support_iff.mp hm)
    rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial]
    have hpr : (m.prod fun j e => (u : Γ(T, ⊤)) ^ e * v j ^ e) =
        (u : Γ(T, ⊤)) ^ n * (m.prod fun j e => v j ^ e) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp),
        Finsupp.prod_fintype _ _ (fun _ => by simp),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    simp only [uv, mul_pow]; rw [hpr]; ring
  let locMap : Localization.Away (f₂ (eVar K i)) →+* Localization.Away (f₁ (eVar K i)) :=
    IsLocalization.Away.lift (f₂ (eVar K i)) (by
      have hu1 : IsUnit (algebraMap Γ(T, ⊤) (Localization.Away (f₁ (eVar K i))) (u : Γ(T, ⊤))) :=
        u.isUnit.map _
      have huv : IsUnit (algebraMap Γ(T, ⊤) (Localization.Away (f₁ (eVar K i))) (f₁ (eVar K i))) :=
        IsLocalization.map_units _ ⟨f₁ (eVar K i), Submonoid.mem_powers _⟩
      have heq : f₂ (eVar K i) = (↑u⁻¹ : Γ(T, ⊤)) * f₁ (eVar K i) := by
        rw [ringHomOfTriple_eVar, ringHomOfTriple_eVar]
        dsimp only [uv]; rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [heq, map_mul]; exact (u⁻¹.isUnit.map _).mul huv)
  have hring' :
      (IsLocalization.map (M := Submonoid.powers (eVar K i))
        (T := Submonoid.powers (f₁ (eVar K i))) (Localization.Away (f₁ (eVar K i))) f₁
        (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
          (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
            (Localization.Away (eVar K i))) =
      locMap.comp ((IsLocalization.map (M := Submonoid.powers (eVar K i))
        (T := Submonoid.powers (f₂ (eVar K i))) (Localization.Away (f₂ (eVar K i))) f₂
        (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
          (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
            (Localization.Away (eVar K i)))) := by
    ext x
    obtain ⟨⟨d, num, den, ⟨m, (hm : (eVar K i) ^ m = den.1)⟩⟩, rfl⟩ :=
      HomogeneousLocalization.mk_surjective x
    simp only [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    rw [IsLocalization.map_mk', IsLocalization.map_mk']
    let d1 : Submonoid.powers (f₁ (eVar K i)) :=
      ⟨f₁ den.1, ⟨m, by dsimp only; rw [← map_pow, hm]⟩⟩
    let d2 : Submonoid.powers (f₂ (eVar K i)) :=
      ⟨f₂ den.1, ⟨m, by dsimp only; rw [← map_pow, hm]⟩⟩
    change IsLocalization.mk' (Localization.Away (f₁ (eVar K i))) (f₁ num.1) d1 =
      locMap (IsLocalization.mk' (Localization.Away (f₂ (eVar K i))) (f₂ num.1) d2)
    have hloc_alg : ∀ r : Γ(T, ⊤),
        locMap (algebraMap Γ(T, ⊤) (Localization.Away (f₂ (eVar K i))) r) =
          algebraMap Γ(T, ⊤) (Localization.Away (f₁ (eVar K i))) r :=
      IsLocalization.Away.lift_eq _ _
    apply (IsLocalization.map_units (Localization.Away (f₁ (eVar K i))) d1).mul_right_injective
    have hden2_unit : IsUnit (locMap (algebraMap Γ(T, ⊤) _ (f₂ den.1))) := by
      rw [hloc_alg]
      have : f₂ den.1 = (↑u⁻¹ : Γ(T, ⊤)) ^ d * f₁ den.1 := by
        rw [hf1_homog den.2, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
      rw [this, map_mul]
      exact ((u⁻¹ ^ d).isUnit.map _).mul
        (IsLocalization.map_units (Localization.Away (f₁ (eVar K i))) d1)
    dsimp only; rw [IsLocalization.mk'_spec', hf1_homog num.2]
    have hmk2 := congrArg locMap (IsLocalization.mk'_spec' (Localization.Away (f₂ (eVar K i)))
      (f₂ num.1) d2)
    simp only [map_mul, hloc_alg] at hmk2
    change algebraMap Γ(T, ⊤) _ (↑u ^ d * f₂ num.1) = algebraMap Γ(T, ⊤) _ (f₁ den.1) * _
    rw [hf1_homog den.2, map_mul, map_mul, mul_assoc]; dsimp only [d2] at hmk2; rw [hmk2]
  let Ui : (EScheme K).Opens := Proj.basicOpen (EGrad K) (eVar K i)
  have hf1i : f₁ (eVar K i) = uv i := ringHomOfTriple_eVar _ _ _ i
  have hf2i : f₂ (eVar K i) = v i := ringHomOfTriple_eVar _ _ _ i
  have hbo' : T.basicOpen (f₂ (eVar K i)) ≤ T.basicOpen (f₁ (eVar K i)) := by
    rw [hf1i, hf2i, hbo]
  have h1 := Proj.fromOfGlobalSections_resLE (EGrad K) f₁ (irrelevant_map_eq_top _ uv huv_c0 huv_s0)
    Nat.one_pos (eVar_mem_one K i)
  have h2 := Proj.fromOfGlobalSections_resLE (EGrad K) f₂ (irrelevant_map_eq_top _ v hv hspan)
    Nat.one_pos (eVar_mem_one K i)
  have hl : (T.basicOpen (f₂ (eVar K i))).ι ≫ mkEMor tHom uv huv_c0 huv_s0 =
      (T.homOfLE hbo' ≫ Proj.toBasicOpenOfGlobalSections (EGrad K) f₁ rfl Nat.one_pos
        (eVar_mem_one K i)) ≫ Ui.ι := by
    have h1' : (T.basicOpen (f₁ (eVar K i))).ι ≫ mkEMor tHom uv huv_c0 huv_s0 =
        Proj.toBasicOpenOfGlobalSections (EGrad K) f₁ rfl Nat.one_pos (eVar_mem_one K i) ≫ Ui.ι :=
      (Scheme.Hom.resLE_comp_ι _ _).symm.trans (congrArg (· ≫ Ui.ι) h1)
    exact ((Scheme.homOfLE_ι_assoc T hbo' _).symm.trans
      (congrArg (T.homOfLE hbo' ≫ ·) h1')).trans (Category.assoc _ _ _).symm
  have hr : (T.basicOpen (f₂ (eVar K i))).ι ≫ mkEMor tHom v hv hspan =
      Proj.toBasicOpenOfGlobalSections (EGrad K) f₂ rfl Nat.one_pos (eVar_mem_one K i) ≫ Ui.ι :=
    (Scheme.Hom.resLE_comp_ι _ _).symm.trans (congrArg (· ≫ Ui.ι) h2)
  have hsuff : (T.basicOpen (f₂ (eVar K i))).ι ≫ mkEMor tHom uv huv_c0 huv_s0 =
      (T.basicOpen (f₂ (eVar K i))).ι ≫ mkEMor tHom v hv hspan := by
    rw [hl, hr]
    exact congrArg (· ≫ Ui.ι)
      (toBasicOpen_eq_of_locMap f₁ f₂ i hbo' locMap (IsLocalization.Away.lift_eq _ _) hring')
  have hle2 : T.basicOpen (v i) ≤ T.basicOpen (f₂ (eVar K i)) := (congrArg T.basicOpen hf2i).ge
  have hfin := congrArg (T.homOfLE hle2 ≫ ·) hsuff
  rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc] at hfin
  exact hfin

lemma mkEMor_scale_eq {K : Type} [Field K] {T : Scheme.{0}}
    {h₁ h₂ : T ⟶ Spec (CommRingCat.of K)} (u : Γ(T, ⊤)ˣ)
    {v₁ v₂ : Fin 3 → Γ(T, ⊤)}
    {hv₁ : isCubicTriple v₁} {hv₂ : isCubicTriple v₂}
    {hs₁ : Ideal.span (Set.range v₁) = ⊤} {hs₂ : Ideal.span (Set.range v₂) = ⊤}
    (hh : h₁ = h₂) (hv : ∀ j, v₁ j = (u : Γ(T, ⊤)) * v₂ j) :
    mkEMor h₁ v₁ hv₁ hs₁ = mkEMor h₂ v₂ hv₂ hs₂ :=
  (mkEMor_congr hh (funext hv)).trans (mkEMor_scale h₂ u v₂ hv₂ hs₂)

noncomputable abbrev chartOpen (K : Type) [Field K] (i : Fin 3) : (EScheme K).Opens :=
  Proj.basicOpen (EGrad K) (eVar K i)

lemma chartOpen_iSup (K : Type) [Field K] : ⨆ i : Fin 3, chartOpen K i = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [TopologicalSpace.Opens.mem_iSup]
  by_contra hall; push Not at hall
  apply x.not_irrelevant_le
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ha0 : (DirectSum.decompose (EGrad K) (eMk K p) 0).1 = 0 := ha
  have hp_sum := (MvPolynomial.sum_homogeneousComponent p).symm
  rw [hp_sum, map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hn0 : n = 0
  · subst hn0
    have hmem0 : eMk K (MvPolynomial.homogeneousComponent 0 p) ∈ EGrad K 0 :=
      ⟨_, MvPolynomial.homogeneousComponent_isHomogeneous 0 p, rfl⟩
    have hdec : (DirectSum.decompose (EGrad K) (eMk K p) 0).1 =
        eMk K (MvPolynomial.homogeneousComponent 0 p) := by
      let proj0 : ECoord K →+ ECoord K :=
        { toFun := fun z => (DirectSum.decompose (EGrad K) z 0).1
          map_zero' := by simp
          map_add' := fun z₁ z₂ => by simp }
      have hsum0 : (DirectSum.decompose (EGrad K)
          (∑ m ∈ Finset.range (p.totalDegree + 1), eMk K (MvPolynomial.homogeneousComponent m p)) 0).1 =
          ∑ m ∈ Finset.range (p.totalDegree + 1),
            (DirectSum.decompose (EGrad K) (eMk K (MvPolynomial.homogeneousComponent m p)) 0).1 :=
        map_sum proj0 _ _
      have h1 : (DirectSum.decompose (EGrad K) (eMk K p) 0).1 =
          (DirectSum.decompose (EGrad K)
            (∑ m ∈ Finset.range (p.totalDegree + 1),
              eMk K (MvPolynomial.homogeneousComponent m p)) 0).1 := by
        conv_lhs => rw [hp_sum, map_sum]
      rw [h1, hsum0, Finset.sum_eq_single 0]
      · rw [DirectSum.decompose_of_mem_same (EGrad K) hmem0]
      · intro m _ hm
        have hmemm : eMk K (MvPolynomial.homogeneousComponent m p) ∈ EGrad K m :=
          ⟨_, MvPolynomial.homogeneousComponent_isHomogeneous m p, rfl⟩
        have hmn : m ≠ 0 := hm
        rw [DirectSum.decompose_of_mem_ne (EGrad K) hmemm hmn]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
    change eMk K (MvPolynomial.homogeneousComponent 0 p) ∈ _
    rw [← hdec, ha0]; exact Submodule.zero_mem _
  · set q := MvPolynomial.homogeneousComponent n p
    have hqh : q.IsHomogeneous n := MvPolynomial.homogeneousComponent_isHomogeneous n p
    have hq : q ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 3 → P3 K)) := by
      rw [q.as_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hdeg : ∑ i : Fin 3, m i = n := homog_sum hqh (MvPolynomial.mem_support_iff.mp hm)
      obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, m i ≠ 0 := by
        by_contra h; push Not at h; exact hn0 (hdeg.symm.trans (Finset.sum_eq_zero h))
      have hsub : MvPolynomial.monomial m (MvPolynomial.coeff m q) =
          MvPolynomial.X i *
            MvPolynomial.monomial (m - Finsupp.single i 1) (MvPolynomial.coeff m q) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))]
      rw [hsub]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [Ideal.mem_span_range_iff_exists_fun] at hq
    obtain ⟨c, hc⟩ := hq
    rw [← hc, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hxi : eVar K i ∈ x.asHomogeneousIdeal := by
      exact not_not.mp (show ¬ eVar K i ∉ x.asHomogeneousIdeal from hall i)
    exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _ hxi

noncomputable def awayRatio (K : Type) [Field K] (i j : Fin 3) :
    HomogeneousLocalization.Away (EGrad K) (eVar K i) :=
  HomogeneousLocalization.mk
    ⟨1, ⟨eVar K j, eVar_mem_one K j⟩, ⟨eVar K i ^ 1, SetLike.pow_mem_graded 1 (eVar_mem_one K i)⟩,
      ⟨1, rfl⟩⟩

noncomputable def chartToAway (K : Type) [Field K] (i : Fin 3) :
    HomogeneousLocalization.Away (EGrad K) (eVar K i) →+* Γ(chartOpen K i, ⊤) :=
  ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (EGrad K) (eVar K i)))).inv ≫
    (Proj.basicOpenIsoSpec (EGrad K) (eVar K i) (eVar_mem_one K i) Nat.one_pos).hom.appTop).hom

noncomputable def chartCoord (K : Type) [Field K] (i : Fin 3) : Fin 3 → Γ(chartOpen K i, ⊤) :=
  fun j => chartToAway K i (awayRatio K i j)

lemma awayRatio_self (K : Type) [Field K] (i : Fin 3) : awayRatio K i i = 1 := by
  rw [HomogeneousLocalization.ext_iff_val]
  simp [awayRatio, HomogeneousLocalization.val_one]

lemma awayRatio_cubic (K : Type) [Field K] (i : Fin 3) : isCubicTriple (awayRatio K i) := by
  unfold isCubicTriple
  rw [HomogeneousLocalization.ext_iff_val]
  simp only [awayRatio, HomogeneousLocalization.val_sub, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_pow, HomogeneousLocalization.val_zero,
    HomogeneousLocalization.val_mk, Localization.mk_pow, Localization.mk_mul,
    Localization.sub_mk]
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]; simp only [pow_one]
  have hc := eVar_cubic K
  linear_combination (eVar K i) ^ 6 * hc

lemma chartCoord_cubic (K : Type) [Field K] (i : Fin 3) : isCubicTriple (chartCoord K i) := by
  unfold isCubicTriple chartCoord
  simpa [map_sub, map_mul, map_pow] using congrArg (chartToAway K i) (awayRatio_cubic K i)

lemma chartCoord_span (K : Type) [Field K] (i : Fin 3) :
    Ideal.span (Set.range (chartCoord K i)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    (by simp [chartCoord, awayRatio_self, map_one])

lemma mkEMor_chartCoord (K : Type) [Field K] (i : Fin 3) :
    mkEMor ((chartOpen K i).ι ≫ eHom K) (chartCoord K i)
      (chartCoord_cubic K i) (chartCoord_span K i) = (chartOpen K i).ι := by
  set f := ringHomOfTriple (kToΓ ((chartOpen K i).ι ≫ eHom K)) (chartCoord K i)
    (chartCoord_cubic K i)
  have hfi : f (eVar K i) = 1 := by
    rw [ringHomOfTriple_eVar]; simp [chartCoord, awayRatio_self, map_one]
  have hbo : (chartOpen K i).toScheme.basicOpen (f (eVar K i)) = ⊤ := by simp [hfi]
  have hres := Proj.fromOfGlobalSections_resLE (EGrad K) f
    (irrelevant_map_eq_top _ _ _ (chartCoord_span K i)) Nat.one_pos (eVar_mem_one K i)
  have htop : (⊤ : (chartOpen K i).toScheme.Opens).ι ≫
      mkEMor ((chartOpen K i).ι ≫ eHom K) (chartCoord K i)
        (chartCoord_cubic K i) (chartCoord_span K i) =
      (⊤ : (chartOpen K i).toScheme.Opens).ι ≫ (chartOpen K i).ι := by
    have heq : (chartOpen K i).toScheme.homOfLE hbo.ge ≫
        Proj.toBasicOpenOfGlobalSections (EGrad K) f rfl Nat.one_pos (eVar_mem_one K i) ≫
        (chartOpen K i).ι = (⊤ : (chartOpen K i).toScheme.Opens).ι ≫
        mkEMor ((chartOpen K i).ι ≫ eHom K) (chartCoord K i)
          (chartCoord_cubic K i) (chartCoord_span K i) := by
      change (chartOpen K i).toScheme.homOfLE hbo.ge ≫
        (Proj.toBasicOpenOfGlobalSections (EGrad K) f rfl Nat.one_pos (eVar_mem_one K i) ≫
          (Proj.basicOpen (EGrad K) (eVar K i)).ι) = _
      rw [← hres, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]; rfl
    rw [← heq]
    have hcomp_ring :
        (IsLocalization.map (M := Submonoid.powers (eVar K i))
          (T := Submonoid.powers (f (eVar K i)))
          (Localization.Away (f (eVar K i))) f
          (Submonoid.powers_le.mpr (Submonoid.mem_powers (f (eVar K i))))).comp
          (algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
            (Localization.Away (eVar K i))) =
        (algebraMap Γ(chartOpen K i, ⊤) (Localization.Away (f (eVar K i)))).comp
          (chartToAway K i) := by
      ext x
      obtain ⟨⟨d, ⟨num, p, hp, rfl⟩, den, ⟨m, (hm : eVar K i ^ m = den.1)⟩⟩, rfl⟩ :=
        HomogeneousLocalization.mk_surjective x
      let kToAw : K →+* HomogeneousLocalization.Away (EGrad K) (eVar K i) :=
        (HomogeneousLocalization.fromZeroRingHom (EGrad K)
          (Submonoid.powers (eVar K i))).comp (algebraMap K (EGrad K 0))
      have hf_poly : ∀ (n : ℕ) (q : P3 K) (hqh : q.IsHomogeneous n),
          chartToAway K i (HomogeneousLocalization.mk
            { deg := n
              num := ⟨eMk K q, q, hqh, rfl⟩
              den := ⟨eVar K i ^ n, eVar_pow_mem K i n⟩
              den_mem := ⟨n, rfl⟩ }) = f (eMk K q) := by
        intro n q hqh
        have hlhs : HomogeneousLocalization.mk (𝒜 := EGrad K) (x := Submonoid.powers (eVar K i))
            { deg := n
              num := ⟨eMk K q, q, hqh, rfl⟩
              den := ⟨eVar K i ^ n, eVar_pow_mem K i n⟩
              den_mem := ⟨n, rfl⟩ } =
            ∑ s ∈ q.support,
              kToAw (MvPolynomial.coeff s q) *
                ∏ j : Fin 3, (awayRatio K i j) ^ (s j) := by
          apply HomogeneousLocalization.val_injective
          have hval_sum : (∑ s ∈ q.support,
              kToAw (MvPolynomial.coeff s q) * ∏ j : Fin 3, (awayRatio K i j) ^ (s j)).val =
              ∑ s ∈ q.support, (kToAw (MvPolynomial.coeff s q)).val *
                ∏ j : Fin 3,
                  IsLocalization.mk' (Localization.Away (eVar K i)) (eVar K j)
                    ⟨eVar K i, Submonoid.mem_powers _⟩ ^ s j := by
            let vh := algebraMap (HomogeneousLocalization.Away (EGrad K) (eVar K i))
              (Localization.Away (eVar K i))
            change vh _ = _
            simp only [map_sum, map_mul, map_prod, map_pow]
            refine Finset.sum_congr rfl fun s _ => ?_
            congr 1; refine Finset.prod_congr rfl fun j _ => ?_
            simp [vh, awayRatio, HomogeneousLocalization.algebraMap_apply,
              HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
          rw [hval_sum, HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
          let dn : Submonoid.powers (eVar K i) := ⟨eVar K i ^ n, ⟨n, rfl⟩⟩
          have hqsum : IsLocalization.mk' (Localization.Away (eVar K i)) (eMk K q) dn =
              IsLocalization.mk' (Localization.Away (eVar K i))
                (∑ s ∈ q.support, eMk K (MvPolynomial.monomial s (MvPolynomial.coeff s q))) dn := by
            congr 1; conv_lhs => rw [q.as_sum, map_sum]
          have hmk_sum : ∀ (S : Finset (Fin 3 →₀ ℕ)),
              IsLocalization.mk' (Localization.Away (eVar K i))
                (∑ s ∈ S, eMk K (MvPolynomial.monomial s (MvPolynomial.coeff s q))) dn =
              ∑ s ∈ S, IsLocalization.mk' (Localization.Away (eVar K i))
                (eMk K (MvPolynomial.monomial s (MvPolynomial.coeff s q))) dn := fun S =>
            Finset.induction_on S (by simp) fun a S ha ih => by
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
              simp only [← Localization.mk_eq_mk', Localization.add_mk_self]
          rw [hqsum, hmk_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hdeg : ∑ j : Fin 3, s j = n := homog_sum hqh (MvPolynomial.mem_support_iff.mp hs)
          rw [MvPolynomial.monomial_eq, map_mul]
          have hprod : ∏ j : Fin 3,
              IsLocalization.mk' (Localization.Away (eVar K i)) (eVar K j)
                ⟨eVar K i, Submonoid.mem_powers _⟩ ^ s j =
              IsLocalization.mk' (Localization.Away (eVar K i))
                (∏ j : Fin 3, eVar K j ^ s j) dn := by
            have : ∀ (S : Finset (Fin 3)),
                ∏ j ∈ S, IsLocalization.mk' (Localization.Away (eVar K i)) (eVar K j)
                  ⟨eVar K i, Submonoid.mem_powers _⟩ ^ s j =
                IsLocalization.mk' (Localization.Away (eVar K i))
                  (∏ j ∈ S, eVar K j ^ s j)
                  (⟨eVar K i ^ (∑ j ∈ S, s j), ⟨∑ j ∈ S, s j, rfl⟩⟩ :
                    Submonoid.powers (eVar K i)) := by
              intro S; refine Finset.induction_on S (by simp)
                fun a S has ih => by
                  rw [Finset.prod_insert has, Finset.prod_insert has, Finset.sum_insert has,
                    ih, ← IsLocalization.mk'_pow]
                  simp only [← Localization.mk_eq_mk', Localization.mk_mul]
                  congr 1; ext; simp [pow_add]
            simpa [hdeg] using this Finset.univ
          rw [hprod]
          have halg : (kToAw (MvPolynomial.coeff s q)).val =
              algebraMap (ECoord K) (Localization.Away (eVar K i))
                (eMk K (MvPolynomial.C (MvPolynomial.coeff s q))) := by
            change algebraMap (ECoord K) (Localization.Away (eVar K i))
                (algebraMap K (EGrad K 0) (MvPolynomial.coeff s q)).1 = _
            exact congrArg (algebraMap (ECoord K) _) ((eMk K).commutes _).symm
          rw [halg, IsLocalization.mul_mk'_eq_mk'_of_mul]
          congr 1; simp [Finsupp.prod_fintype, map_pow, map_prod, eVar]
        conv_rhs => rw [q.as_sum]
        rw [hlhs, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_prod]
        congr 1
        · have hk : chartToAway K i (kToAw (MvPolynomial.coeff s q)) =
              kToΓ ((chartOpen K i).ι ≫ eHom K) (MvPolynomial.coeff s q) := by
            have haw : Proj.awayι (EGrad K) (eVar K i) (eVar_mem_one K i) Nat.one_pos ≫ eHom K =
                Spec.map (CommRingCat.ofHom kToAw) := by
              change (Proj.awayι (EGrad K) (eVar K i) (eVar_mem_one K i) Nat.one_pos ≫
                Proj.toSpecZero (EGrad K)) ≫ (deg0SpecIso K).hom = _
              rw [Proj.awayι_toSpecZero]; dsimp only [deg0SpecIso]
              rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
            have hiso : (Proj.basicOpenIsoSpec (EGrad K) (eVar K i) (eVar_mem_one K i)
                Nat.one_pos).hom ≫ Spec.map (CommRingCat.ofHom kToAw) =
                (chartOpen K i).ι ≫ eHom K := by
              rw [← haw]
              exact (Iso.hom_inv_id_assoc
                (Proj.basicOpenIsoSpec (EGrad K) (eVar K i) (eVar_mem_one K i) Nat.one_pos)
                ((Proj.basicOpen (EGrad K) (eVar K i)).ι ≫ eHom K)).trans rfl
            have happ := congrArg (fun g => ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop).hom
              (MvPolynomial.coeff s q)) hiso
            have hnat : ((Scheme.ΓSpecIso (.of K)).inv ≫
                ((Proj.basicOpenIsoSpec (EGrad K) (eVar K i) (eVar_mem_one K i) Nat.one_pos).hom ≫
                  Spec.map (CommRingCat.ofHom kToAw)).appTop).hom (MvPolynomial.coeff s q) =
                chartToAway K i (kToAw (MvPolynomial.coeff s q)) := by
              dsimp only [chartToAway]
              rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]; rfl
            exact hnat.symm.trans happ
          rw [hk]; change _ = MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _); simp
        · rw [Finsupp.prod_fintype _ _ (fun _ => by simp), map_prod, map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_pow (chartToAway K i), map_pow (eMk K), map_pow f]
          exact congrArg (· ^ s j) (ringHomOfTriple_eVar (kToΓ ((chartOpen K i).ι ≫ eHom K)) (chartCoord K i) (chartCoord_cubic K i) j).symm
      by_cases hden0 : den.1 = 0
      · have h0 : eVar K i ^ m = 0 := hm.trans hden0
        have hf0 : (1 : Γ(chartOpen K i, ⊤)) = 0 := by
          rw [← one_pow m, ← hfi, ← map_pow, h0, map_zero]
        have : Subsingleton (Localization.Away (f (eVar K i))) :=
          subsingleton_of_zero_eq_one (by rw [← map_one (algebraMap Γ(chartOpen K i, ⊤) _), hf0, map_zero])
        exact Subsingleton.elim _ _
      · have hmd : m = d := DirectSum.degree_eq_of_mem_mem (EGrad K)
          (hm ▸ eVar_pow_mem K i m) den.2 hden0
        subst hmd
        have hnum : (⟨eMk K p, ⟨p, hp, rfl⟩⟩ : EGrad K m) = ⟨eMk K p, ⟨p, hp, rfl⟩⟩ := rfl
        have hden_eq : den = ⟨eVar K i ^ m, eVar_pow_mem K i m⟩ := Subtype.ext hm.symm
        subst hden_eq
        change _ = algebraMap _ _ (chartToAway K i (HomogeneousLocalization.mk
          { deg := m, num := ⟨eMk K p, p, hp, rfl⟩,
            den := ⟨eVar K i ^ m, eVar_pow_mem K i m⟩, den_mem := ⟨m, rfl⟩ }))
        simp only [RingHom.comp_apply, hf_poly m p hp, HomogeneousLocalization.algebraMap_apply,
          HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
          map_pow, hfi, one_pow]
        exact IsLocalization.mk'_one (M := Submonoid.powers (f (eVar K i)))
          (Localization.Away (f (eVar K i))) _
    let r1 : Γ(chartOpen K i, ⊤) := f (eVar K i)
    let Aw := HomogeneousLocalization.Away (EGrad K) (eVar K i)
    let iso0 := Proj.basicOpenIsoSpec (EGrad K) (eVar K i) (eVar_mem_one K i) Nat.one_pos
    have haway : (chartOpen K i).toScheme.homOfLE hbo.ge ≫
        ((chartOpen K i).toScheme.isoOfEq
          ((chartOpen K i).toScheme.toSpecΓ_preimage_basicOpen r1)).inv ≫
        ((chartOpen K i).toScheme.toSpecΓ ∣_ PrimeSpectrum.basicOpen r1) ≫
        (basicOpenIsoSpecAway r1).hom ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(chartOpen K i, ⊤) (Localization.Away r1))) =
        (⊤ : (chartOpen K i).toScheme.Opens).ι ≫ (chartOpen K i).toScheme.toSpecΓ := by
      have haw : (basicOpenIsoSpecAway r1).hom ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap Γ(chartOpen K i, ⊤) (Localization.Away r1))) =
          @Scheme.Opens.ι (Spec (.of Γ(chartOpen K i, ⊤))) (PrimeSpectrum.basicOpen r1) := by
        simp [basicOpenIsoSpecAway]
      have hmr : ((chartOpen K i).toScheme.toSpecΓ ∣_ PrimeSpectrum.basicOpen r1) ≫
          @Scheme.Opens.ι (Spec (.of Γ(chartOpen K i, ⊤))) (PrimeSpectrum.basicOpen r1) =
          ((chartOpen K i).toScheme.toSpecΓ ⁻¹ᵁ
            (PrimeSpectrum.basicOpen r1 : (Spec (.of Γ(chartOpen K i, ⊤))).Opens)).ι ≫
            (chartOpen K i).toScheme.toSpecΓ :=
        morphismRestrict_ι (chartOpen K i).toScheme.toSpecΓ (PrimeSpectrum.basicOpen r1)
      rw [haw, hmr, Scheme.isoOfEq_inv_ι_assoc, Scheme.homOfLE_ι_assoc]
    let cMor : CommRingCat.of Aw ⟶ Γ(Proj.basicOpen (EGrad K) (eVar K i), ⊤) :=
      (Scheme.ΓSpecIso (.of Aw)).inv ≫ iso0.hom.appTop
    have hct : (Proj.basicOpen (EGrad K) (eVar K i)).toScheme.toSpecΓ ≫ Spec.map cMor =
        iso0.hom := by
      dsimp only [cMor]
      rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc]
      have hsp : (Spec (.of Aw)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of Aw)).inv = 𝟙 _ :=
        ΓSpec.adjunction.right_triangle_components (Opposite.op (.of Aw))
      rw [hsp, Category.comp_id]
    have hct' : (chartOpen K i).toScheme.toSpecΓ ≫ Spec.map cMor ≫ iso0.inv = 𝟙 _ :=
      (Category.assoc (Proj.basicOpen (EGrad K) (eVar K i)).toScheme.toSpecΓ
        (Spec.map cMor) iso0.inv).symm.trans ((congrArg (· ≫ iso0.inv) hct).trans iso0.hom_inv_id)
    let aMor := CommRingCat.ofHom (algebraMap Γ(chartOpen K i, ⊤) (Localization.Away r1))
    have hsp_comp : Spec.map (CommRingCat.ofHom
        ((algebraMap Γ(chartOpen K i, ⊤) (Localization.Away r1)).comp (chartToAway K i))) =
        Spec.map aMor ≫ Spec.map cMor := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp]; rfl
    have htb : (chartOpen K i).toScheme.homOfLE hbo.ge ≫
        Proj.toBasicOpenOfGlobalSections (EGrad K) f rfl Nat.one_pos (eVar_mem_one K i) =
        (⊤ : (chartOpen K i).toScheme.Opens).ι := by
      dsimp only [Proj.toBasicOpenOfGlobalSections]
      rw [hcomp_ring, hsp_comp]
      have hL : ((chartOpen K i).toScheme.homOfLE hbo.ge ≫
          ((chartOpen K i).toScheme.isoOfEq
            ((chartOpen K i).toScheme.toSpecΓ_preimage_basicOpen r1)).inv ≫
          ((chartOpen K i).toScheme.toSpecΓ ∣_ PrimeSpectrum.basicOpen r1) ≫
          (basicOpenIsoSpecAway r1).hom ≫ Spec.map aMor) ≫ (Spec.map cMor ≫ iso0.inv) =
          (⊤ : (chartOpen K i).toScheme.Opens).ι :=
        (congrArg (· ≫ (Spec.map cMor ≫ iso0.inv)) haway).trans
          ((Category.assoc _ _ _).trans ((congrArg _ hct').trans (Category.comp_id _)))
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hL
      rw [Category.assoc]
      exact hL
    exact ((Category.assoc ((chartOpen K i).toScheme.homOfLE hbo.ge) _
      (Proj.basicOpen (EGrad K) (eVar K i)).ι).symm.trans
      (congrArg (· ≫ (Proj.basicOpen (EGrad K) (eVar K i)).ι) htb))
  have htop_epi : Epi (⊤ : (chartOpen K i).toScheme.Opens).ι := by
    rw [← Scheme.topIso_hom]; infer_instance
  exact (cancel_epi (⊤ : (chartOpen K i).toScheme.Opens).ι).mp htop

lemma chartCoord_overlap (K : Type) [Field K] (i k : Fin 3) :
    ∃ u : Γ((chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens), ⊤)ˣ,
      ∀ j : Fin 3,
        ((EScheme K).homOfLE (inf_le_right : chartOpen K i ⊓ chartOpen K k ≤ chartOpen K k)).appTop.hom
          (chartCoord K k j) =
        (u : Γ((chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens), ⊤)) *
          ((EScheme K).homOfLE (inf_le_left : chartOpen K i ⊓ chartOpen K k ≤ chartOpen K i)).appTop.hom
            (chartCoord K i j) := by
  let ri := ((EScheme K).homOfLE (inf_le_left : chartOpen K i ⊓ chartOpen K k ≤ chartOpen K i)).appTop.hom
  let rk := ((EScheme K).homOfLE (inf_le_right : chartOpen K i ⊓ chartOpen K k ≤ chartOpen K k)).appTop.hom
  have hmul : ∀ j : Fin 3, rk (chartCoord K k j) = rk (chartCoord K k i) * ri (chartCoord K i j) := by
    intro j
    have hki : ∀ a b : Fin 3,
        rk (chartCoord K k a) * ri (chartCoord K i b) =
        rk (chartCoord K k b) * ri (chartCoord K i a) := by
      intro a b
      let xik : ECoord K := eVar K i * eVar K k
      have hbo_eq : ProjectiveSpectrum.basicOpen (EGrad K) xik =
          chartOpen K i ⊓ chartOpen K k :=
        ProjectiveSpectrum.basicOpen_mul (EGrad K) (eVar K i) (eVar K k)
      let toIK : HomogeneousLocalization.Away (EGrad K) xik →+*
          Γ((chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens), ⊤) :=
        (Proj.awayToSection (EGrad K) xik ≫
          (EScheme K).presheaf.map (homOfLE hbo_eq.ge).op ≫
          (chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens).topIso.inv).hom
      have hmap_c : ∀ (c g d : Fin 3) (hxc : xik = eVar K c * eVar K g)
          (hle : chartOpen K i ⊓ chartOpen K k ≤ chartOpen K c),
          ((EScheme K).homOfLE hle).appTop.hom (chartCoord K c d) =
          toIK (HomogeneousLocalization.awayMap (EGrad K) (eVar_mem_one K g) hxc
            (awayRatio K c d)) := by
        intro c g d hxc hle
        have h1 : chartToAway K c =
            (Proj.awayToSection (EGrad K) (eVar K c) ≫ (chartOpen K c).topIso.inv).hom :=
          congrArg CommRingCat.Hom.hom (by
            change (Scheme.ΓSpecIso _).inv ≫
              (Proj.basicOpenIsoSpec (EGrad K) (eVar K c) (eVar_mem_one K c)
                Nat.one_pos).hom.appTop = _
            rw [Proj.basicOpenIsoSpec_hom, Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top,
              Iso.inv_hom_id_assoc]; rfl)
        have h2 := Proj.awayMap_awayToSection (EGrad K) (eVar_mem_one K g) hxc
        dsimp [chartCoord, toIK]
        rw [h1]
        have hhom : (Proj.awayToSection (EGrad K) (eVar K c) ≫ (chartOpen K c).topIso.inv) ≫
            ((EScheme K).homOfLE hle).appTop =
            CommRingCat.ofHom (HomogeneousLocalization.awayMap (EGrad K) (eVar_mem_one K g) hxc) ≫
              Proj.awayToSection (EGrad K) xik ≫
              (EScheme K).presheaf.map (homOfLE hbo_eq.ge).op ≫
              (chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens).topIso.inv := by
          have ha : Proj.awayToSection (EGrad K) (eVar K c) ≫
              ((chartOpen K c).topIso.inv ≫ ((EScheme K).homOfLE hle).appTop) =
              (CommRingCat.ofHom (HomogeneousLocalization.awayMap (EGrad K) (eVar_mem_one K g) hxc) ≫
                Proj.awayToSection (EGrad K) xik) ≫
                (EScheme K).presheaf.map (homOfLE hbo_eq.ge).op ≫
                (chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens).topIso.inv := by
            have htop_hom : (chartOpen K c).topIso.inv ≫ ((EScheme K).homOfLE hle).appTop =
                (EScheme K).presheaf.map (homOfLE hle).op ≫
                  (chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens).topIso.inv := by
              rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv]
              exact (((EScheme K).presheaf.map_comp _ _).symm.trans
                (congrArg (EScheme K).presheaf.map (Subsingleton.elim _ _))).trans
                ((EScheme K).presheaf.map_comp _ _)
            have hle_bc : chartOpen K i ⊓ chartOpen K k ≤
                Proj.basicOpen (EGrad K) xik := hbo_eq.ge
            have hres_eq : (EScheme K).presheaf.map (homOfLE (Proj.basicOpen_mono (EGrad K) _ _
                ⟨eVar K g, hxc⟩)).op ≫ (EScheme K).presheaf.map (homOfLE hle_bc).op =
                (EScheme K).presheaf.map (homOfLE hle).op :=
              ((EScheme K).presheaf.map_comp _ _).symm.trans
                (congrArg (EScheme K).presheaf.map (Subsingleton.elim _ _))
            refine (congrArg (Proj.awayToSection (EGrad K) (eVar K c) ≫ ·) htop_hom).trans ?_
            rw [← hres_eq]
            have h2' := congrArg (· ≫ (EScheme K).presheaf.map (homOfLE hle_bc).op ≫
              (chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens).topIso.inv) h2.symm
            exact (Category.assoc _ _ _).symm.trans
              ((Category.assoc _ _ _).symm.trans (h2'.trans (Category.assoc _ _ _)))
          exact (Category.assoc _ _ _).trans (ha.trans (Category.assoc _ _ _))
        exact congrArg (fun φ => φ.hom (awayRatio K c d)) hhom
      have hri : ∀ d, ri (chartCoord K i d) =
          toIK (HomogeneousLocalization.awayMap (EGrad K) (eVar_mem_one K k) rfl
            (awayRatio K i d)) := fun d => hmap_c i k d rfl inf_le_left
      have hrk : ∀ d, rk (chartCoord K k d) =
          toIK (HomogeneousLocalization.awayMap (EGrad K) (eVar_mem_one K i) (mul_comm _ _)
            (awayRatio K k d)) := fun d => hmap_c k i d (mul_comm _ _) inf_le_right
      rw [hrk a, hri b, hrk b, hri a, ← map_mul, ← map_mul]
      congr 1
      rw [HomogeneousLocalization.ext_iff_val]
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul]
      rw [awayRatio, awayRatio, awayRatio, awayRatio,
        HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
        HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
        Localization.mk_mul, Localization.mk_mul]
      congr 1; ring
    have := hki j i
    simpa [chartCoord, awayRatio_self, map_one] using this
  refine ⟨⟨rk (chartCoord K k i), ri (chartCoord K i k), ?_, ?_⟩, hmul⟩
  · have := (hmul k).symm
    simpa [chartCoord, awayRatio_self, map_one] using this
  · rw [mul_comm]
    have := (hmul k).symm
    simpa [chartCoord, awayRatio_self, map_one] using this

lemma mkEMor_of_field {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    (g : Spec (CommRingCat.of L) ⟶ EScheme K)
    (hg : g ≫ eHom K = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    ∃ (v : Fin 3 → L) (hv : isCubicTriple v) (hnz : ∃ i, v i ≠ 0),
      g = mkEMor (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (fun i => (Scheme.ΓSpecIso (.of L)).inv.hom (v i))
        (by unfold isCubicTriple at hv ⊢; simpa [map_sub, map_mul, map_pow] using
              congrArg (Scheme.ΓSpecIso (.of L)).inv.hom hv)
        (let ⟨i, hi⟩ := hnz
         Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) ((Ne.isUnit hi).map _)) := by
  let pt : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
  have hmem : g pt ∈ (⊤ : (EScheme K).Opens) := trivial
  rw [← chartOpen_iSup K, TopologicalSpace.Opens.mem_iSup] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hrange : Set.range g ⊆ (chartOpen K i : Set (EScheme K)) := by
    rintro _ ⟨x, rfl⟩
    have hx : x = pt := Subsingleton.elim x pt
    rwa [hx]
  let gU : Spec (CommRingCat.of L) ⟶ (chartOpen K i).toScheme :=
    IsOpenImmersion.lift (chartOpen K i).ι g (by rwa [Scheme.Opens.range_ι])
  have hgU : gU ≫ (chartOpen K i).ι = g := IsOpenImmersion.lift_fac _ _ _
  let v : Fin 3 → L := fun j =>
    (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K i j)
  have hv : isCubicTriple v := by
    unfold isCubicTriple v
    simpa [map_sub, map_mul, map_pow] using
      congrArg (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord_cubic K i)
  have hvi : v i = 1 := by simp [v, chartCoord, awayRatio_self, map_one]
  have hnz : ∃ j, v j ≠ 0 := ⟨i, by rw [hvi]; exact one_ne_zero⟩
  refine ⟨v, hv, hnz, ?_⟩
  conv_lhs => rw [← hgU, ← mkEMor_chartCoord K i, mkEMor_comp]
  have hfv : (fun j => gU.appTop.hom (chartCoord K i j)) =
      (fun j => (Scheme.ΓSpecIso (.of L)).inv.hom (v j)) := by
    funext j; simp [v]
  have hfhom : gU ≫ (chartOpen K i).ι ≫ eHom K =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by rw [← Category.assoc, hgU, hg]
  congr 1

noncomputable def addPiece {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q) (m : Fin 6) :
    (T.basicOpen (blSix p q m)).toScheme ⟶ EScheme K :=
  let res := (T.basicOpen (blSix p q m)).ι.appTop.hom
  if hm : m.1 < 3 then
    mkEMor ((T.basicOpen (blSix p q m)).ι ≫ tHom) (fun i => res (blLaw1 p q i))
      (by have h := blLaw1_cubic hp hq; unfold isCubicTriple at h ⊢
          simpa [map_sub, map_mul, map_pow] using congrArg res h)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨⟨m.1, hm⟩, rfl⟩)
        (by dsimp only [res]; rw [← blSix_of_lt p q m hm]; exact isUnit_basicOpen_res T _))
  else
    mkEMor ((T.basicOpen (blSix p q m)).ι ≫ tHom) (fun i => res (blLaw2 p q i))
      (by have h := blLaw2_cubic hp hq; unfold isCubicTriple at h ⊢
          simpa [map_sub, map_mul, map_pow] using congrArg res h)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨⟨m.1 - 3, by omega⟩, rfl⟩)
        (by dsimp only [res]; rw [← blSix_of_ge p q m hm]; exact isUnit_basicOpen_res T _))

lemma addCover_iSup {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤) :
    ⨆ m : Fin 6, T.basicOpen (blSix p q m) = ⊤ :=
  basicOpen_iSup_of_span_top _ (blSix_span_eq_top (isUnit_two_Γ tHom) hp hq hps hqs)

lemma addPiece_compat {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤)
    (m₁ m₂ : Fin 6) :
    let cov := T.openCoverOfIsOpenCover _ (addCover_iSup tHom p q hp hq hps hqs)
    pullback.fst (cov.f m₁) (cov.f m₂) ≫ addPiece tHom p q hp hq m₁ =
      pullback.snd (cov.f m₁) (cov.f m₂) ≫ addPiece tHom p q hp hq m₂ := by
  intro cov
  let U₁ : T.Opens := T.basicOpen (blSix p q m₁)
  let U₂ : T.Opens := T.basicOpen (blSix p q m₂)
  let W : T.Opens := U₁ ⊓ U₂
  refine opens_inf_glue_ext ?_
  have hres_l : ∀ s : Γ(T, ⊤),
      (T.homOfLE (inf_le_left : W ≤ U₁)).appTop.hom (U₁.ι.appTop.hom s) = W.ι.appTop.hom s :=
    fun s => by rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι]
  have hres_r : ∀ s : Γ(T, ⊤),
      (T.homOfLE (inf_le_right : W ≤ U₂)).appTop.hom (U₂.ι.appTop.hom s) = W.ι.appTop.hom s :=
    fun s => by rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι]
  have hu1 : IsUnit (W.ι.appTop.hom (blSix p q m₁)) := by
    rw [← hres_l]; exact (isUnit_basicOpen_res T _).map _
  have hu2 : IsUnit (W.ι.appTop.hom (blSix p q m₂)) := by
    rw [← hres_r]; exact (isUnit_basicOpen_res T _).map _
  have cross_eq : ∀ (i₁ i₂ : Fin 3),
      IsUnit (W.ι.appTop.hom (blLaw1 p q i₁)) →
      IsUnit (W.ι.appTop.hom (blLaw2 p q i₂)) →
      ∀ (hs1 : Ideal.span (Set.range fun i => W.ι.appTop.hom (blLaw1 p q i)) = ⊤)
        (hs2 : Ideal.span (Set.range fun i => W.ι.appTop.hom (blLaw2 p q i)) = ⊤),
      mkEMor (W.ι ≫ tHom) (fun i => W.ι.appTop.hom (blLaw1 p q i))
        (by have h := blLaw1_cubic hp hq; unfold isCubicTriple at h ⊢
            simpa [map_sub, map_mul, map_pow] using congrArg W.ι.appTop.hom h) hs1 =
      mkEMor (W.ι ≫ tHom) (fun i => W.ι.appTop.hom (blLaw2 p q i))
        (by have h := blLaw2_cubic hp hq; unfold isCubicTriple at h ⊢
            simpa [map_sub, map_mul, map_pow] using congrArg W.ι.appTop.hom h) hs2 := by
    intro i₁ i₂ hU1 hU2 hs1 hs2
    let u₁ := hU1.unit
    let c : Γ(W, ⊤) := ↑u₁⁻¹ * W.ι.appTop.hom (blLaw2 p q i₁)
    have hc_mul : ∀ i : Fin 3,
        W.ι.appTop.hom (blLaw2 p q i) = c * W.ι.appTop.hom (blLaw1 p q i) := fun i => by
      have hcr := congrArg W.ι.appTop.hom (blLaw_cross hp hq i₁ i)
      simp only [map_mul] at hcr
      dsimp only [c]; rw [mul_assoc, mul_comm (W.ι.appTop.hom (blLaw2 p q i₁)), ← hcr, ← mul_assoc]
      have hu1v : W.ι.appTop.hom (blLaw1 p q i₁) = (u₁ : Γ(W, ⊤)) := rfl
      rw [hu1v, Units.inv_mul, one_mul]
    have hc_unit : IsUnit c := isUnit_of_mul_isUnit_left (by rw [← hc_mul i₂]; exact hU2)
    have hcb1 : isCubicTriple (fun i => W.ι.appTop.hom (blLaw1 p q i)) := by
      have h := blLaw1_cubic hp hq; unfold isCubicTriple at h ⊢
      simpa [map_sub, map_mul, map_pow] using congrArg W.ι.appTop.hom h
    symm
    exact (mkEMor_congr rfl (funext hc_mul)).trans
      (mkEMor_scale (W.ι ≫ tHom) hc_unit.unit (fun i => W.ι.appTop.hom (blLaw1 p q i)) hcb1 hs1)
  have hs1_of : ∀ (k : Fin 3), IsUnit (W.ι.appTop.hom (blLaw1 p q k)) →
      Ideal.span (Set.range fun i => W.ι.appTop.hom (blLaw1 p q i)) = ⊤ := fun k hk =>
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) hk
  have hs2_of : ∀ (k : Fin 3), IsUnit (W.ι.appTop.hom (blLaw2 p q k)) →
      Ideal.span (Set.range fun i => W.ι.appTop.hom (blLaw2 p q i)) = ⊤ := fun k hk =>
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) hk
  have hl1 : IsUnit (W.ι.appTop.hom (blSix p q m₁)) := by
    have h := (isUnit_basicOpen_res T (blSix p q m₁)).map
      (T.homOfLE (inf_le_left : W ≤ U₁)).appTop.hom
    rwa [hres_l] at h
  have hl2 : IsUnit (W.ι.appTop.hom (blSix p q m₂)) := by
    have h := (isUnit_basicOpen_res T (blSix p q m₂)).map
      (T.homOfLE (inf_le_right : W ≤ U₂)).appTop.hom
    rwa [hres_r] at h
  have hhl : T.homOfLE (inf_le_left : W ≤ U₁) ≫ U₁.ι ≫ tHom = W.ι ≫ tHom :=
    Scheme.homOfLE_ι_assoc _ _ _
  have hhr : T.homOfLE (inf_le_right : W ≤ U₂) ≫ U₂.ι ≫ tHom = W.ι ≫ tHom :=
    Scheme.homOfLE_ι_assoc _ _ _
  have hcmp : ∀ {U : T.Opens} (hle : W ≤ U) (v : Fin 3 → Γ(T, ⊤))
      (hv : isCubicTriple (fun i => U.ι.appTop.hom (v i)))
      (hs : Ideal.span (Set.range fun i => U.ι.appTop.hom (v i)) = ⊤)
      (hvW : isCubicTriple (fun i => W.ι.appTop.hom (v i)))
      (hsW : Ideal.span (Set.range fun i => W.ι.appTop.hom (v i)) = ⊤),
      T.homOfLE hle ≫ mkEMor (U.ι ≫ tHom) (fun i => U.ι.appTop.hom (v i)) hv hs =
        mkEMor (W.ι ≫ tHom) (fun i => W.ι.appTop.hom (v i)) hvW hsW :=
    fun hle v hv hs _ _ => (mkEMor_comp (T.homOfLE hle) _ _ hv hs).trans
      (mkEMor_congr (Scheme.homOfLE_ι_assoc _ _ _) (funext fun i => by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι]))
  have hcbW1 : isCubicTriple (fun i => W.ι.appTop.hom (blLaw1 p q i)) := by
    have h := blLaw1_cubic hp hq; unfold isCubicTriple at h ⊢
    simpa [map_sub, map_mul, map_pow] using congrArg W.ι.appTop.hom h
  have hcbW2 : isCubicTriple (fun i => W.ι.appTop.hom (blLaw2 p q i)) := by
    have h := blLaw2_cubic hp hq; unfold isCubicTriple at h ⊢
    simpa [map_sub, map_mul, map_pow] using congrArg W.ι.appTop.hom h
  by_cases h1 : m₁.1 < 3 <;> by_cases h2 : m₂.1 < 3
  · have hu1 : IsUnit (W.ι.appTop.hom (blLaw1 p q ⟨m₁.1, h1⟩)) := by
      rwa [← blSix_of_lt p q m₁ h1]
    simp only [addPiece, dif_pos h1, dif_pos h2]
    exact (hcmp inf_le_left _ _ _ hcbW1 (hs1_of _ hu1)).trans
      (hcmp inf_le_right _ _ _ hcbW1 (hs1_of _ hu1)).symm
  · have hu1 : IsUnit (W.ι.appTop.hom (blLaw1 p q ⟨m₁.1, h1⟩)) := by
      rwa [← blSix_of_lt p q m₁ h1]
    have hu2 : IsUnit (W.ι.appTop.hom (blLaw2 p q ⟨m₂.1 - 3, by omega⟩)) := by
      rwa [← blSix_of_ge p q m₂ h2]
    simp only [addPiece, dif_pos h1, dif_neg h2]
    exact (hcmp inf_le_left _ _ _ hcbW1 (hs1_of _ hu1)).trans
      ((cross_eq _ _ hu1 hu2 (hs1_of _ hu1) (hs2_of _ hu2)).trans
        (hcmp inf_le_right _ _ _ hcbW2 (hs2_of _ hu2)).symm)
  · have hu2 : IsUnit (W.ι.appTop.hom (blLaw1 p q ⟨m₂.1, h2⟩)) := by
      rwa [← blSix_of_lt p q m₂ h2]
    have hu1 : IsUnit (W.ι.appTop.hom (blLaw2 p q ⟨m₁.1 - 3, by omega⟩)) := by
      rwa [← blSix_of_ge p q m₁ h1]
    simp only [addPiece, dif_neg h1, dif_pos h2]
    exact (hcmp inf_le_left _ _ _ hcbW2 (hs2_of _ hu1)).trans
      ((cross_eq _ _ hu2 hu1 (hs1_of _ hu2) (hs2_of _ hu1)).symm.trans
        (hcmp inf_le_right _ _ _ hcbW1 (hs1_of _ hu2)).symm)
  · have hu1 : IsUnit (W.ι.appTop.hom (blLaw2 p q ⟨m₁.1 - 3, by omega⟩)) := by
      rwa [← blSix_of_ge p q m₁ h1]
    simp only [addPiece, dif_neg h1, dif_neg h2]
    exact (hcmp inf_le_left _ _ _ hcbW2 (hs2_of _ hu1)).trans
      (hcmp inf_le_right _ _ _ hcbW2 (hs2_of _ hu1)).symm

noncomputable def addFromTriples {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤) :
    T ⟶ EScheme K :=
  (T.openCoverOfIsOpenCover _ (addCover_iSup tHom p q hp hq hps hqs)).glueMorphisms
    (addPiece tHom p q hp hq) (addPiece_compat tHom p q hp hq hps hqs)

lemma addFromTriples_over {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤) :
    addFromTriples tHom p q hp hq hps hqs ≫ eHom K = tHom := by
  refine (T.openCoverOfIsOpenCover _ (addCover_iSup tHom p q hp hq hps hqs)).hom_ext _ _
    fun (m : Fin 6) => ?_
  have hgl : (T.basicOpen (blSix p q m)).ι ≫ addFromTriples tHom p q hp hq hps hqs =
      addPiece tHom p q hp hq m :=
    Scheme.Cover.ι_glueMorphisms
      (T.openCoverOfIsOpenCover _ (addCover_iSup tHom p q hp hq hps hqs)) _ _ m
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eHom K) hgl).trans ?_)
  unfold addPiece; dsimp only
  split_ifs <;> exact mkEMor_over _ _ _ _

lemma addFromTriples_restrict_law1 {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤) (i : Fin 3) :
    (T.basicOpen (blLaw1 p q i)).ι ≫ addFromTriples tHom p q hp hq hps hqs =
      mkEMor ((T.basicOpen (blLaw1 p q i)).ι ≫ tHom)
        (fun j => (T.basicOpen (blLaw1 p q i)).ι.appTop.hom (blLaw1 p q j))
        (by have h := blLaw1_cubic hp hq; unfold isCubicTriple at h ⊢
            simpa [map_sub, map_mul, map_pow] using
              congrArg (T.basicOpen (blLaw1 p q i)).ι.appTop.hom h)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
          (isUnit_basicOpen_res T _)) := by
  let m : Fin 6 := ⟨i.1, by omega⟩
  have hmi : blSix p q m = blLaw1 p q i := by fin_cases i <;> rfl
  have hm3 : m.1 < 3 := i.2
  have hgl : (T.basicOpen (blSix p q m)).ι ≫ addFromTriples tHom p q hp hq hps hqs =
      addPiece tHom p q hp hq m :=
    Scheme.Cover.ι_glueMorphisms
      (T.openCoverOfIsOpenCover _ (addCover_iSup tHom p q hp hq hps hqs)) _ _ m
  have hp1 : addPiece tHom p q hp hq m =
      mkEMor ((T.basicOpen (blSix p q m)).ι ≫ tHom)
        (fun j => (T.basicOpen (blSix p q m)).ι.appTop.hom (blLaw1 p q j))
        (by have h := blLaw1_cubic hp hq; unfold isCubicTriple at h ⊢
            simpa [map_sub, map_mul, map_pow] using
              congrArg (T.basicOpen (blSix p q m)).ι.appTop.hom h)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
          (by dsimp only; rw [← hmi]; exact isUnit_basicOpen_res T _)) := by
    exact dif_pos hm3
  have hbo : T.basicOpen (blLaw1 p q i) ≤ T.basicOpen (blSix p q m) := by rw [hmi]
  have hcomp := congrArg (T.homOfLE hbo ≫ ·) (hgl.trans hp1)
  simpa only [Scheme.homOfLE_ι_assoc, mkEMor_comp, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι] using hcomp

lemma addFromTriples_restrict_law2 {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤) (i : Fin 3) :
    (T.basicOpen (blLaw2 p q i)).ι ≫ addFromTriples tHom p q hp hq hps hqs =
      mkEMor ((T.basicOpen (blLaw2 p q i)).ι ≫ tHom)
        (fun j => (T.basicOpen (blLaw2 p q i)).ι.appTop.hom (blLaw2 p q j))
        (by have h := blLaw2_cubic hp hq; unfold isCubicTriple at h ⊢
            simpa [map_sub, map_mul, map_pow] using
              congrArg (T.basicOpen (blLaw2 p q i)).ι.appTop.hom h)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
          (isUnit_basicOpen_res T _)) := by
  let m : Fin 6 := ⟨i.1 + 3, by omega⟩
  have hmi : blSix p q m = blLaw2 p q i := by fin_cases i <;> rfl
  have hm3 : ¬ m.1 < 3 := by change ¬ i.1 + 3 < 3; omega
  have hgl : (T.basicOpen (blSix p q m)).ι ≫ addFromTriples tHom p q hp hq hps hqs =
      addPiece tHom p q hp hq m :=
    Scheme.Cover.ι_glueMorphisms
      (T.openCoverOfIsOpenCover _ (addCover_iSup tHom p q hp hq hps hqs)) _ _ m
  have hp2 : addPiece tHom p q hp hq m =
      mkEMor ((T.basicOpen (blSix p q m)).ι ≫ tHom)
        (fun j => (T.basicOpen (blSix p q m)).ι.appTop.hom (blLaw2 p q j))
        (by have h := blLaw2_cubic hp hq; unfold isCubicTriple at h ⊢
            simpa [map_sub, map_mul, map_pow] using
              congrArg (T.basicOpen (blSix p q m)).ι.appTop.hom h)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨⟨m.1 - 3, by omega⟩, rfl⟩)
          (by dsimp only; rw [← blSix_of_ge p q m hm3]; exact isUnit_basicOpen_res T _)) := by unfold addPiece; exact dif_neg hm3
  have hbo : T.basicOpen (blLaw2 p q i) ≤ T.basicOpen (blSix p q m) := by rw [hmi]
  have hcomp := congrArg (T.homOfLE hbo ≫ ·) (hgl.trans hp2)
  simpa only [Scheme.homOfLE_ι_assoc, mkEMor_comp, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι] using hcomp

lemma addFromTriples_comp {K : Type} [Field K] [CharZero K] {T' T : Scheme.{0}}
    (φ : T' ⟶ T) (tHom : T ⟶ Spec (CommRingCat.of K)) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤) :
    φ ≫ addFromTriples tHom p q hp hq hps hqs =
      addFromTriples (φ ≫ tHom) (fun i => φ.appTop.hom (p i)) (fun i => φ.appTop.hom (q i))
        (by unfold isCubicTriple at hp ⊢; simpa [map_sub, map_mul, map_pow] using congrArg φ.appTop.hom hp)
        (by unfold isCubicTriple at hq ⊢; simpa [map_sub, map_mul, map_pow] using congrArg φ.appTop.hom hq)
        (by rw [eq_top_iff, ← (show (Ideal.span (Set.range p)).map φ.appTop.hom = ⊤ by
              rw [hps, Ideal.map_top]), Ideal.map_span]
            exact Ideal.span_mono (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
        (by rw [eq_top_iff, ← (show (Ideal.span (Set.range q)).map φ.appTop.hom = ⊤ by
              rw [hqs, Ideal.map_top]), Ideal.map_span]
            exact Ideal.span_mono (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩)) := by
  set p' : Fin 3 → Γ(T', ⊤) := fun i => φ.appTop.hom (p i)
  set q' : Fin 3 → Γ(T', ⊤) := fun i => φ.appTop.hom (q i)
  have h2 : IsUnit (2 : Γ(T', ⊤)) := isUnit_two_Γ (φ ≫ tHom)
  have hp' : isCubicTriple p' := by
    unfold isCubicTriple at hp ⊢; simpa [p', map_sub, map_mul, map_pow] using congrArg φ.appTop.hom hp
  have hq' : isCubicTriple q' := by
    unfold isCubicTriple at hq ⊢; simpa [q', map_sub, map_mul, map_pow] using congrArg φ.appTop.hom hq
  have hps' : Ideal.span (Set.range p') = ⊤ := by
    rw [eq_top_iff, ← (show (Ideal.span (Set.range p)).map φ.appTop.hom = ⊤ by
      rw [hps, Ideal.map_top]), Ideal.map_span]
    exact Ideal.span_mono (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩)
  have hqs' : Ideal.span (Set.range q') = ⊤ := by
    rw [eq_top_iff, ← (show (Ideal.span (Set.range q)).map φ.appTop.hom = ⊤ by
      rw [hqs, Ideal.map_top]), Ideal.map_span]
    exact Ideal.span_mono (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩)
  change φ ≫ addFromTriples tHom p q hp hq hps hqs =
    addFromTriples (φ ≫ tHom) p' q' hp' hq' hps' hqs'
  have hcov : ⨆ m : Fin 6, T'.basicOpen (blSix p' q' m) = ⊤ :=
    addCover_iSup (φ ≫ tHom) p' q' hp' hq' hps' hqs'
  refine (T'.openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun (m : Fin 6) => ?_
  by_cases hm : m.1 < 3
  · let i : Fin 3 := ⟨m.1, hm⟩
    have hmi : blSix p' q' m = blLaw1 p' q' i := blSix_of_lt _ _ m hm
    have hpre : T'.basicOpen (blLaw1 p' q' i) ≤ φ ⁻¹ᵁ T.basicOpen (blLaw1 p q i) := by
      rw [Scheme.preimage_basicOpen]
      exact (congrArg T'.basicOpen (blLaw1_map φ.appTop.hom p q i)).ge
    change (T'.basicOpen (blSix p' q' m)).ι ≫ _ = (T'.basicOpen (blSix p' q' m)).ι ≫ _
    have heq_i : (T'.basicOpen (blLaw1 p' q' i)).ι ≫ φ ≫ addFromTriples tHom p q hp hq hps hqs =
        (T'.basicOpen (blLaw1 p' q' i)).ι ≫ addFromTriples (φ ≫ tHom) p' q' hp' hq' hps' hqs' :=
      (Scheme.Hom.resLE_comp_ι_assoc φ hpre _).symm.trans
        ((congrArg (φ.resLE _ _ hpre ≫ ·)
            (addFromTriples_restrict_law1 tHom p q hp hq hps hqs i)).trans
          ((mkEMor_comp (φ.resLE _ _ hpre) _ _ _ _).trans
            ((mkEMor_congr (Scheme.Hom.resLE_comp_ι_assoc φ hpre tHom) (funext fun j => by
                have hc : (φ.resLE _ _ hpre).appTop.hom
                    ((T.basicOpen (blLaw1 p q i)).ι.appTop.hom (blLaw1 p q j)) =
                    (T'.basicOpen (blLaw1 p' q' i)).ι.appTop.hom
                      (φ.appTop.hom (blLaw1 p q j)) := by
                  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
                    Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
                exact hc.trans (congrArg _ (blLaw1_map φ.appTop.hom p q j)))).trans
              (addFromTriples_restrict_law1 (φ ≫ tHom) p' q' hp' hq' hps' hqs' i).symm)))
    have hle := (congrArg T'.basicOpen hmi).le
    have hfin := congrArg (T'.homOfLE hle ≫ ·) heq_i
    rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc] at hfin; exact hfin
  · let i : Fin 3 := ⟨m.1 - 3, by omega⟩
    have hmi : blSix p' q' m = blLaw2 p' q' i := blSix_of_ge _ _ m hm
    have hpre : T'.basicOpen (blLaw2 p' q' i) ≤ φ ⁻¹ᵁ T.basicOpen (blLaw2 p q i) := by
      rw [Scheme.preimage_basicOpen]
      exact (congrArg T'.basicOpen (blLaw2_map φ.appTop.hom p q i)).ge
    have heq_i : (T'.basicOpen (blLaw2 p' q' i)).ι ≫ φ ≫ addFromTriples tHom p q hp hq hps hqs =
        (T'.basicOpen (blLaw2 p' q' i)).ι ≫ addFromTriples (φ ≫ tHom) p' q' hp' hq' hps' hqs' :=
      (Scheme.Hom.resLE_comp_ι_assoc φ hpre _).symm.trans
        ((congrArg (φ.resLE _ _ hpre ≫ ·)
            (addFromTriples_restrict_law2 tHom p q hp hq hps hqs i)).trans
          ((mkEMor_comp (φ.resLE _ _ hpre) _ _ _ _).trans
            ((mkEMor_congr (Scheme.Hom.resLE_comp_ι_assoc φ hpre tHom) (funext fun j => by
                have hc : (φ.resLE _ _ hpre).appTop.hom
                    ((T.basicOpen (blLaw2 p q i)).ι.appTop.hom (blLaw2 p q j)) =
                    (T'.basicOpen (blLaw2 p' q' i)).ι.appTop.hom
                      (φ.appTop.hom (blLaw2 p q j)) := by
                  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
                    Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
                exact hc.trans (congrArg _ (blLaw2_map φ.appTop.hom p q j)))).trans
              (addFromTriples_restrict_law2 (φ ≫ tHom) p' q' hp' hq' hps' hqs' i).symm)))
    have hle := (congrArg T'.basicOpen hmi).le
    have hfin := congrArg (T'.homOfLE hle ≫ ·) heq_i
    rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc] at hfin; exact hfin

lemma addFromTriples_scale {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (tHom : T ⟶ Spec (CommRingCat.of K)) (u w : Γ(T, ⊤)ˣ) (p q : Fin 3 → Γ(T, ⊤))
    (hp : isCubicTriple p) (hq : isCubicTriple q)
    (hps : Ideal.span (Set.range p) = ⊤) (hqs : Ideal.span (Set.range q) = ⊤) :
    addFromTriples tHom (fun i => (u : Γ(T, ⊤)) * p i) (fun i => (w : Γ(T, ⊤)) * q i)
      (by unfold isCubicTriple at hp ⊢; linear_combination (u : Γ(T, ⊤)) ^ 3 * hp)
      (by unfold isCubicTriple at hq ⊢; linear_combination (w : Γ(T, ⊤)) ^ 3 * hq)
      (by rw [eq_top_iff, ← hps, Ideal.span_le]; rintro _ ⟨i, rfl⟩
          rw [show p i = ↑u⁻¹ * (↑u * p i) from by simp]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      (by rw [eq_top_iff, ← hqs, Ideal.span_le]; rintro _ ⟨i, rfl⟩
          rw [show q i = ↑w⁻¹ * (↑w * q i) from by simp]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) =
    addFromTriples tHom p q hp hq hps hqs := by
  have h2 : IsUnit (2 : Γ(T, ⊤)) := isUnit_two_Γ tHom
  have h6 := blSix_span_eq_top h2 hp hq hps hqs
  have hcov : ⨆ m : Fin 6, T.basicOpen (blSix p q m) = ⊤ := by
    exact basicOpen_iSup_of_span_top _ h6
  refine (T.openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun (m : Fin 6) => ?_
  have hup_c : isCubicTriple (fun k => (u : Γ(T, ⊤)) * p k) := by
    unfold isCubicTriple at hp ⊢; linear_combination (u : Γ(T, ⊤)) ^ 3 * hp
  have hwq_c : isCubicTriple (fun k => (w : Γ(T, ⊤)) * q k) := by
    unfold isCubicTriple at hq ⊢; linear_combination (w : Γ(T, ⊤)) ^ 3 * hq
  have hup_s : Ideal.span (Set.range fun k => (u : Γ(T, ⊤)) * p k) = ⊤ := by
    rw [eq_top_iff, ← hps, Ideal.span_le]; rintro _ ⟨k, rfl⟩
    rw [show p k = (↑u⁻¹ : Γ(T, ⊤)) * ((u : Γ(T, ⊤)) * p k) by simp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hwq_s : Ideal.span (Set.range fun k => (w : Γ(T, ⊤)) * q k) = ⊤ := by
    rw [eq_top_iff, ← hqs, Ideal.span_le]; rintro _ ⟨k, rfl⟩
    rw [show q k = (↑w⁻¹ : Γ(T, ⊤)) * ((w : Γ(T, ⊤)) * q k) by simp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  let uw : Γ(T, ⊤)ˣ := u ^ 2 * w ^ 2
  by_cases hm : m.1 < 3
  · let i : Fin 3 := ⟨m.1, hm⟩
    have hmi : blSix p q m = blLaw1 p q i := blSix_of_lt _ _ m hm
    have hbo : T.basicOpen (blLaw1 (fun k => (u : Γ(T, ⊤)) * p k) (fun k => (w : Γ(T, ⊤)) * q k) i) =
        T.basicOpen (blLaw1 p q i) := by
      rw [blLaw1_scale, show (u : Γ(T, ⊤)) ^ 2 * (w : Γ(T, ⊤)) ^ 2 = (uw : Γ(T, ⊤)) from rfl,
        Scheme.basicOpen_mul, T.basicOpen_of_isUnit uw.isUnit, top_inf_eq]
    have heq_i : (T.basicOpen (blLaw1 p q i)).ι ≫
        addFromTriples tHom (fun k => (u : Γ(T, ⊤)) * p k) (fun k => (w : Γ(T, ⊤)) * q k) hup_c hwq_c hup_s hwq_s =
        (T.basicOpen (blLaw1 p q i)).ι ≫ addFromTriples tHom p q hp hq hps hqs := by
      rw [addFromTriples_restrict_law1 tHom p q hp hq hps hqs i]
      have hl := addFromTriples_restrict_law1 tHom (fun k => (u : Γ(T, ⊤)) * p k) (fun k => (w : Γ(T, ⊤)) * q k) hup_c hwq_c hup_s hwq_s i
      have : (T.basicOpen (blLaw1 p q i)).ι = T.homOfLE hbo.ge ≫
          (T.basicOpen (blLaw1 (fun k => (u : Γ(T, ⊤)) * p k) (fun k => (w : Γ(T, ⊤)) * q k) i)).ι := by simp
      conv_lhs => rw [this, Category.assoc, hl, mkEMor_comp]
      let uwU : Γ(T.basicOpen (blLaw1 p q i), ⊤)ˣ :=
        Units.map (T.basicOpen (blLaw1 p q i)).ι.appTop.hom.toMonoidHom uw
      refine Eq.trans ?_ (mkEMor_scale ((T.basicOpen (blLaw1 p q i)).ι ≫ tHom) uwU
        (fun j => (T.basicOpen (blLaw1 p q i)).ι.appTop.hom (blLaw1 p q j)) _ _)
      refine mkEMor_congr (by rw [Scheme.homOfLE_ι_assoc]) (funext fun j => ?_)
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι,
          blLaw1_scale, map_mul]; rfl
    have hle := (congrArg T.basicOpen hmi).le
    have hfin := congrArg (T.homOfLE hle ≫ ·) heq_i
    simp only [Scheme.homOfLE_ι_assoc] at hfin; exact hfin
  · let i : Fin 3 := ⟨m.1 - 3, by omega⟩
    have hmi : blSix p q m = blLaw2 p q i := blSix_of_ge _ _ m hm
    have hbo : T.basicOpen (blLaw2 (fun k => (u : Γ(T, ⊤)) * p k) (fun k => (w : Γ(T, ⊤)) * q k) i) =
        T.basicOpen (blLaw2 p q i) := by
      rw [blLaw2_scale, show (u : Γ(T, ⊤)) ^ 2 * (w : Γ(T, ⊤)) ^ 2 = (uw : Γ(T, ⊤)) from rfl,
        Scheme.basicOpen_mul, T.basicOpen_of_isUnit uw.isUnit, top_inf_eq]
    have heq_i : (T.basicOpen (blLaw2 p q i)).ι ≫
        addFromTriples tHom (fun k => (u : Γ(T, ⊤)) * p k) (fun k => (w : Γ(T, ⊤)) * q k) hup_c hwq_c hup_s hwq_s =
        (T.basicOpen (blLaw2 p q i)).ι ≫ addFromTriples tHom p q hp hq hps hqs := by
      rw [addFromTriples_restrict_law2 tHom p q hp hq hps hqs i]
      have hl := addFromTriples_restrict_law2 tHom (fun k => (u : Γ(T, ⊤)) * p k) (fun k => (w : Γ(T, ⊤)) * q k) hup_c hwq_c hup_s hwq_s i
      have : (T.basicOpen (blLaw2 p q i)).ι = T.homOfLE hbo.ge ≫
          (T.basicOpen (blLaw2 (fun k => (u : Γ(T, ⊤)) * p k) (fun k => (w : Γ(T, ⊤)) * q k) i)).ι := by simp
      conv_lhs => rw [this, Category.assoc, hl, mkEMor_comp]
      let uwU : Γ(T.basicOpen (blLaw2 p q i), ⊤)ˣ :=
        Units.map (T.basicOpen (blLaw2 p q i)).ι.appTop.hom.toMonoidHom uw
      refine Eq.trans ?_ (mkEMor_scale ((T.basicOpen (blLaw2 p q i)).ι ≫ tHom) uwU
        (fun j => (T.basicOpen (blLaw2 p q i)).ι.appTop.hom (blLaw2 p q j)) _ _)
      refine mkEMor_congr (by rw [Scheme.homOfLE_ι_assoc]) (funext fun j => ?_)
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι,
          blLaw2_scale, map_mul]; rfl
    have hle := (congrArg T.basicOpen hmi).le
    have hfin := congrArg (T.homOfLE hle ≫ ·) heq_i
    simp only [Scheme.homOfLE_ι_assoc] at hfin; exact hfin

noncomputable def oneE (K : Type) [Field K] : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ EOver K :=
  Over.homMk
    (mkEMor (𝟙 (Spec (CommRingCat.of K)))
      (fun i => (Scheme.ΓSpecIso (.of K)).inv.hom ((![0, 1, 0] : Fin 3 → K) i))
      (by unfold isCubicTriple; simp)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩) (by simp)))
    (mkEMor_over _ _ _ _)

lemma addFromTriples_congr {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    {h₁ h₂ : T ⟶ Spec (CommRingCat.of K)} {p₁ p₂ q₁ q₂ : Fin 3 → Γ(T, ⊤)}
    {hp₁ : isCubicTriple p₁} {hp₂ : isCubicTriple p₂}
    {hq₁ : isCubicTriple q₁} {hq₂ : isCubicTriple q₂}
    {hps₁ : Ideal.span (Set.range p₁) = ⊤} {hps₂ : Ideal.span (Set.range p₂) = ⊤}
    {hqs₁ : Ideal.span (Set.range q₁) = ⊤} {hqs₂ : Ideal.span (Set.range q₂) = ⊤}
    (hh : h₁ = h₂) (hp : p₁ = p₂) (hq : q₁ = q₂) :
    addFromTriples h₁ p₁ q₁ hp₁ hq₁ hps₁ hqs₁ =
      addFromTriples h₂ p₂ q₂ hp₂ hq₂ hps₂ hqs₂ := by
  subst hh; subst hp; subst hq; rfl

lemma addFromTriples_scale_eq {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    {h₁ h₂ : T ⟶ Spec (CommRingCat.of K)} (u w : Γ(T, ⊤)ˣ)
    {p₁ p₂ q₁ q₂ : Fin 3 → Γ(T, ⊤)}
    {hp₁ : isCubicTriple p₁} {hp₂ : isCubicTriple p₂}
    {hq₁ : isCubicTriple q₁} {hq₂ : isCubicTriple q₂}
    {hps₁ : Ideal.span (Set.range p₁) = ⊤} {hps₂ : Ideal.span (Set.range p₂) = ⊤}
    {hqs₁ : Ideal.span (Set.range q₁) = ⊤} {hqs₂ : Ideal.span (Set.range q₂) = ⊤}
    (hh : h₁ = h₂) (hp : ∀ a, p₁ a = (u : Γ(T, ⊤)) * p₂ a)
    (hq : ∀ a, q₁ a = (w : Γ(T, ⊤)) * q₂ a) :
    addFromTriples h₁ p₁ q₁ hp₁ hq₁ hps₁ hqs₁ =
      addFromTriples h₂ p₂ q₂ hp₂ hq₂ hps₂ hqs₂ :=
  (addFromTriples_congr hh (funext hp) (funext hq)).trans
    (addFromTriples_scale h₂ u w p₂ q₂ hp₂ hq₂ hps₂ hqs₂)

def negTriple {R : Type*} [CommRing R] (v : Fin 3 → R) : Fin 3 → R :=
  fun j => if j = 1 then -v 1 else v j

lemma negTriple_cubic {R : Type*} [CommRing R] {v : Fin 3 → R} (hv : isCubicTriple v) :
    isCubicTriple (negTriple v) := by
  unfold isCubicTriple at hv ⊢; unfold negTriple
  simp only [ite_true, if_neg (by omega : (0 : Fin 3) ≠ 1),
    if_neg (by omega : (2 : Fin 3) ≠ 1), neg_sq]
  exact hv

lemma negTriple_span {R : Type*} [CommRing R] {v : Fin 3 → R}
    (hs : Ideal.span (Set.range v) = ⊤) : Ideal.span (Set.range (negTriple v)) = ⊤ := by
  rw [eq_top_iff, ← hs, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = 1
  · subst hj
    have hm : negTriple v 1 ∈ Ideal.span (Set.range (negTriple v)) := Ideal.subset_span ⟨1, rfl⟩
    simpa [negTriple] using Submodule.neg_mem _ hm
  · exact Ideal.subset_span ⟨j, by simp [negTriple, hj]⟩

noncomputable def invPiece (K : Type) [Field K] (i : Fin 3) :
    (chartOpen K i).toScheme ⟶ EScheme K :=
  mkEMor ((chartOpen K i).ι ≫ eHom K) (negTriple (chartCoord K i))
    (negTriple_cubic (chartCoord_cubic K i)) (negTriple_span (chartCoord_span K i))

lemma invPiece_compat (K : Type) [Field K] (i k : Fin 3) :
    let cov := (EScheme K).openCoverOfIsOpenCover _ (chartOpen_iSup K)
    pullback.fst (cov.f i) (cov.f k) ≫ invPiece K i =
      pullback.snd (cov.f i) (cov.f k) ≫ invPiece K k := by
  intro cov
  let W := chartOpen K i ⊓ chartOpen K k
  refine opens_inf_glue_ext ?_
  dsimp only [invPiece]
  rw [mkEMor_comp, mkEMor_comp]
  obtain ⟨u, hu⟩ := chartCoord_overlap K i k
  symm
  refine mkEMor_scale_eq u
    ((Scheme.homOfLE_ι_assoc _ _ _).trans (Scheme.homOfLE_ι_assoc _ _ _).symm) fun j => ?_
  dsimp only [negTriple]; split_ifs with hj
  · subst hj; rw [map_neg, map_neg, hu 1, mul_neg]
  · exact hu j

noncomputable def invEMor (K : Type) [Field K] : EScheme K ⟶ EScheme K :=
  ((EScheme K).openCoverOfIsOpenCover _ (chartOpen_iSup K)).glueMorphisms
    (invPiece K) (invPiece_compat K)

lemma invEMor_restrict (K : Type) [Field K] (i : Fin 3) :
    (chartOpen K i).ι ≫ invEMor K = invPiece K i :=
  ((EScheme K).openCoverOfIsOpenCover _ (chartOpen_iSup K)).ι_glueMorphisms
    (invPiece K) (invPiece_compat K) i

lemma invEMor_over (K : Type) [Field K] : invEMor K ≫ eHom K = eHom K := by
  refine ((EScheme K).openCoverOfIsOpenCover _ (chartOpen_iSup K)).hom_ext _ _
    fun (i : Fin 3) => ?_
  exact (Category.assoc (chartOpen K i).ι (invEMor K) (eHom K)).symm.trans
    ((congrArg (· ≫ eHom K) (invEMor_restrict K i)).trans
      (mkEMor_over ((chartOpen K i).ι ≫ eHom K) (negTriple (chartCoord K i))
        (negTriple_cubic (chartCoord_cubic K i)) (negTriple_span (chartCoord_span K i))))

noncomputable def invE (K : Type) [Field K] : EOver K ⟶ EOver K :=
  Over.homMk (invEMor K) (invEMor_over K)

lemma invE_over_left (K : Type) [Field K] : (invE K).left = invEMor K := rfl

noncomputable def mulOpen (K : Type) [Field K] (ij : Fin 3 × Fin 3) :
    (EOver K ⊗ EOver K).left.Opens :=
  ((fst (EOver K) (EOver K)).left ⁻¹ᵁ chartOpen K ij.1) ⊓
    ((snd (EOver K) (EOver K)).left ⁻¹ᵁ chartOpen K ij.2)

lemma mulOpen_iSup (K : Type) [Field K] : ⨆ ij : Fin 3 × Fin 3, mulOpen K ij = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [TopologicalSpace.Opens.mem_iSup]
  have h1 : (fst (EOver K) (EOver K)).left x ∈ ⨆ i, chartOpen K i := by
    rw [chartOpen_iSup]; trivial
  have h2 : (snd (EOver K) (EOver K)).left x ∈ ⨆ j, chartOpen K j := by
    rw [chartOpen_iSup]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h1
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h2
  exact ⟨(i, j), hi, hj⟩

noncomputable def mulProj1 (K : Type) [Field K] (ij : Fin 3 × Fin 3) :
    (mulOpen K ij).toScheme ⟶ (chartOpen K ij.1).toScheme :=
  (EOver K ⊗ EOver K).left.homOfLE inf_le_left ≫
    ((fst (EOver K) (EOver K)).left ∣_ chartOpen K ij.1)

noncomputable def mulProj2 (K : Type) [Field K] (ij : Fin 3 × Fin 3) :
    (mulOpen K ij).toScheme ⟶ (chartOpen K ij.2).toScheme :=
  (EOver K ⊗ EOver K).left.homOfLE inf_le_right ≫
    ((snd (EOver K) (EOver K)).left ∣_ chartOpen K ij.2)

noncomputable def mulPiece (K : Type) [Field K] [CharZero K] (ij : Fin 3 × Fin 3) :
    (mulOpen K ij).toScheme ⟶ EScheme K :=
  addFromTriples ((mulOpen K ij).ι ≫ (EOver K ⊗ EOver K).hom)
    (fun a => (mulProj1 K ij).appTop.hom (chartCoord K ij.1 a))
    (fun a => (mulProj2 K ij).appTop.hom (chartCoord K ij.2 a))
    (by have h := chartCoord_cubic K ij.1; unfold isCubicTriple at h ⊢
        simpa [map_sub, map_mul, map_pow] using congrArg (mulProj1 K ij).appTop.hom h)
    (by have h := chartCoord_cubic K ij.2; unfold isCubicTriple at h ⊢
        simpa [map_sub, map_mul, map_pow] using congrArg (mulProj2 K ij).appTop.hom h)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨ij.1, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨ij.2, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))

lemma mulPiece_compat_aux (K : Type) [Field K] [CharZero K] (ij kl : Fin 3 × Fin 3) :
    (EOver K ⊗ EOver K).left.homOfLE (inf_le_left : mulOpen K ij ⊓ mulOpen K kl ≤ mulOpen K ij) ≫
      mulPiece K ij =
    (EOver K ⊗ EOver K).left.homOfLE (inf_le_right : mulOpen K ij ⊓ mulOpen K kl ≤ mulOpen K kl) ≫
      mulPiece K kl := by
  let W : (EOver K ⊗ EOver K).left.Opens := mulOpen K ij ⊓ mulOpen K kl
  have hl := addFromTriples_comp
    ((EOver K ⊗ EOver K).left.homOfLE (inf_le_left : W ≤ mulOpen K ij))
    ((mulOpen K ij).ι ≫ (EOver K ⊗ EOver K).hom)
    (fun a => (mulProj1 K ij).appTop.hom (chartCoord K ij.1 a))
    (fun a => (mulProj2 K ij).appTop.hom (chartCoord K ij.2 a))
    (by have h := chartCoord_cubic K ij.1; unfold isCubicTriple at h ⊢
        simpa [map_sub, map_mul, map_pow] using congrArg (mulProj1 K ij).appTop.hom h)
    (by have h := chartCoord_cubic K ij.2; unfold isCubicTriple at h ⊢
        simpa [map_sub, map_mul, map_pow] using congrArg (mulProj2 K ij).appTop.hom h)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨ij.1, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨ij.2, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))
  have hr := addFromTriples_comp
    ((EOver K ⊗ EOver K).left.homOfLE (inf_le_right : W ≤ mulOpen K kl))
    ((mulOpen K kl).ι ≫ (EOver K ⊗ EOver K).hom)
    (fun a => (mulProj1 K kl).appTop.hom (chartCoord K kl.1 a))
    (fun a => (mulProj2 K kl).appTop.hom (chartCoord K kl.2 a))
    (by have h := chartCoord_cubic K kl.1; unfold isCubicTriple at h ⊢
        simpa [map_sub, map_mul, map_pow] using congrArg (mulProj1 K kl).appTop.hom h)
    (by have h := chartCoord_cubic K kl.2; unfold isCubicTriple at h ⊢
        simpa [map_sub, map_mul, map_pow] using congrArg (mulProj2 K kl).appTop.hom h)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨kl.1, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨kl.2, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))
  obtain ⟨u, hu⟩ := chartCoord_overlap K ij.1 kl.1
  obtain ⟨w, hw⟩ := chartCoord_overlap K ij.2 kl.2
  let g₁ : W.toScheme ⟶ (chartOpen K ij.1 ⊓ chartOpen K kl.1 : (EScheme K).Opens).toScheme :=
    (fst (EOver K) (EOver K)).left.resLE _ W (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
  let g₂ : W.toScheme ⟶ (chartOpen K ij.2 ⊓ chartOpen K kl.2 : (EScheme K).Opens).toScheme :=
    (snd (EOver K) (EOver K)).left.resLE _ W (fun _ hx => ⟨hx.1.2, hx.2.2⟩)
  have hproj_eq : ∀ {π : (EOver K ⊗ EOver K).left ⟶ EScheme K} {a : Fin 3}
      {C : (EScheme K).Opens} {U : (EOver K ⊗ EOver K).left.Opens}
      (hW : W ≤ U) (hU : U ≤ π ⁻¹ᵁ chartOpen K a) (hWC : W ≤ π ⁻¹ᵁ C) (hCa : C ≤ chartOpen K a),
      (EOver K ⊗ EOver K).left.homOfLE hW ≫
        ((EOver K ⊗ EOver K).left.homOfLE hU ≫ (π ∣_ chartOpen K a)) =
      π.resLE C W hWC ≫ (EScheme K).homOfLE hCa := by
    intro π a C U hW hU hWC hCa
    apply (cancel_mono (chartOpen K a).ι).mp
    have hL : ((EOver K ⊗ EOver K).left.homOfLE hW ≫
        ((EOver K ⊗ EOver K).left.homOfLE hU ≫ (π ∣_ chartOpen K a))) ≫ (chartOpen K a).ι =
        W.ι ≫ π := by
      rw [Category.assoc, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc,
        Scheme.homOfLE_ι_assoc]
    have hR : (π.resLE C W hWC ≫ (EScheme K).homOfLE hCa) ≫ (chartOpen K a).ι = W.ι ≫ π := by
      rw [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
    exact hL.trans hR.symm
  have hg1l : (EOver K ⊗ EOver K).left.homOfLE (inf_le_left : W ≤ mulOpen K ij) ≫
      mulProj1 K ij = g₁ ≫ (EScheme K).homOfLE inf_le_left :=
    hproj_eq inf_le_left inf_le_left _ inf_le_left
  have hg1r : (EOver K ⊗ EOver K).left.homOfLE (inf_le_right : W ≤ mulOpen K kl) ≫
      mulProj1 K kl = g₁ ≫ (EScheme K).homOfLE inf_le_right :=
    hproj_eq inf_le_right inf_le_left _ inf_le_right
  have hg2l : (EOver K ⊗ EOver K).left.homOfLE (inf_le_left : W ≤ mulOpen K ij) ≫
      mulProj2 K ij = g₂ ≫ (EScheme K).homOfLE inf_le_left :=
    hproj_eq inf_le_left inf_le_right _ inf_le_left
  have hg2r : (EOver K ⊗ EOver K).left.homOfLE (inf_le_right : W ≤ mulOpen K kl) ≫
      mulProj2 K kl = g₂ ≫ (EScheme K).homOfLE inf_le_right :=
    hproj_eq inf_le_right inf_le_right _ inf_le_right
  have h1 : ∀ a, ((EOver K ⊗ EOver K).left.homOfLE (inf_le_right : W ≤ mulOpen K kl)).appTop.hom
      ((mulProj1 K kl).appTop.hom (chartCoord K kl.1 a)) =
      (Units.map g₁.appTop.hom.toMonoidHom u : Γ(W, ⊤)) *
        ((EOver K ⊗ EOver K).left.homOfLE (inf_le_left : W ≤ mulOpen K ij)).appTop.hom
          ((mulProj1 K ij).appTop.hom (chartCoord K ij.1 a)) := fun a => by
    have hL := congrArg (fun q => q.appTop.hom (chartCoord K kl.1 a)) hg1r
    have hR := congrArg (fun q => q.appTop.hom (chartCoord K ij.1 a)) hg1l
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hL hR
    rw [hL, hu a, map_mul, ← hR]; rfl
  have h2 : ∀ a, ((EOver K ⊗ EOver K).left.homOfLE (inf_le_right : W ≤ mulOpen K kl)).appTop.hom
      ((mulProj2 K kl).appTop.hom (chartCoord K kl.2 a)) =
      (Units.map g₂.appTop.hom.toMonoidHom w : Γ(W, ⊤)) *
        ((EOver K ⊗ EOver K).left.homOfLE (inf_le_left : W ≤ mulOpen K ij)).appTop.hom
          ((mulProj2 K ij).appTop.hom (chartCoord K ij.2 a)) := fun a => by
    have hL := congrArg (fun q => q.appTop.hom (chartCoord K kl.2 a)) hg2r
    have hR := congrArg (fun q => q.appTop.hom (chartCoord K ij.2 a)) hg2l
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hL hR
    rw [hL, hw a, map_mul, ← hR]; rfl
  have hhh : (EOver K ⊗ EOver K).left.homOfLE (inf_le_right : W ≤ mulOpen K kl) ≫
      (mulOpen K kl).ι ≫ (EOver K ⊗ EOver K).hom =
      (EOver K ⊗ EOver K).left.homOfLE (inf_le_left : W ≤ mulOpen K ij) ≫
      (mulOpen K ij).ι ≫ (EOver K ⊗ EOver K).hom :=
    (Scheme.homOfLE_ι_assoc _ _ _).trans (Scheme.homOfLE_ι_assoc _ _ _).symm
  exact hl.trans ((addFromTriples_scale_eq _ _ hhh h1 h2).symm.trans hr.symm)

lemma mulPiece_compat (K : Type) [Field K] [CharZero K] (ij kl : Fin 3 × Fin 3) :
    let cov := (EOver K ⊗ EOver K).left.openCoverOfIsOpenCover _ (mulOpen_iSup K)
    pullback.fst (cov.f ij) (cov.f kl) ≫ mulPiece K ij =
      pullback.snd (cov.f ij) (cov.f kl) ≫ mulPiece K kl :=
  opens_inf_glue_ext (mulPiece_compat_aux K ij kl)

noncomputable def mulEMor (K : Type) [Field K] [CharZero K] :
    (EOver K ⊗ EOver K).left ⟶ EScheme K :=
  ((EOver K ⊗ EOver K).left.openCoverOfIsOpenCover _ (mulOpen_iSup K)).glueMorphisms
    (mulPiece K) (mulPiece_compat K)

lemma mulEMor_restrict (K : Type) [Field K] [CharZero K] (ij : Fin 3 × Fin 3) :
    (mulOpen K ij).ι ≫ mulEMor K = mulPiece K ij :=
  ((EOver K ⊗ EOver K).left.openCoverOfIsOpenCover _ (mulOpen_iSup K)).ι_glueMorphisms
    (mulPiece K) (mulPiece_compat K) ij

lemma mulEMor_over (K : Type) [Field K] [CharZero K] :
    mulEMor K ≫ eHom K = (EOver K ⊗ EOver K).hom := by
  refine ((EOver K ⊗ EOver K).left.openCoverOfIsOpenCover _ (mulOpen_iSup K)).hom_ext _ _
    fun (ij : Fin 3 × Fin 3) => ?_
  exact (Category.assoc (mulOpen K ij).ι (mulEMor K) (eHom K)).symm.trans
    ((congrArg (· ≫ eHom K) (mulEMor_restrict K ij)).trans
      (addFromTriples_over _ _ _ _ _ _ _))

noncomputable def mulE (K : Type) [Field K] [CharZero K] :
    EOver K ⊗ EOver K ⟶ EOver K :=
  Over.homMk (mulEMor K) (mulEMor_over K)

lemma mulE_over_left (K : Type) [Field K] [CharZero K] : (mulE K).left = mulEMor K := rfl

def WK (K : Type) [Field K] : WeierstrassCurve K :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 0 }

lemma wk_nonsingular {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [Algebra K L]
    {x y : L} (heq : y ^ 2 = x ^ 3 + x) :
    ((WK K).toAffine.baseChange L).Nonsingular x y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [WK, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_one]
  refine ⟨by linear_combination heq, ?_⟩
  by_cases hy : y = 0
  · left; intro hx
    have h1 : (3 : L) * x ^ 2 + 1 = 0 := by linear_combination -hx
    have h2 : x ^ 3 + x = 0 := by rw [← heq, hy, zero_pow (by norm_num)]
    have hx0 : x = 0 := (mul_eq_zero.mp
      (show (2 : L) * x = 0 by linear_combination 3 * h2 - x * h1)).resolve_left two_ne_zero
    simp [hx0] at h1
  · right; intro h2y
    exact hy ((mul_eq_zero.mp (show (2 : L) * y = 0 by linear_combination h2y)).resolve_left
      two_ne_zero)

def specPt (L : Type) [Field L] : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩

noncomputable abbrev specLOver (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] :
    Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

noncomputable def mkFieldOver {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    (v : Fin 3 → L) (hv : isCubicTriple v) (hnz : ∃ i, v i ≠ 0) :
    specLOver K L ⟶ EOver K :=
  let vΓ : Fin 3 → Γ(Spec (CommRingCat.of L), ⊤) :=
    fun i => (Scheme.ΓSpecIso (.of L)).inv.hom (v i)
  have hvΓ : isCubicTriple vΓ := by
    unfold isCubicTriple at hv ⊢
    dsimp only [vΓ]
    rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hv, map_zero]
  Over.homMk
    (mkEMor (Spec.map (CommRingCat.ofHom (algebraMap K L))) vΓ hvΓ
      (let ⟨i, hi⟩ := hnz
       Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) ((Ne.isUnit hi).map _)))
    (mkEMor_over _ _ _ _)

@[simp] lemma mkFieldOver_left {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    (v : Fin 3 → L) (hv : isCubicTriple v) (hnz : ∃ i, v i ≠ 0) :
    (mkFieldOver (K := K) (L := L) v hv hnz).left =
      mkEMor (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (fun i => (Scheme.ΓSpecIso (.of L)).inv.hom (v i))
        (by unfold isCubicTriple at hv ⊢
            rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hv, map_zero])
        (let ⟨i, hi⟩ := hnz
         Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) ((Ne.isUnit hi).map _)) := rfl

lemma mkFieldOver_scale {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    {u : L} (hu : u ≠ 0) (v : Fin 3 → L) (hv : isCubicTriple v) (hnz : ∃ i, v i ≠ 0) :
    mkFieldOver (K := K) (L := L) (fun i => u * v i)
      (by unfold isCubicTriple at hv ⊢; linear_combination u ^ 3 * hv)
      (let ⟨i, hi⟩ := hnz; ⟨i, mul_ne_zero hu hi⟩) =
    mkFieldOver v hv hnz := by
  refine Over.OverMorphism.ext ?_
  let uΓ : Γ(Spec (.of L), ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (.of L)).inv.hom.toMonoidHom (Units.mk0 u hu)
  change (mkFieldOver (K := K) (L := L) (fun i => u * v i) _ _).left =
    (mkFieldOver v hv hnz).left
  rw [mkFieldOver_left, mkFieldOver_left]
  have hs := mkEMor_scale (Spec.map (CommRingCat.ofHom (algebraMap K L))) uΓ
    (fun i => (Scheme.ΓSpecIso (.of L)).inv.hom (v i))
    (by unfold isCubicTriple at hv ⊢
        rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hv, map_zero])
    (let ⟨i, hi⟩ := hnz
     Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) ((Ne.isUnit hi).map _))
  rw [← hs]; congr 1; funext i; simp [uΓ]

lemma chartCoord_pullback_unit {F : Type} [Field F] {T : Scheme.{0}}
    (tToF : T ⟶ Spec (.of F)) (v : Fin 3 → Γ(T, ⊤))
    (hv : isCubicTriple v) (hs : Ideal.span (Set.range v) = ⊤)
    (i : Fin 3) (hui : IsUnit (v i))
    (liftM : T ⟶ (chartOpen F i).toScheme)
    (hlift : liftM ≫ (chartOpen F i).ι = mkEMor tToF v hv hs) (j : Fin 3) :
    liftM.appTop.hom (chartCoord F i j) = (↑hui.unit⁻¹ : Γ(T, ⊤)) * v j := by
  set fv := ringHomOfTriple (kToΓ tToF) v hv
  have hfvi : fv (eVar F i) = v i := ringHomOfTriple_eVar _ _ _ i
  have hfvu : IsUnit (fv (eVar F i)) := hfvi.symm ▸ hui
  have hbo : T.basicOpen (fv (eVar F i)) = ⊤ := T.basicOpen_of_isUnit hfvu
  have hres := Proj.fromOfGlobalSections_resLE (EGrad F) fv
    (irrelevant_map_eq_top _ v hv hs) Nat.one_pos (eVar_mem_one F i)
  have hlift_eq : T.topIso.hom ≫ liftM =
      T.homOfLE hbo.ge ≫
        Proj.toBasicOpenOfGlobalSections (EGrad F) fv rfl Nat.one_pos (eVar_mem_one F i) := by
    apply (cancel_mono (chartOpen F i).ι).mp
    have hR1 : Proj.toBasicOpenOfGlobalSections (EGrad F) fv rfl Nat.one_pos
        (eVar_mem_one F i) ≫ (chartOpen F i).ι =
        (T.basicOpen (fv (eVar F i))).ι ≫ mkEMor tToF v hv hs :=
      (congrArg (· ≫ (Proj.basicOpen (EGrad F) (eVar F i)).ι) hres.symm).trans
        (Scheme.Hom.resLE_comp_ι _ _)
    refine (Category.assoc T.topIso.hom liftM _).trans ?_
    rw [hlift, Scheme.topIso_hom]
    exact ((Category.assoc (T.homOfLE hbo.ge) _ _).trans
      ((congrArg (T.homOfLE hbo.ge ≫ ·) hR1).trans (Scheme.homOfLE_ι_assoc _ _ _))).symm
  let locToΓ : Localization.Away (fv (eVar F i)) →+* Γ(T, ⊤) :=
    IsLocalization.Away.lift (g := RingHom.id Γ(T, ⊤)) (fv (eVar F i)) hfvu
  have hloc_id : locToΓ.comp (algebraMap Γ(T, ⊤) (Localization.Away (fv (eVar F i)))) =
      RingHom.id _ :=
    RingHom.ext fun r => IsLocalization.Away.lift_eq (fv (eVar F i)) hfvu r
  let AwF := HomogeneousLocalization.Away (EGrad F) (eVar F i)
  let mF : AwF →+* Localization.Away (fv (eVar F i)) :=
    (IsLocalization.map (M := Submonoid.powers (eVar F i))
      (T := Submonoid.powers (fv (eVar F i))) (Localization.Away (fv (eVar F i))) fv
      (Submonoid.powers_le.mpr (Submonoid.mem_powers (fv (eVar F i))))).comp
      (algebraMap AwF (Localization.Away (eVar F i)))
  let gF : AwF →+* Γ(T, ⊤) := locToΓ.comp mF
  have hbase : T.homOfLE hbo.ge ≫
      (T.isoOfEq (T.toSpecΓ_preimage_basicOpen (fv (eVar F i)))).inv ≫
      (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen (fv (eVar F i))) ≫
      (basicOpenIsoSpecAway (fv (eVar F i))).hom =
      T.topIso.hom ≫ T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom locToΓ) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(T, ⊤) (Localization.Away (fv (eVar F i))))))]
    have hl : Spec.map (CommRingCat.ofHom locToΓ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) _)) = 𝟙 _ := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hloc_id, CommRingCat.ofHom_id, Spec.map_id]
    have haw : (basicOpenIsoSpecAway (fv (eVar F i))).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) _)) =
        @Scheme.Opens.ι (Spec (.of Γ(T, ⊤))) (PrimeSpectrum.basicOpen (fv (eVar F i))) := by
      simp [basicOpenIsoSpecAway]
    have hmr : (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen (fv (eVar F i))) ≫
        @Scheme.Opens.ι (Spec (.of Γ(T, ⊤))) (PrimeSpectrum.basicOpen (fv (eVar F i))) =
        (T.toSpecΓ ⁻¹ᵁ (PrimeSpectrum.basicOpen (fv (eVar F i)) :
          (Spec (.of Γ(T, ⊤))).Opens)).ι ≫ T.toSpecΓ :=
      morphismRestrict_ι T.toSpecΓ (PrimeSpectrum.basicOpen (fv (eVar F i)))
    simp only [Category.assoc, haw, hmr, Scheme.isoOfEq_inv_ι_assoc,
      Scheme.homOfLE_ι_assoc, hl, Scheme.topIso_hom]
    exact (Category.comp_id T.toSpecΓ ▸ rfl)
  have hspec : T.topIso.hom ≫ liftM ≫
      (Proj.basicOpenIsoSpec (EGrad F) (eVar F i) (eVar_mem_one F i) Nat.one_pos).hom =
      T.topIso.hom ≫ T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom gF) := by
    refine (Category.assoc T.topIso.hom liftM _).symm.trans ?_
    rw [hlift_eq]
    let isoF := Proj.basicOpenIsoSpec (EGrad F) (eVar F i) (eVar_mem_one F i) Nat.one_pos
    have htb : Proj.toBasicOpenOfGlobalSections (EGrad F) fv rfl Nat.one_pos (eVar_mem_one F i) ≫
        isoF.hom = (T.isoOfEq (T.toSpecΓ_preimage_basicOpen (fv (eVar F i)))).inv ≫
          (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen (fv (eVar F i))) ≫
          (basicOpenIsoSpecAway (fv (eVar F i))).hom ≫ Spec.map (CommRingCat.ofHom mF) := by
      dsimp only [Proj.toBasicOpenOfGlobalSections, isoF]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine (Category.assoc (T.homOfLE hbo.ge) _ isoF.hom).trans ?_
    rw [htb]
    have hgF_sp : Spec.map (CommRingCat.ofHom gF) =
        Spec.map (CommRingCat.ofHom locToΓ) ≫ Spec.map (CommRingCat.ofHom mF) := by
      rw [← Spec.map_comp]; rfl
    rw [hgF_sp]
    have hc := congrArg (· ≫ Spec.map (CommRingCat.ofHom mF)) hbase
    simp only [Category.assoc] at hc ⊢
    exact hc
  have hspec' := (cancel_epi T.topIso.hom).mp hspec
  have happ : liftM.appTop.hom (chartCoord F i j) =
      ((Scheme.ΓSpecIso (.of AwF)).inv ≫
        (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom gF)).appTop).hom (awayRatio F i j) := by
    have h0 := congrArg (fun m => ((Scheme.ΓSpecIso (.of AwF)).inv ≫ m.appTop).hom
      (awayRatio F i j)) hspec'
    have hL : ((Scheme.ΓSpecIso (.of AwF)).inv ≫
        (liftM ≫ (Proj.basicOpenIsoSpec (EGrad F) (eVar F i)
          (eVar_mem_one F i) Nat.one_pos).hom).appTop).hom (awayRatio F i j) =
        liftM.appTop.hom (chartCoord F i j) := by
      exact rfl
    exact hL.symm.trans h0
  have hnat : ((Scheme.ΓSpecIso (.of AwF)).inv ≫
      (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom gF)).appTop).hom (awayRatio F i j) =
      gF (awayRatio F i j) := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, CommRingCat.comp_apply, Scheme.toSpecΓ_appTop]
    exact Iso.inv_hom_id_apply (C := CommRingCat) (Scheme.ΓSpecIso Γ(T, ⊤)) (gF (awayRatio F i j))
  let di : Submonoid.powers (fv (eVar F i)) := ⟨fv (eVar F i), Submonoid.mem_powers _⟩
  have hgf : gF (awayRatio F i j) =
      locToΓ (IsLocalization.mk' (Localization.Away (fv (eVar F i))) (fv (eVar F j)) di) := by
    dsimp only [gF, mF, awayRatio]
    rw [RingHom.comp_apply, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    exact congrArg locToΓ (IsLocalization.mk'_eq_of_eq (by dsimp only [di]; simp [pow_one]))
  rw [happ, hnat, hgf]
  have hsp := congrArg locToΓ (IsLocalization.mk'_spec'
    (Localization.Away (fv (eVar F i))) (fv (eVar F j)) di)
  rw [map_mul, show locToΓ ((algebraMap Γ(T, ⊤) _) (di : Γ(T, ⊤))) = v i from
      (IsLocalization.Away.lift_eq (g := RingHom.id Γ(T, ⊤)) (fv (eVar F i)) hfvu
        (fv (eVar F i))).trans hfvi,
    show locToΓ ((algebraMap Γ(T, ⊤) _) (fv (eVar F j))) = v j from
      (IsLocalization.Away.lift_eq (g := RingHom.id Γ(T, ⊤)) (fv (eVar F i)) hfvu
        (fv (eVar F j))).trans (ringHomOfTriple_eVar (kToΓ tToF) v hv j)] at hsp
  have hsp' : (hui.unit : Γ(T, ⊤)) *
      locToΓ (IsLocalization.mk' (Localization.Away (fv (eVar F i))) (fv (eVar F j)) di) = v j :=
    hsp
  rw [← hsp', ← mul_assoc, Units.inv_mul, one_mul]

lemma chartCoord_pullback {F : Type} [Field F] {T : Scheme.{0}}
    (tToF : T ⟶ Spec (.of F)) (v : Fin 3 → Γ(T, ⊤))
    (hv : isCubicTriple v) (hs : Ideal.span (Set.range v) = ⊤)
    (i : Fin 3) (h1 : v i = 1)
    (liftM : T ⟶ (chartOpen F i).toScheme)
    (hlift : liftM ≫ (chartOpen F i).ι = mkEMor tToF v hv hs) (j : Fin 3) :
    liftM.appTop.hom (chartCoord F i j) = v j := by
  have hui : IsUnit (v i) := h1.symm ▸ isUnit_one
  rw [chartCoord_pullback_unit tToF v hv hs i hui liftM hlift j]
  have hu1 : hui.unit = 1 := Units.ext h1
  rw [hu1, inv_one, Units.val_one, one_mul]

lemma mkFieldOver_coord_eq {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    {v w : Fin 3 → L} {hv : isCubicTriple v} {hw : isCubicTriple w}
    {hvnz : ∃ j, v j ≠ 0} {hwnz : ∃ j, w j ≠ 0}
    (heq : mkFieldOver (K := K) (L := L) v hv hvnz = mkFieldOver w hw hwnz)
    (i : Fin 3) : (v i = 0 ↔ w i = 0) ∧ (v i ≠ 0 → ∀ j, v j / v i = w j / w i) := by
  have hleft : (mkFieldOver (K := K) (L := L) v hv hvnz).left = (mkFieldOver w hw hwnz).left :=
    congrArg CommaMorphism.left heq
  have hpre : ∀ (u : Fin 3 → L) (hu : isCubicTriple u) (hunz : ∃ j, u j ≠ 0),
      (specPt L) ∈
        (mkFieldOver (K := K) (L := L) u hu hunz).left ⁻¹ᵁ chartOpen K i ↔ u i ≠ 0 := by
    intro u hu hunz
    have hp := Proj.fromOfGlobalSections_preimage_basicOpen (EGrad K)
      (ringHomOfTriple (kToΓ (Spec.map (CommRingCat.ofHom (algebraMap K L))))
        (fun k => (Scheme.ΓSpecIso (.of L)).inv.hom (u k))
        (by unfold isCubicTriple at hu ⊢
            rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hu, map_zero]))
      (irrelevant_map_eq_top _ _ _ (let ⟨k, hk⟩ := hunz
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) ((Ne.isUnit hk).map _)))
      Nat.one_pos (eVar_mem_one K i)
    change specPt L ∈ Proj.fromOfGlobalSections _ _ _ ⁻¹ᵁ _ ↔ u i ≠ 0
    rw [hp,
      ringHomOfTriple_eVar, ← Scheme.toSpecΓ_preimage_basicOpen]
    change ¬ (Scheme.ΓSpecIso (.of L)).inv.hom (u i) ∈
      ((Spec (.of L)).toSpecΓ (specPt L)).asIdeal ↔ u i ≠ 0
    have hmem : ∀ a : L, (Scheme.ΓSpecIso (.of L)).inv.hom a ∈
        ((Spec (.of L)).toSpecΓ (specPt L)).asIdeal ↔ a = 0 := by
      intro a
      change a ∈ (PrimeSpectrum.comap (Scheme.ΓSpecIso (.of L)).inv.hom
        (((Spec (.of L)).toSpecΓ) (specPt L))).asIdeal ↔ a = 0
      have hbot : PrimeSpectrum.comap (Scheme.ΓSpecIso (.of L)).inv.hom
          (((Spec (.of L)).toSpecΓ) (specPt L)) = (specPt L) :=
        Subsingleton.elim _ _
      rw [hbot]; exact Ideal.mem_bot
    rw [hmem]
  have hiff : v i = 0 ↔ w i = 0 := not_iff_not.mp (by
    change v i ≠ 0 ↔ w i ≠ 0
    have hv' := (hpre v hv hvnz).symm
    have hw' := (hpre w hw hwnz).symm
    refine hv'.trans ((Eq.to_iff ?_).trans hw'.symm)
    exact congrArg (fun m : Spec (.of L) ⟶ EScheme K => specPt L ∈ m ⁻¹ᵁ chartOpen K i) hleft)
  refine ⟨hiff, fun hvi j => ?_⟩
  have hwi : w i ≠ 0 := hiff.not.mp hvi
  have hpull : ∀ (u : Fin 3 → L) (hu : isCubicTriple u) (hunz : ∃ k, u k ≠ 0)
      (hui : u i ≠ 0) (gU : Spec (.of L) ⟶ (chartOpen K i).toScheme),
      gU ≫ (chartOpen K i).ι = (mkFieldOver (K := K) (L := L) u hu hunz).left →
      (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K i j) = u j / u i := by
    intro u hu hunz hui gU hgU
    let uΓ : Fin 3 → Γ(Spec (.of L), ⊤) := fun k => (Scheme.ΓSpecIso (.of L)).inv.hom (u k)
    have huiΓ : IsUnit (uΓ i) := (Ne.isUnit hui).map (Scheme.ΓSpecIso (.of L)).inv.hom
    have hc := chartCoord_pullback_unit (Spec.map (CommRingCat.ofHom (algebraMap K L))) uΓ
      (by unfold isCubicTriple at hu ⊢
          simpa [uΓ, map_sub, map_mul, map_pow] using
            congrArg (Scheme.ΓSpecIso (.of L)).inv.hom hu)
      (let ⟨k, hk⟩ := hunz
       Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) ((Ne.isUnit hk).map _))
      i huiΓ gU hgU j
    have hmul : u i * (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K i j) =
        u j := by
      have h1 := congrArg (Scheme.ΓSpecIso (.of L)).hom.hom (congrArg ((uΓ i) * ·) hc)
      have hcan : uΓ i * ((↑huiΓ.unit⁻¹ : Γ(Spec (.of L), ⊤)) * uΓ j) = uΓ j := by
        change (huiΓ.unit : Γ(Spec (.of L), ⊤)) * (↑huiΓ.unit⁻¹ * uΓ j) = uΓ j
        rw [← mul_assoc, Units.mul_inv, one_mul]
      rw [hcan] at h1
      have hinv : ∀ c : L, (Scheme.ΓSpecIso (.of L)).hom.hom
          ((Scheme.ΓSpecIso (.of L)).inv.hom c) = c := fun c => by
        rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
      rw [map_mul, hinv, hinv] at h1; exact h1
    exact (eq_div_iff hui).mpr (by rw [mul_comm, hmul])
  have hrv : Set.range (mkFieldOver (K := K) (L := L) v hv hvnz).left ⊆
      (chartOpen K i : Set (EScheme K)) := by
    rintro _ ⟨(x : Spec (.of L)), rfl⟩
    have hx : x = specPt L := Subsingleton.elim _ _
    rw [hx]; exact (hpre v hv hvnz).mpr hvi
  let gU := IsOpenImmersion.lift (chartOpen K i).ι
    (mkFieldOver (K := K) (L := L) v hv hvnz).left (by rwa [Scheme.Opens.range_ι])
  have h1 := hpull v hv hvnz hvi gU (IsOpenImmersion.lift_fac _ _ _)
  have h2 := hpull w hw hwnz hwi gU ((IsOpenImmersion.lift_fac _ _ _).trans hleft)
  exact h1.symm.trans h2

noncomputable def ptToOver {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [Algebra K L]
    (P : ((WK K).toAffine.baseChange L).Point) : specLOver K L ⟶ EOver K :=
  match P with
  | 0 => mkFieldOver ![0, 1, 0] (by unfold isCubicTriple; simp) ⟨1, one_ne_zero⟩
  | .some x y h => mkFieldOver ![x, y, 1]
      (by
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        simp only [WK, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_one] at heq
        unfold isCubicTriple; simp; linear_combination heq)
      ⟨2, one_ne_zero⟩

noncomputable def ptOverEquiv (K : Type) [Field K] [CharZero K]
    (L : Type) [Field L] [Algebra K L] :
    ((WK K).toAffine.baseChange L).Point ≃ (specLOver K L ⟶ EOver K) :=
  Equiv.ofBijective (ptToOver (K := K) (L := L))
    ⟨fun P Q h => by
      cases P with
      | zero =>
        cases Q with
        | zero => rfl
        | some x y hns =>
          dsimp only [ptToOver] at h; have := (mkFieldOver_coord_eq h 2).1.mp rfl
          exact absurd this one_ne_zero
      | some x₁ y₁ h₁ =>
        cases Q with
        | zero =>
          dsimp only [ptToOver] at h; have := (mkFieldOver_coord_eq h.symm 2).1.mp rfl
          exact absurd this one_ne_zero
        | some x₂ y₂ h₂ =>
          dsimp only [ptToOver] at h; have hc := (mkFieldOver_coord_eq h 2).2 one_ne_zero
          have hx : x₁ = x₂ := by simpa using hc 0
          have hy : y₁ = y₂ := by simpa using hc 1
          subst hx; subst hy; rfl,
     fun g => by
      obtain ⟨v, hv, hnz, hgeq⟩ := mkEMor_of_field g.left g.w
      have hg' : g = mkFieldOver v hv hnz := Over.OverMorphism.ext hgeq
      by_cases hv2 : v 2 = 0
      · have hv0 : v 0 = 0 := eq_zero_of_pow_eq_zero (n := 3) (by
          unfold isCubicTriple at hv; rw [hv2] at hv; linear_combination -hv)
        have hv1 : v 1 ≠ 0 := by
          obtain ⟨i, hi⟩ := hnz
          rcases i with ⟨_ | _ | _ | _, hlt⟩
          · exact absurd hv0 hi
          · exact hi
          · exact absurd hv2 hi
          · omega
        refine ⟨0, ?_⟩
        rw [hg']; change mkFieldOver ![0, 1, 0] (by unfold isCubicTriple; simp) ⟨1, one_ne_zero⟩ = mkFieldOver v hv hnz
        rw [← mkFieldOver_scale hv1 ![0, 1, 0] (by unfold isCubicTriple; simp) ⟨1, one_ne_zero⟩]
        congr 1; funext k; fin_cases k <;> simp [hv0, hv2]
      · have heq : (v 1 / v 2) ^ 2 = (v 0 / v 2) ^ 3 + (v 0 / v 2) := by
          unfold isCubicTriple at hv; field_simp; linear_combination hv
        refine ⟨.some _ _ (wk_nonsingular (K := K) heq), ?_⟩
        have hvc : isCubicTriple (![v 0 / v 2, v 1 / v 2, 1] : Fin 3 → L) := by
          unfold isCubicTriple at hv ⊢
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v3_two]
          field_simp; linear_combination hv
        rw [hg']; change mkFieldOver ![v 0 / v 2, v 1 / v 2, 1] hvc ⟨2, one_ne_zero⟩ = mkFieldOver v hv hnz
        rw [← mkFieldOver_scale hv2 ![v 0 / v 2, v 1 / v 2, 1] hvc ⟨2, one_ne_zero⟩]
        congr 1; funext k; fin_cases k <;> simp [mul_div_cancel₀ _ hv2]⟩

lemma ptToOver_zero {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [Algebra K L] :
    ptToOver (K := K) (L := L) 0 = toUnit (specLOver K L) ≫ oneE K := by
  refine Over.OverMorphism.ext ?_
  have hto : (toUnit (specLOver K L)).left = Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
    (Category.comp_id _).symm.trans (toUnit (specLOver K L)).w
  have hc := mkEMor_comp (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (𝟙 (Spec (CommRingCat.of K)))
    (fun i : Fin 3 => (Scheme.ΓSpecIso (.of K)).inv.hom ((![0, 1, 0] : Fin 3 → K) i))
    (by unfold isCubicTriple
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, map_zero, map_one]; ring)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩) (by dsimp only; simp))
  change (ptToOver (K := K) (L := L) 0).left = (toUnit (specLOver K L)).left ≫ (oneE K).left
  rw [hto]
  have h1l : (oneE K).left = mkEMor (𝟙 (Spec (CommRingCat.of K)))
      (fun i : Fin 3 => (Scheme.ΓSpecIso (.of K)).inv.hom ((![0, 1, 0] : Fin 3 → K) i))
      (by unfold isCubicTriple
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, map_zero, map_one]; ring)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩) (by dsimp only; simp)) := rfl
  have h0l : (ptToOver (K := K) (L := L) 0).left =
      mkEMor (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (fun i : Fin 3 => (Scheme.ΓSpecIso (.of L)).inv.hom ((![0, 1, 0] : Fin 3 → L) i))
        (by unfold isCubicTriple; simp)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩) (by dsimp only; simp)) := rfl
  rw [h0l, h1l]
  refine Eq.trans (mkEMor_congr ?_ ?_) hc.symm
  · exact (Category.comp_id (Spec.map (CommRingCat.ofHom (algebraMap K L)))).symm
  · funext i
    have hnat : ∀ c : K, (Spec.map (CommRingCat.ofHom (algebraMap K L))).appTop.hom
        ((Scheme.ΓSpecIso (.of K)).inv.hom c) =
        (Scheme.ΓSpecIso (.of L)).inv.hom (algebraMap K L c) := fun c => by
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
    fin_cases i <;> dsimp only <;> rw [hnat] <;> simp

lemma ptToOver_neg {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [Algebra K L]
    (P : ((WK K).toAffine.baseChange L).Point) :
    ptToOver (K := K) (L := L) (-P) = ptToOver P ≫ invE K := by
  have neg_triple : ∀ (v : Fin 3 → L) (hv : isCubicTriple v) (i : Fin 3) (hvi : v i = 1),
      mkFieldOver (K := K) (L := L) v hv ⟨i, hvi ▸ one_ne_zero⟩ ≫ invE K =
      mkFieldOver (fun j => if j = 1 then -v 1 else v j)
        (by unfold isCubicTriple at hv ⊢; simpa using hv)
        ⟨i, by split_ifs with h <;> [rw [h] at hvi; skip] <;> simp [hvi]⟩ := by
    intro v hv i hvi
    refine Over.OverMorphism.ext ?_
    have hrange : Set.range (mkFieldOver (K := K) (L := L) v hv ⟨i, hvi ▸ one_ne_zero⟩).left ⊆
        (chartOpen K i : Set (EScheme K)) := by
      rintro _ ⟨(x : Spec (.of L)), rfl⟩
      have hx : x = specPt L := Subsingleton.elim _ _; rw [hx]
      have hp := Proj.fromOfGlobalSections_preimage_basicOpen (EGrad K)
        (ringHomOfTriple (kToΓ (Spec.map (CommRingCat.ofHom (algebraMap K L))))
          (fun k => (Scheme.ΓSpecIso (.of L)).inv.hom (v k))
          (by unfold isCubicTriple at hv ⊢
              rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hv, map_zero]))
        (irrelevant_map_eq_top _ _ _ (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
          (by simp [hvi]))) Nat.one_pos (eVar_mem_one K i)
      have hmem : specPt L ∈ (Spec (.of L)).basicOpen
          (ringHomOfTriple (kToΓ (Spec.map (CommRingCat.ofHom (algebraMap K L))))
            (fun k => (Scheme.ΓSpecIso (.of L)).inv.hom (v k))
            (by unfold isCubicTriple at hv ⊢
                rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub,
                  hv, map_zero]) (eVar K i)) := by
        rw [ringHomOfTriple_eVar, hvi, map_one, (Spec (.of L)).basicOpen_of_isUnit isUnit_one]
        trivial
      rw [← hp] at hmem; exact hmem
    let gU := IsOpenImmersion.lift (chartOpen K i).ι
      (mkFieldOver (K := K) (L := L) v hv ⟨i, hvi ▸ one_ne_zero⟩).left (by rwa [Scheme.Opens.range_ι])
    have hgU : gU ≫ (chartOpen K i).ι = (mkFieldOver v hv _).left :=
      IsOpenImmersion.lift_fac _ _ _
    have hcoord : ∀ j : Fin 3, gU.appTop.hom (chartCoord K i j) =
        (Scheme.ΓSpecIso (.of L)).inv.hom (v j) := fun j => by
      have hv_eq : mkFieldOver (K := K) (L := L)
          (fun k => (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K i k))
          (by have := chartCoord_cubic K i; unfold isCubicTriple at this ⊢
              simpa using congrArg (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom this)
          ⟨i, by simp [chartCoord, awayRatio_self, map_one]⟩ =
          mkFieldOver v hv ⟨i, hvi ▸ one_ne_zero⟩ := by
        refine Over.OverMorphism.ext ?_
        have hw1 : gU ≫ (chartOpen K i).ι ≫ eHom K =
            Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eHom K) hgU)).trans
            (mkFieldOver (K := K) (L := L) v hv ⟨i, hvi ▸ one_ne_zero⟩).w
        have hcr : mkEMor (gU ≫ (chartOpen K i).ι ≫ eHom K)
            (fun b => gU.appTop.hom (chartCoord K i b))
            (by have hc := chartCoord_cubic K i; unfold isCubicTriple at hc ⊢
                simpa using congrArg gU.appTop.hom hc)
            (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
              (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one)) =
            (mkFieldOver v hv ⟨i, hvi ▸ one_ne_zero⟩).left := by
          rw [← mkEMor_comp gU ((chartOpen K i).ι ≫ eHom K) (chartCoord K i)
            (chartCoord_cubic K i) (chartCoord_span K i), mkEMor_chartCoord, hgU]
        have hmk : (mkFieldOver (K := K) (L := L)
            (fun b => (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K i b))
            (by have hc := chartCoord_cubic K i; unfold isCubicTriple at hc ⊢
                simpa using congrArg (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom hc)
            ⟨i, by simp [chartCoord, awayRatio_self, map_one]⟩).left =
            mkEMor (gU ≫ (chartOpen K i).ι ≫ eHom K)
              (fun b => gU.appTop.hom (chartCoord K i b))
              (by have hc := chartCoord_cubic K i; unfold isCubicTriple at hc ⊢
                  simpa using congrArg gU.appTop.hom hc)
              (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
                (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one)) := by
          rw [mkFieldOver_left]; congr 1
          · exact hw1.symm
          · funext k; simp
        exact hmk.trans hcr
      have hrat := (mkFieldOver_coord_eq hv_eq i).2
        (by simp [chartCoord, awayRatio_self, map_one]) j
      have hrat' : (gU.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K i j) = v j := by
        simpa only [chartCoord, awayRatio_self, map_one, div_one, hvi] using hrat
      rw [← hrat', CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
    change (mkFieldOver v hv ⟨i, hvi ▸ one_ne_zero⟩).left ≫ (invE K).left = _
    have hstep : (mkFieldOver v hv ⟨i, hvi ▸ one_ne_zero⟩).left ≫ (invE K).left =
        gU ≫ invPiece K i :=
      (congrArg (· ≫ invEMor K) hgU.symm).trans
        ((Category.assoc gU (chartOpen K i).ι (invEMor K)).trans
          (congrArg (gU ≫ ·) (invEMor_restrict K i)))
    rw [hstep, invPiece, mkEMor_comp, mkFieldOver_left]
    dsimp only [negTriple]
    refine mkEMor_congr ?_ ?_
    · rw [← Category.assoc, hgU]; exact (mkFieldOver (K := K) (L := L) v hv ⟨i, hvi ▸ one_ne_zero⟩).w
    · funext j; split_ifs with hj
      · subst hj; rw [map_neg, hcoord 1, map_neg]
      · exact hcoord j
  cases P with
  | zero =>
    change ptToOver (-(0 : ((WK K).toAffine.baseChange L).Point)) = ptToOver 0 ≫ invE K
    rw [neg_zero]; dsimp only [ptToOver]
    rw [neg_triple ![0, 1, 0] _ 1 rfl]
    rw [← mkFieldOver_scale (neg_ne_zero.mpr (one_ne_zero : (1 : L) ≠ 0)) ![0, 1, 0] (by unfold isCubicTriple; simp) ⟨1, one_ne_zero⟩]
    congr 1; funext j; fin_cases j <;> simp
  | some x y h =>
    simp only [WeierstrassCurve.Affine.Point.neg_some, ptToOver]
    rw [neg_triple ![x, y, 1] _ 2 rfl]
    congr 1; funext j; fin_cases j <;> simp [WeierstrassCurve.Affine.negY, WK]

lemma mkFieldOver_mul_triple {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [Algebra K L]
    (v w : Fin 3 → L) (hv : isCubicTriple v) (hw : isCubicTriple w)
    (i j : Fin 3) (hvi : v i = 1) (hwj : w j = 1) :
    (∀ h1 : ∃ k, blLaw1 v w k ≠ 0,
      lift (mkFieldOver (K := K) (L := L) v hv ⟨i, hvi ▸ one_ne_zero⟩)
           (mkFieldOver w hw ⟨j, hwj ▸ one_ne_zero⟩) ≫ mulE K =
      mkFieldOver (blLaw1 v w) (blLaw1_cubic hv hw) h1) ∧
    (∀ h2 : ∃ k, blLaw2 v w k ≠ 0,
      lift (mkFieldOver (K := K) (L := L) v hv ⟨i, hvi ▸ one_ne_zero⟩)
           (mkFieldOver w hw ⟨j, hwj ▸ one_ne_zero⟩) ≫ mulE K =
      mkFieldOver (blLaw2 v w) (blLaw2_cubic hv hw) h2) := by
    let pM := mkFieldOver (K := K) (L := L) v hv ⟨i, hvi ▸ one_ne_zero⟩
    let qM := mkFieldOver (K := K) (L := L) w hw ⟨j, hwj ▸ one_ne_zero⟩
    let pair := lift pM qM
    let ProdS : Scheme.{0} := (EOver K ⊗ EOver K).left
    let π₁ : ProdS ⟶ EScheme K := (fst (EOver K) (EOver K)).left
    let π₂ : ProdS ⟶ EScheme K := (snd (EOver K) (EOver K)).left
    let Uij : ProdS.Opens := (π₁ ⁻¹ᵁ chartOpen K i) ⊓ (π₂ ⁻¹ᵁ chartOpen K j)
    have hmem_c : ∀ (u : Fin 3 → L) (hu : isCubicTriple u) (c : Fin 3) (huc : u c = 1),
        (specPt L) ∈
          (mkFieldOver (K := K) (L := L) u hu ⟨c, huc ▸ one_ne_zero⟩).left ⁻¹ᵁ chartOpen K c := by
      intro u hu c huc
      have hp := Proj.fromOfGlobalSections_preimage_basicOpen (EGrad K)
        (ringHomOfTriple (kToΓ (Spec.map (CommRingCat.ofHom (algebraMap K L))))
          (fun k => (Scheme.ΓSpecIso (.of L)).inv.hom (u k))
          (by unfold isCubicTriple at hu ⊢
              rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hu, map_zero]))
        (irrelevant_map_eq_top _ _ _ (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨c, rfl⟩)
          (by simp [huc]))) Nat.one_pos (eVar_mem_one K c)
      have hmem : specPt L ∈ (Spec (.of L)).basicOpen
          (ringHomOfTriple (kToΓ (Spec.map (CommRingCat.ofHom (algebraMap K L))))
            (fun k => (Scheme.ΓSpecIso (.of L)).inv.hom (u k))
            (by unfold isCubicTriple at hu ⊢
                rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub,
                  hu, map_zero]) (eVar K c)) := by
        rw [ringHomOfTriple_eVar, huc, map_one, (Spec (.of L)).basicOpen_of_isUnit isUnit_one]
        trivial
      rw [← hp] at hmem; exact hmem
    have hrange : Set.range pair.left ⊆ (Uij : Set ProdS) := by
      rintro _ ⟨(x : Spec (.of L)), rfl⟩
      have hx : x = specPt L := Subsingleton.elim _ _; rw [hx]
      refine ⟨?_, ?_⟩
      · change (pair.left ≫ π₁) (specPt L) ∈ chartOpen K i
        have : pair.left ≫ π₁ = pM.left := congrArg CommaMorphism.left (lift_fst pM qM)
        rw [this]; exact hmem_c v hv i hvi
      · change (pair.left ≫ π₂) (specPt L) ∈ chartOpen K j
        have : pair.left ≫ π₂ = qM.left := congrArg CommaMorphism.left (lift_snd pM qM)
        rw [this]; exact hmem_c w hw j hwj
    let gU := IsOpenImmersion.lift Uij.ι pair.left (by rwa [Scheme.Opens.range_ι])
    have hgU : gU ≫ Uij.ι = pair.left := IsOpenImmersion.lift_fac _ _ _
    have hpull_c : ∀ (u : Fin 3 → L) (hu : isCubicTriple u) (c : Fin 3) (huc : u c = 1)
        (h : Spec (.of L) ⟶ (chartOpen K c).toScheme),
        h ≫ (chartOpen K c).ι = (mkFieldOver (K := K) (L := L) u hu ⟨c, huc ▸ one_ne_zero⟩).left →
        ∀ a : Fin 3, h.appTop.hom (chartCoord K c a) = (Scheme.ΓSpecIso (.of L)).inv.hom (u a) := by
      intro u hu c huc h hh a
      have heq : mkFieldOver (K := K) (L := L)
          (fun b => (h.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K c b))
          (by have := chartCoord_cubic K c; unfold isCubicTriple at this ⊢
              simpa using congrArg (h.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom this)
          ⟨c, by simp [chartCoord, awayRatio_self, map_one]⟩ =
          mkFieldOver u hu ⟨c, huc ▸ one_ne_zero⟩ := by
        refine Over.OverMorphism.ext ?_
        have hw1 : h ≫ (chartOpen K c).ι ≫ eHom K =
            Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eHom K) hh)).trans
            (mkFieldOver (K := K) (L := L) u hu ⟨c, huc ▸ one_ne_zero⟩).w
        have hcr : mkEMor (h ≫ (chartOpen K c).ι ≫ eHom K)
            (fun b => h.appTop.hom (chartCoord K c b))
            (by have hc := chartCoord_cubic K c; unfold isCubicTriple at hc ⊢
                simpa using congrArg h.appTop.hom hc)
            (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨c, rfl⟩)
              (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one)) =
            (mkFieldOver u hu ⟨c, huc ▸ one_ne_zero⟩).left := by
          rw [← mkEMor_comp h ((chartOpen K c).ι ≫ eHom K) (chartCoord K c)
            (chartCoord_cubic K c) (chartCoord_span K c), mkEMor_chartCoord, hh]
        have hmk : (mkFieldOver (K := K) (L := L)
            (fun b => (h.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K c b))
            (by have hc := chartCoord_cubic K c; unfold isCubicTriple at hc ⊢
                simpa using congrArg (h.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom hc)
            ⟨c, by simp [chartCoord, awayRatio_self, map_one]⟩).left =
            mkEMor (h ≫ (chartOpen K c).ι ≫ eHom K)
              (fun b => h.appTop.hom (chartCoord K c b))
              (by have hc := chartCoord_cubic K c; unfold isCubicTriple at hc ⊢
                  simpa using congrArg h.appTop.hom hc)
              (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨c, rfl⟩)
                (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one)) := by
          rw [mkFieldOver_left]; congr 1
          · exact hw1.symm
          · funext b; simp
        exact hmk.trans hcr
      have hrat := (mkFieldOver_coord_eq heq c).2
        (by simp [chartCoord, awayRatio_self, map_one]) a
      have hrat' : (h.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom (chartCoord K c a) = u a := by
        simpa only [chartCoord, awayRatio_self, map_one, div_one, huc] using hrat
      rw [← hrat', CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
    let vΓ : Fin 3 → Γ(Spec (.of L), ⊤) := fun a => (Scheme.ΓSpecIso (.of L)).inv.hom (v a)
    let wΓ : Fin 3 → Γ(Spec (.of L), ⊤) := fun a => (Scheme.ΓSpecIso (.of L)).inv.hom (w a)
    have hadd_eq : pair.left ≫ (mulE K).left =
        addFromTriples (Spec.map (CommRingCat.ofHom (algebraMap K L))) vΓ wΓ
          (by unfold isCubicTriple at hv ⊢; simpa [vΓ, map_sub, map_mul, map_pow] using
                congrArg (Scheme.ΓSpecIso (.of L)).inv.hom hv)
          (by unfold isCubicTriple at hw ⊢; simpa [wΓ, map_sub, map_mul, map_pow] using
                congrArg (Scheme.ΓSpecIso (.of L)).inv.hom hw)
          (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) (by simp [vΓ, hvi]))
          (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩) (by simp [wΓ, hwj])) := by
      have hstep : pair.left ≫ (mulE K).left = gU ≫ mulPiece K (i, j) :=
        (congrArg (· ≫ mulEMor K) hgU.symm).trans
          ((Category.assoc gU (mulOpen K (i, j)).ι (mulEMor K)).trans
            (congrArg (gU ≫ ·) (mulEMor_restrict K (i, j))))
      refine hstep.trans ((addFromTriples_comp gU
        ((mulOpen K (i, j)).ι ≫ (EOver K ⊗ EOver K).hom)
        (fun a => (mulProj1 K (i, j)).appTop.hom (chartCoord K (i, j).1 a))
        (fun a => (mulProj2 K (i, j)).appTop.hom (chartCoord K (i, j).2 a))
        (by have h := congrArg (mulProj1 K (i, j)).appTop.hom (chartCoord_cubic K (i, j).1)
            unfold isCubicTriple at h ⊢
            rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_zero] at h
            exact h)
        (by have h := congrArg (mulProj2 K (i, j)).appTop.hom (chartCoord_cubic K (i, j).2)
            unfold isCubicTriple at h ⊢
            rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_zero] at h
            exact h)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨(i, j).1, rfl⟩)
          (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨(i, j).2, rfl⟩)
          (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))).trans
        (addFromTriples_congr
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hgU).trans pair.w))
          (funext fun a => hpull_c v hv i hvi (gU ≫ mulProj1 K (i, j)) (by
            have hmr : ∀ {π : ProdS ⟶ EScheme K} {U : ProdS.Opens} {c : Fin 3}
                (hU : U ≤ π ⁻¹ᵁ chartOpen K c),
                (ProdS.homOfLE hU ≫ (π ∣_ chartOpen K c)) ≫ (chartOpen K c).ι = U.ι ≫ π :=
              fun hU => by rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
            have hm : mulProj1 K (i, j) ≫ (chartOpen K i).ι = (mulOpen K (i, j)).ι ≫ π₁ :=
              hmr inf_le_left
            exact (Category.assoc gU _ _).trans
              ((congrArg (gU ≫ ·) hm).trans ((Category.assoc gU _ _).symm.trans
                ((congrArg (· ≫ π₁) hgU).trans (congrArg CommaMorphism.left (lift_fst pM qM)))))) a)
          (funext fun a => hpull_c w hw j hwj (gU ≫ mulProj2 K (i, j)) (by
            have hmr : ∀ {π : ProdS ⟶ EScheme K} {U : ProdS.Opens} {c : Fin 3}
                (hU : U ≤ π ⁻¹ᵁ chartOpen K c),
                (ProdS.homOfLE hU ≫ (π ∣_ chartOpen K c)) ≫ (chartOpen K c).ι = U.ι ≫ π :=
              fun hU => by rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
            have hm : mulProj2 K (i, j) ≫ (chartOpen K j).ι = (mulOpen K (i, j)).ι ≫ π₂ :=
              hmr inf_le_right
            exact (Category.assoc gU _ _).trans
              ((congrArg (gU ≫ ·) hm).trans ((Category.assoc gU _ _).symm.trans
                ((congrArg (· ≫ π₂) hgU).trans (congrArg CommaMorphism.left (lift_snd pM qM)))))) a)))
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
    · refine Over.OverMorphism.ext ?_; change pair.left ≫ (mulE K).left = _
      rw [hadd_eq]
      have hbo : (Spec (.of L)).basicOpen (blLaw1 vΓ wΓ k) = ⊤ := by
        rw [← blLaw1_map (Scheme.ΓSpecIso (.of L)).inv.hom]
        exact (Spec (.of L)).basicOpen_of_isUnit ((Ne.isUnit hk).map _)
      have hid : (Spec (.of L)).topIso.hom =
          (Spec (.of L)).homOfLE hbo.ge ≫ ((Spec (.of L)).basicOpen (blLaw1 vΓ wΓ k)).ι := by
        rw [Scheme.homOfLE_ι, Scheme.topIso_hom]
      apply (cancel_epi (Spec (.of L)).topIso.hom).mp
      have hl1 := addFromTriples_restrict_law1
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) vΓ wΓ
        (by unfold isCubicTriple at hv ⊢; simpa [vΓ, map_sub, map_mul, map_pow] using
              congrArg (Scheme.ΓSpecIso (.of L)).inv.hom hv)
        (by unfold isCubicTriple at hw ⊢; simpa [wΓ, map_sub, map_mul, map_pow] using
              congrArg (Scheme.ΓSpecIso (.of L)).inv.hom hw)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) (by simp [vΓ, hvi]))
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩) (by simp [wΓ, hwj])) k
      have hr1 := mkEMor_comp (Spec (.of L)).topIso.hom
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (fun a => (Scheme.ΓSpecIso (.of L)).inv.hom (blLaw1 v w a))
        (by have hc := blLaw1_cubic hv hw; unfold isCubicTriple at hc ⊢
            rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hc, map_zero])
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) ((Ne.isUnit hk).map _))
      conv_lhs => rw [hid, Category.assoc, hl1, mkEMor_comp]
      refine Eq.trans ?_ hr1.symm
      refine mkEMor_congr (by rw [Scheme.homOfLE_ι_assoc, Scheme.topIso_hom]) (funext fun a => ?_)
      have hcomp : ((Spec (.of L)).homOfLE hbo.ge).appTop.hom
          (((Spec (.of L)).basicOpen (blLaw1 vΓ wΓ k)).ι.appTop.hom (blLaw1 vΓ wΓ a)) =
          (Spec (.of L)).topIso.hom.appTop.hom (blLaw1 vΓ wΓ a) := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι, Scheme.topIso_hom]
      exact hcomp.trans (congrArg (Spec (.of L)).topIso.hom.appTop.hom
        (blLaw1_map (Scheme.ΓSpecIso (.of L)).inv.hom v w a).symm)
    · refine Over.OverMorphism.ext ?_; change pair.left ≫ (mulE K).left = _
      rw [hadd_eq]
      have hbo : (Spec (.of L)).basicOpen (blLaw2 vΓ wΓ k) = ⊤ := by
        rw [← blLaw2_map (Scheme.ΓSpecIso (.of L)).inv.hom]
        exact (Spec (.of L)).basicOpen_of_isUnit ((Ne.isUnit hk).map _)
      have hid : (Spec (.of L)).topIso.hom =
          (Spec (.of L)).homOfLE hbo.ge ≫ ((Spec (.of L)).basicOpen (blLaw2 vΓ wΓ k)).ι := by
        rw [Scheme.homOfLE_ι, Scheme.topIso_hom]
      apply (cancel_epi (Spec (.of L)).topIso.hom).mp
      have hl1 := addFromTriples_restrict_law2
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) vΓ wΓ
        (by unfold isCubicTriple at hv ⊢; simpa [vΓ, map_sub, map_mul, map_pow] using
              congrArg (Scheme.ΓSpecIso (.of L)).inv.hom hv)
        (by unfold isCubicTriple at hw ⊢; simpa [wΓ, map_sub, map_mul, map_pow] using
              congrArg (Scheme.ΓSpecIso (.of L)).inv.hom hw)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) (by simp [vΓ, hvi]))
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩) (by simp [wΓ, hwj])) k
      have hr1 := mkEMor_comp (Spec (.of L)).topIso.hom
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (fun a => (Scheme.ΓSpecIso (.of L)).inv.hom (blLaw2 v w a))
        (by have hc := blLaw2_cubic hv hw; unfold isCubicTriple at hc ⊢
            rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hc, map_zero])
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) ((Ne.isUnit hk).map _))
      conv_lhs => rw [hid, Category.assoc, hl1, mkEMor_comp]
      refine Eq.trans ?_ hr1.symm
      refine mkEMor_congr (by rw [Scheme.homOfLE_ι_assoc, Scheme.topIso_hom]) (funext fun a => ?_)
      have hcomp : ((Spec (.of L)).homOfLE hbo.ge).appTop.hom
          (((Spec (.of L)).basicOpen (blLaw2 vΓ wΓ k)).ι.appTop.hom (blLaw2 vΓ wΓ a)) =
          (Spec (.of L)).topIso.hom.appTop.hom (blLaw2 vΓ wΓ a) := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι, Scheme.topIso_hom]
      exact hcomp.trans (congrArg (Spec (.of L)).topIso.hom.appTop.hom
        (blLaw2_map (Scheme.ΓSpecIso (.of L)).inv.hom v w a).symm)

lemma ptToOver_add {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [Algebra K L]
    (P Q : ((WK K).toAffine.baseChange L).Point) :
    ptToOver (K := K) (L := L) (P + Q) = lift (ptToOver P) (ptToOver Q) ≫ mulE K := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have h2L : (2 : L) ≠ 0 := two_ne_zero
  have mul_triple := @mkFieldOver_mul_triple K _ _ L _ _
  cases P with
  | zero =>
    cases Q with
    | zero =>
      change ptToOver (0 : ((WK K).toAffine.baseChange L).Point) = _; dsimp only [ptToOver]
      rw [(mul_triple ![0, 1, 0] ![0, 1, 0] _ _ 1 1 rfl rfl).1 ⟨1, by simp [blLaw1]⟩]
      congr 1; funext k; fin_cases k <;> simp [blLaw1]
    | some x y h =>
      rw [show (WeierstrassCurve.Affine.Point.zero : ((WK K).toAffine.baseChange L).Point) = 0 from rfl, zero_add]; dsimp only [ptToOver]
      rw [(mul_triple ![0, 1, 0] ![x, y, 1] _ _ 1 2 rfl rfl).2 ⟨2, by simp [blLaw2]⟩]
      congr 1; funext k; fin_cases k <;> simp [blLaw2]
  | some x₁ y₁ h₁ =>
    have he1 : y₁ ^ 2 = x₁ ^ 3 + x₁ := by
      have := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
      simp [WK] at this; linear_combination this
    cases Q with
    | zero =>
      rw [show (WeierstrassCurve.Affine.Point.zero : ((WK K).toAffine.baseChange L).Point) = 0 from rfl, add_zero]; dsimp only [ptToOver]
      rw [(mul_triple ![x₁, y₁, 1] ![0, 1, 0] _ _ 2 1 rfl rfl).2 ⟨2, by simp [blLaw2]⟩]
      rw [← mkFieldOver_scale (neg_ne_zero.mpr (one_ne_zero : (1 : L) ≠ 0)) ![x₁, y₁, 1] _ _]
      congr 1; funext k; fin_cases k <;> simp [blLaw2]
    | some x₂ y₂ h₂ =>
      have he2 : y₂ ^ 2 = x₂ ^ 3 + x₂ := by
        have := (WeierstrassCurve.Affine.equation_iff x₂ y₂).mp h₂.1
        simp [WK] at this; linear_combination this
      by_cases hx : x₁ ≠ x₂
      · have hz : blLaw2 (![x₁, y₁, 1] : Fin 3 → L) ![x₂, y₂, 1] 2 = (x₁ - x₂) ^ 3 := by
          simp only [blLaw2, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two]; try simp only [v3_mk0, v3_mk1]
          linear_combination he1 - he2
        have hzne : (x₁ - x₂) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hx)
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        simp only [ptToOver]
        rw [(mul_triple ![x₁, y₁, 1] ![x₂, y₂, 1] _ _ 2 2 rfl rfl).2 ⟨2, hz ▸ hzne⟩,
          ← mkFieldOver_scale hzne _ _ _]
        congr 1; funext k
        have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        fin_cases k
        · simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx,
            WK, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, map_zero,
            blLaw2, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, v3_mk0]
          field_simp; linear_combination (x₁ - 2 * x₂) * he1 + (2 * x₁ - x₂) * he2
        · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope_of_X_ne hx, WK, WeierstrassCurve.Affine.baseChange,
            WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
            WeierstrassCurve.map_a₃, map_zero,
            blLaw2, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, v3_mk1]
          field_simp; linear_combination (2 * y₂ - y₁) * he1 + (y₂ - 2 * y₁) * he2
        · simp [hz]
      · push Not at hx; subst hx
        by_cases hy : y₁ = ((WK K).toAffine.baseChange L).negY x₁ y₂
        · have hny : y₁ = -y₂ := by simpa [WeierstrassCurve.Affine.negY, WK] using hy
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
          by_cases hy0 : y₁ = 0
          · have hy20 : y₂ = 0 := by linear_combination hny - hy0
            have hx3 : x₁ ^ 3 + x₁ = 0 := by rw [← he1, hy0, zero_pow (by norm_num)]
            have hb1 : blLaw1 (![x₁, y₁, 1] : Fin 3 → L) ![x₁, y₂, 1] 1 ≠ 0 := by
              intro h0
              have hv : 3 * x₁ ^ 4 - 6 * x₁ ^ 2 - 1 = 0 := by
                have h0' := h0; simp [blLaw1, hy0, hy20] at h0'; linear_combination h0'
              have h8x : 8 * x₁ = 0 := by
                linear_combination x₁ * hv - (3 * x₁ ^ 2 - 9) * hx3
              have hx0 : x₁ = 0 := (mul_eq_zero.mp h8x).resolve_left (by norm_num)
              rw [hx0] at hv; norm_num at hv
            simp only [ptToOver]
            rw [(mul_triple ![x₁, y₁, 1] ![x₁, y₂, 1] _ _ 2 2 rfl rfl).1 ⟨1, hb1⟩,
              ← mkFieldOver_scale hb1 ![0, 1, 0] _ _]
            congr 1; funext k; fin_cases k <;> simp [blLaw1, hy0, hy20]
          · have hy21 : y₂ = -y₁ := by linear_combination hny
            have hb4 : blLaw2 (![x₁, y₁, 1] : Fin 3 → L) ![x₁, y₂, 1] 1 = -8 * y₁ ^ 3 := by
              simp [blLaw2, hy21]; linear_combination 6 * y₁ * he1
            have hb4ne : -8 * y₁ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy0)
            simp only [ptToOver]
            rw [(mul_triple ![x₁, y₁, 1] ![x₁, y₂, 1] _ _ 2 2 rfl rfl).2 ⟨1, hb4 ▸ hb4ne⟩,
              ← mkFieldOver_scale hb4ne ![0, 1, 0] _ _]
            congr 1; funext k; fin_cases k
            · simp only [blLaw2, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, v3_mk0, hy21]
              ring
            · change -8 * y₁ ^ 3 * 1 = blLaw2 ![x₁, y₁, 1] ![x₁, y₂, 1] 1
              rw [mul_one, hb4]
            · change -8 * y₁ ^ 3 * 0 = blLaw2 ![x₁, y₁, 1] ![x₁, y₂, 1] 2
              simp only [blLaw2, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, hy21]
              ring
        · have hny : y₁ ≠ -y₂ := fun h => hy (by simpa [WeierstrassCurve.Affine.negY, WK] using h)
          have hy12 : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp (he1.trans he2.symm)).resolve_right hny
          subst hy12
          have hy0 : y₁ ≠ 0 := fun h0 => hny (by simp [h0])
          have hz : blLaw1 (![x₁, y₁, 1] : Fin 3 → L) ![x₁, y₁, 1] 2 = 8 * y₁ ^ 3 := by
            simp only [blLaw1, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two]; try simp only [v3_mk0, v3_mk1]
            linear_combination -6 * y₁ * he1
          have hzne : 8 * y₁ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy0)
          have h2y : 2 * y₁ ≠ 0 := mul_ne_zero h2L hy0
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
          simp only [ptToOver]
          rw [(mul_triple ![x₁, y₁, 1] ![x₁, y₁, 1] _ _ 2 2 rfl rfl).1 ⟨2, hz ▸ hzne⟩,
            ← mkFieldOver_scale hzne _ _ _]
          congr 1; funext k
          have hslope : ((WK K).toAffine.baseChange L).slope x₁ x₁ y₁ y₁ =
              (3 * x₁ ^ 2 + 1) / (2 * y₁) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
            simp [WK, WeierstrassCurve.Affine.negY]; ring
          fin_cases k
          · dsimp only [Matrix.cons_val_zero, v3_mk0]
            rw [WeierstrassCurve.Affine.addX, hslope]
            simp only [WK, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
              WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, map_zero,
              blLaw1, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two]
            field_simp; linear_combination -72 * x₁ * he1
          · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, v3_mk1]
            rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.addX, hslope]
            simp only [WeierstrassCurve.Affine.negY, WK, WeierstrassCurve.Affine.baseChange,
              WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
              WeierstrassCurve.map_a₃, map_zero,
              blLaw1, Matrix.cons_val_zero, Matrix.cons_val_one, v3_two]
            field_simp
            linear_combination (-72 * y₁ ^ 2 + 216 * x₁ ^ 3 + 24 * x₁) * he1
          · simp [hz]

lemma ptToOver_gal {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [Algebra K L]
    (g : L ≃ₐ[K] L) (P : ((WK K).toAffine.baseChange L).Point) :
    (Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom))
      ((Spec.map_comp (CommRingCat.ofHom (algebraMap K L))
          (CommRingCat.ofHom g.toRingHom)).symm.trans
        (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext g.commutes)))) :
      specLOver K L ⟶ specLOver K L) ≫ ptToOver P =
    ptToOver (WeierstrassCurve.Affine.Point.map g.toAlgHom P) := by
  cases P with
  | zero =>
    refine Over.OverMorphism.ext ?_
    refine (mkEMor_comp (Spec.map (CommRingCat.ofHom g.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (fun i : Fin 3 => (Scheme.ΓSpecIso (.of L)).inv.hom ((![0, 1, 0] : Fin 3 → L) i))
      (by unfold isCubicTriple; simp)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩) (by simp))).trans ?_
    congr 1
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext c; exact g.commutes c
    · funext i
      have hnat : ∀ a : L, (Spec.map (CommRingCat.ofHom g.toRingHom)).appTop.hom
          ((Scheme.ΓSpecIso (.of L)).inv.hom a) =
          (Scheme.ΓSpecIso (.of L)).inv.hom (g a) := fun a => by
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
      fin_cases i <;> dsimp only <;> rw [hnat] <;> simp
  | some x y h =>
    refine Over.OverMorphism.ext ?_
    refine (mkEMor_comp (Spec.map (CommRingCat.ofHom g.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (fun i : Fin 3 => (Scheme.ΓSpecIso (.of L)).inv.hom ((![x, y, 1] : Fin 3 → L) i))
      (by have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          simp only [WK, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_one] at heq
          have h0 : y ^ 2 - x ^ 3 - x = 0 := by linear_combination heq
          unfold isCubicTriple
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, map_sub, map_mul,
            map_pow, map_one, one_pow, mul_one, map_zero] using
            congrArg (Scheme.ΓSpecIso (.of L)).inv.hom h0)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨2, rfl⟩) (by simp))).trans ?_
    congr 1
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext c; exact g.commutes c
    · funext i
      have hnat : ∀ a : L, (Spec.map (CommRingCat.ofHom g.toRingHom)).appTop.hom
          ((Scheme.ΓSpecIso (.of L)).inv.hom a) =
          (Scheme.ΓSpecIso (.of L)).inv.hom (g a) := fun a => by
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
      fin_cases i <;> dsimp only <;> rw [hnat] <;> simp

lemma isDomain_eCoord (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] :
    IsDomain (ECoord Ω) := by
  have hcp0 : cubicPoly Ω ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → Ω)) h0; simp [cubicPoly] at this
  rw [Ideal.Quotient.isDomain_iff_prime, cubicIdeal, Ideal.span_singleton_prime hcp0]
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  have hhom : (cubicPoly Ω).IsHomogeneous 3 := cubicPoly_homog Ω
  have hne0 : cubicPoly Ω ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → Ω)) h0
    simp [cubicPoly] at this
  have hnotu : ¬ IsUnit (cubicPoly Ω) := fun hu => by
    obtain ⟨_, hc⟩ := MvPolynomial.isUnit_iff.mp hu
    have h0 : MvPolynomial.coeff (Finsupp.single 0 3) (cubicPoly Ω) = 0 :=
      (hc (Finsupp.single 0 3) (by intro h; have := Finsupp.ext_iff.mp h 0; simp at this)).eq_zero
    have h1 : MvPolynomial.coeff (Finsupp.single 0 3) (cubicPoly Ω) = -1 := by
      have hm1 : MvPolynomial.X (1 : Fin 3) ^ 2 * MvPolynomial.X (2 : Fin 3) =
          MvPolynomial.monomial (Finsupp.single 1 2 + Finsupp.single 2 1) (1 : Ω) := by
        simp [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul]
      have hm2 : MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ 2 =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 2) (1 : Ω) := by
        simp [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul]
      have hne1 : Finsupp.single (1 : Fin 3) 2 + Finsupp.single 2 1 ≠ Finsupp.single 0 3 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      have hne2 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 2 ≠ Finsupp.single 0 3 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      simp [cubicPoly, hm1, hm2, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_monomial,
        hne1, hne2]
    rw [h1] at h0; exact one_ne_zero (neg_eq_zero.mp h0)
  refine ⟨hnotu, fun a b hab => ?_⟩
  by_cases ha0 : a.totalDegree = 0
  · left
    have ha_ne : a ≠ 0 := fun h => hne0 (by simp [hab, h])
    have ha_c : a = MvPolynomial.C (MvPolynomial.constantCoeff a) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.constantCoeff_eq]
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        by_contra hne
        have hle : (m.sum fun _ e => e) ≤ 0 := ha0 ▸ MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        exact hm (Finsupp.ext fun i => by
          have : ∑ j, m j = 0 := Nat.eq_zero_of_le_zero (by simpa [Finsupp.sum_fintype] using hle)
          exact Finset.sum_eq_zero_iff.mp this i (Finset.mem_univ i))
    have hc_ne : MvPolynomial.constantCoeff a ≠ 0 := fun h => ha_ne (by rw [ha_c, h, map_zero])
    rw [ha_c]; exact (Ne.isUnit hc_ne).map MvPolynomial.C
  · by_cases hb0 : b.totalDegree = 0
    · right
      have hb_ne : b ≠ 0 := fun h => hne0 (by simp [hab, h])
      have hb_c : b = MvPolynomial.C (MvPolynomial.constantCoeff b) := by
        ext m
        by_cases hm : m = 0
        · subst hm; simp [MvPolynomial.constantCoeff_eq]
        · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
          by_contra hne
          have hle : (m.sum fun _ e => e) ≤ 0 := hb0 ▸ MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          exact hm (Finsupp.ext fun i => by
            have : ∑ j, m j = 0 := Nat.eq_zero_of_le_zero (by simpa [Finsupp.sum_fintype] using hle)
            exact Finset.sum_eq_zero_iff.mp this i (Finset.mem_univ i))
      have hc_ne : MvPolynomial.constantCoeff b ≠ 0 := fun h => hb_ne (by rw [hb_c, h, map_zero])
      rw [hb_c]; exact (Ne.isUnit hc_ne).map MvPolynomial.C
    · exfalso
      have ha_ne : a ≠ 0 := fun h => hne0 (by simp [hab, h])
      have hb_ne : b ≠ 0 := fun h => hne0 (by simp [hab, h])
      have htd3 : a.totalDegree + b.totalDegree = 3 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne, ← hab, hhom.totalDegree hne0]
      let a' := MvPolynomial.homogeneousComponent a.totalDegree a
      let b' := MvPolynomial.homogeneousComponent b.totalDegree b
      have ha'h : a'.IsHomogeneous a.totalDegree := MvPolynomial.homogeneousComponent_isHomogeneous _ _
      have hb'h : b'.IsHomogeneous b.totalDegree := MvPolynomial.homogeneousComponent_isHomogeneous _ _
      have hab' : a' * b' = cubicPoly Ω := by
        have hcomp : MvPolynomial.homogeneousComponent 3 (a * b) = a' * b' := by
          conv_lhs => rw [(MvPolynomial.sum_homogeneousComponent a).symm,
            (MvPolynomial.sum_homogeneousComponent b).symm, Finset.sum_mul]
          simp_rw [Finset.mul_sum, map_sum]
          rw [Finset.sum_eq_single a.totalDegree]
          · rw [Finset.sum_eq_single b.totalDegree]
            · have hh := ha'h.mul hb'h; rw [htd3] at hh; rw [MvPolynomial.homogeneousComponent_of_mem hh, if_pos rfl]
            · intro j hj hjb
              have hjle : j ≤ b.totalDegree := by have := Finset.mem_range.mp hj; omega
              exact (ha'h.mul (MvPolynomial.homogeneousComponent_isHomogeneous j b)) |> fun h => homog_comp_eq_zero_of_ne h (by omega)
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · intro i hi hia
            have hile : i ≤ a.totalDegree := by have := Finset.mem_range.mp hi; omega
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjle : j ≤ b.totalDegree := by have := Finset.mem_range.mp hj; omega
            exact ((MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
              (MvPolynomial.homogeneousComponent_isHomogeneous j b)) |> fun h => homog_comp_eq_zero_of_ne h (by omega)
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        rw [← hcomp, ← hab, MvPolynomial.homogeneousComponent_of_mem hhom, if_pos rfl]
      have no_lin : ∀ (ℓ q : P3 Ω), ℓ.IsHomogeneous 1 → ℓ * q = cubicPoly Ω → False := by
        intro ℓ q hℓ hℓq
        let c : Fin 3 → Ω := fun i => MvPolynomial.coeff (Finsupp.single i 1) ℓ
        have hℓ_eq : ℓ = c 0 • MvPolynomial.X 0 + c 1 • MvPolynomial.X 1 + c 2 • MvPolynomial.X 2 := by
          ext m
          simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul,
            MvPolynomial.coeff_X]
          by_cases hm1 : ∑ i, m i = 1
          · obtain ⟨i, hi1, hi0⟩ : ∃ i, m i = 1 ∧ ∀ j ≠ i, m j = 0 := by
              have : ∃ i, m i ≠ 0 := by
                by_contra h; push Not at h; simp [h] at hm1
              obtain ⟨i, hi⟩ := this
              have hle : m i ≤ 1 := by
                rw [← hm1]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have hmi : m i = 1 := by omega
              refine ⟨i, hmi, fun j hj => ?_⟩
              have := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
              rw [hm1, hmi] at this
              have hs0 : ∑ x ∈ Finset.univ.erase i, m x = 0 := by omega
              exact Finset.sum_eq_zero_iff.mp hs0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
            have hmeq : m = Finsupp.single i 1 := Finsupp.ext fun j => by
              by_cases hji : j = i
              · subst hji; simp [hi1]
              · simp [hji, hi0 j hji]
            subst hmeq; fin_cases i <;> simp [c, Finsupp.single_eq_single_iff]
          · have h0 : MvPolynomial.coeff m ℓ = 0 := by
              by_contra hne; exact hm1 (homog_sum hℓ hne)
            rw [h0]
            have hne_s : ∀ i : Fin 3, Finsupp.single i 1 ≠ m := fun i he =>
              hm1 (by rw [← he]; simp)
            simp [hne_s 0, hne_s 1, hne_s 2]
        by_cases hc1 : c 1 ≠ 0
        · let pX : Polynomial Ω :=
            (Polynomial.C (c 0 / c 1) * Polynomial.X + Polynomial.C (c 2 / c 1)) ^ 2 -
              Polynomial.X ^ 3 - Polynomial.X
          have hp0 : pX = 0 := by
            apply Polynomial.funext; intro x
            have hev := congrArg (MvPolynomial.eval (![x, -(c 0 * x + c 2) / c 1, 1] : Fin 3 → Ω)) hℓq
            have hℓ0 : MvPolynomial.eval (![x, -(c 0 * x + c 2) / c 1, 1] : Fin 3 → Ω) ℓ = 0 := by
              rw [hℓ_eq]; simp [Algebra.smul_def]; field_simp; ring
            rw [map_mul, hℓ0, zero_mul] at hev
            simp only [pX, cubicPoly, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, v3_two, Polynomial.eval_sub,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_zero] at hev ⊢
            have hsq : (-(c 0 * x + c 2) / c 1) ^ 2 = (c 0 / c 1 * x + c 2 / c 1) ^ 2 := by
              field_simp
            rw [hsq] at hev; linear_combination -hev
          have hc3 : pX.coeff 3 = -1 := by
            have h1 : (Polynomial.C (c 0 / c 1) * Polynomial.X +
                Polynomial.C (c 2 / c 1)).natDegree ≤ 1 := by compute_degree!
            have hdeg2 : ((Polynomial.C (c 0 / c 1) * Polynomial.X +
                Polynomial.C (c 2 / c 1)) ^ 2).natDegree < 3 :=
              lt_of_le_of_lt Polynomial.natDegree_pow_le (by omega)
            have hX3 : (Polynomial.X : Polynomial Ω).coeff 3 = 0 := by
              rw [Polynomial.coeff_X]; simp
            simp [pX, hX3, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2]
          rw [hp0, Polynomial.coeff_zero] at hc3
          exact one_ne_zero (neg_eq_zero.mp hc3.symm)
        · push Not at hc1
          by_cases hc0 : c 0 ≠ 0
          · let x₀ := -c 2 / c 0
            have hy : ∀ y : Ω, y ^ 2 - x₀ ^ 3 - x₀ = 0 := fun y => by
              have hev := congrArg (MvPolynomial.eval (![x₀, y, 1] : Fin 3 → Ω)) hℓq
              have hℓ0 : MvPolynomial.eval (![x₀, y, 1] : Fin 3 → Ω) ℓ = 0 := by
                rw [hℓ_eq]; simp [hc1, x₀, Algebra.smul_def, mul_div_cancel₀ _ hc0]
              rw [map_mul, hℓ0, zero_mul] at hev
              simpa [cubicPoly] using hev.symm
            have h0 := hy 0; have h1 := hy 1
            have : (1 : Ω) = 0 := by linear_combination h1 - h0
            exact one_ne_zero this
          · push Not at hc0
            have hev := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → Ω)) hℓq
            have hℓ0 : MvPolynomial.eval (![1, 0, 0] : Fin 3 → Ω) ℓ = 0 := by
              rw [hℓ_eq]; simp [hc0, hc1]
            rw [map_mul, hℓ0, zero_mul] at hev
            simp [cubicPoly] at hev
      rcases (show a.totalDegree = 1 ∨ b.totalDegree = 1 by omega) with ha1 | hb1
      · exact no_lin a' b' (ha1 ▸ ha'h) hab'
      · exact no_lin b' a' (hb1 ▸ hb'h) (mul_comm b' a' ▸ hab')

lemma isDomain_eCoord_field (L : Type) [Field L] [CharZero L] : IsDomain (ECoord L) := by
  let Ω := AlgebraicClosure L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : IsDomain (ECoord Ω) := isDomain_eCoord Ω
  let liftHom : ECoord L →+* ECoord Ω :=
    Ideal.Quotient.lift (cubicIdeal L)
      ((Ideal.Quotient.mk (cubicIdeal Ω)).comp (MvPolynomial.map (algebraMap L Ω)))
      (fun p hp => by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        simp only [RingHom.comp_apply, map_mul]
        have hc : MvPolynomial.map (algebraMap L Ω) (cubicPoly L) = cubicPoly Ω := by
          simp [cubicPoly]
        rw [hc]
        have h0 : Ideal.Quotient.mk (cubicIdeal Ω) (cubicPoly Ω) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [h0, zero_mul])
  have hinj : Function.Injective liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
      (Algebra.linearMap L Ω) (LinearMap.ker_eq_bot.mpr (algebraMap L Ω).injective)
    have hπ1 : ∀ c : L, π (algebraMap L Ω c) = c := fun c => LinearMap.congr_fun hπ c
    let proj : P3 Ω → P3 L := fun f =>
      ∑ m ∈ f.support, MvPolynomial.monomial m (π (MvPolynomial.coeff m f))
    have hproj_coeff : ∀ (f : P3 Ω) (m : Fin 3 →₀ ℕ),
        MvPolynomial.coeff m (proj f) = π (MvPolynomial.coeff m f) := fun f m => by
      simp only [proj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hm : m ∈ f.support
      · rw [Finset.sum_eq_single m (fun _ _ h => if_neg h) (fun h => absurd hm h), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun _ hb => if_neg (fun h => hm (by rwa [← h]))),
          MvPolynomial.notMem_support_iff.mp hm, map_zero]
    have hproj_map : ∀ f : P3 L, proj (MvPolynomial.map (algebraMap L Ω) f) = f := fun f => by
      ext m; rw [hproj_coeff, MvPolynomial.coeff_map, hπ1]
    have hproj_mul : ∀ (f : P3 L) (g : P3 Ω),
        proj (MvPolynomial.map (algebraMap L Ω) f * g) = f * proj g := fun f g => by
      ext m
      simp only [hproj_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_map, map_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    have hcm : cubicPoly Ω = MvPolynomial.map (algebraMap L Ω) (cubicPoly L) := by
      simp [cubicPoly]
    rw [hcm] at hq
    have hp_eq : p = cubicPoly L * proj q := by
      simpa only [hproj_map, hproj_mul] using congrArg proj hq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨proj q, hp_eq⟩)
  exact Function.Injective.isDomain liftHom hinj

lemma isIntegral_eScheme (Ω : Type) [Field Ω] [CharZero Ω] :
    IsIntegral (EScheme Ω) := by
  have : IsDomain (ECoord Ω) := isDomain_eCoord_field Ω
  have hcp_ne : cubicPoly Ω ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → Ω)) h; simp [cubicPoly] at this
  have heVar_ne : ∀ i : Fin 3, eVar Ω i ≠ 0 := fun i => by
    intro h0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hq_ne : q ≠ 0 := fun h => by
      simp only [h, mul_zero] at hq
      have := congrArg (MvPolynomial.eval (Pi.single i (1 : Ω))) hq
      simp at this
    have htd := congrArg MvPolynomial.totalDegree hq
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_mul_of_isDomain hcp_ne hq_ne,
      (cubicPoly_homog Ω).totalDegree hcp_ne] at htd
    omega
  have hAway_dom : ∀ i : Fin 3,
      IsDomain (HomogeneousLocalization.Away (EGrad Ω) (eVar Ω i)) := fun i => by
    have : IsDomain (Localization.Away (eVar Ω i)) :=
      IsLocalization.isDomain_localization
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (heVar_ne i)))
    exact Function.Injective.isDomain
      (algebraMap (HomogeneousLocalization.Away (EGrad Ω) (eVar Ω i))
        (Localization.Away (eVar Ω i)))
      (HomogeneousLocalization.val_injective _)
  have hchart_int : ∀ i : Fin 3, IsIntegral (chartOpen Ω i).toScheme := fun i => by
    have := hAway_dom i
    exact isIntegral_of_iso
      (Proj.basicOpenIsoSpec (EGrad Ω) (eVar Ω i) (eVar_mem_one Ω i) Nat.one_pos).symm
  let Ωbar := AlgebraicClosure Ω
  have : CharZero Ωbar := charZero_of_injective_algebraMap (algebraMap Ω Ωbar).injective
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial Ωbar)
    (by rw [Polynomial.degree_X_pow_sub_C (by norm_num) (2 : Ωbar)]; norm_num)
  have hr2 : r ^ 2 = 2 := sub_eq_zero.mp (by simpa using hr)
  have hr_ne : r ≠ 0 := fun h => by simp [h] at hr2
  let ptMor := mkFieldOver (K := Ω) (L := Ωbar) ![1, r, 1]
    (by unfold isCubicTriple; simp [hr2]; ring) ⟨2, one_ne_zero⟩
  let x₀ : EScheme Ω := ptMor.left (specPt Ωbar)
  have hx₀ : ∀ i : Fin 3, x₀ ∈ chartOpen Ω i := fun i => by
    change specPt Ωbar ∈ ptMor.left ⁻¹ᵁ chartOpen Ω i
    have hp := Proj.fromOfGlobalSections_preimage_basicOpen (EGrad Ω)
      (ringHomOfTriple (kToΓ (Spec.map (CommRingCat.ofHom (algebraMap Ω Ωbar))))
        (fun k => (Scheme.ΓSpecIso (.of Ωbar)).inv.hom ((![1, r, 1] : Fin 3 → Ωbar) k))
        (by have hc : isCubicTriple (![1, r, 1] : Fin 3 → Ωbar) := by
              unfold isCubicTriple; simp [hr2]; ring
            unfold isCubicTriple at hc ⊢
            rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, hc, map_zero]))
      (irrelevant_map_eq_top _ _ _ (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨2, rfl⟩)
        (by simp))) Nat.one_pos (eVar_mem_one Ω i)
    change specPt Ωbar ∈ Proj.fromOfGlobalSections _ _ _ ⁻¹ᵁ _
    rw [hp,
      ringHomOfTriple_eVar]
    have hnz : (![1, r, 1] : Fin 3 → Ωbar) i ≠ 0 := by fin_cases i <;> simp [hr_ne]
    rw [(Spec (.of Ωbar)).basicOpen_of_isUnit ((Ne.isUnit hnz).map _)]; trivial
  have : ∀ x : EScheme Ω, _root_.IsReduced ((EScheme Ω).presheaf.stalk x) := fun x => by
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have : IsDomain (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) :=
      IsLocalization.isDomain_localization x.asHomogeneousIdeal.toIdeal.primeCompl_le_nonZeroDivisors
    have : IsDomain (HomogeneousLocalization.AtPrime (EGrad Ω) x.asHomogeneousIdeal.toIdeal) :=
      Function.Injective.isDomain
        (algebraMap (HomogeneousLocalization.AtPrime (EGrad Ω) x.asHomogeneousIdeal.toIdeal)
          (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
        (HomogeneousLocalization.val_injective _)
    exact isReduced_of_injective (Proj.stalkIso' (EGrad Ω) x).toRingHom
      (Proj.stalkIso' (EGrad Ω) x).injective
  have : IsReduced (EScheme Ω) := isReduced_of_isReduced_stalk (EScheme Ω)
  have : IrreducibleSpace (EScheme Ω) :=
    { isPreirreducible_univ := fun U V hU hV ⟨u, _, huU⟩ ⟨v, _, hvV⟩ => by
        have hu_cov : u ∈ ⨆ i, chartOpen Ω i := by rw [chartOpen_iSup]; trivial
        have hv_cov : v ∈ ⨆ j, chartOpen Ω j := by rw [chartOpen_iSup]; trivial
        obtain ⟨i, hui⟩ := TopologicalSpace.Opens.mem_iSup.mp hu_cov
        obtain ⟨j, hvj⟩ := TopologicalSpace.Opens.mem_iSup.mp hv_cov
        have hci : IsPreirreducible (chartOpen Ω i : Set (EScheme Ω)) := by
          have := hchart_int i
          simpa using (IrreducibleSpace.isIrreducible_univ (chartOpen Ω i).toScheme).isPreirreducible.image
            (chartOpen Ω i).ι (chartOpen Ω i).ι.continuous.continuousOn
        have hcj : IsPreirreducible (chartOpen Ω j : Set (EScheme Ω)) := by
          have := hchart_int j
          simpa using (IrreducibleSpace.isIrreducible_univ (chartOpen Ω j).toScheme).isPreirreducible.image
            (chartOpen Ω j).ι (chartOpen Ω j).ι.continuous.continuousOn
        obtain ⟨w, hw, hwU, hwj⟩ := hci U (chartOpen Ω j) hU (chartOpen Ω j).isOpen
          ⟨u, hui, huU⟩ ⟨x₀, hx₀ i, hx₀ j⟩
        obtain ⟨z, _, hzU, hzV⟩ := hcj U V hU hV ⟨w, hwj, hwU⟩ ⟨v, hvj, hvV⟩
        exact ⟨z, trivial, hzU, hzV⟩
      toNonempty := ⟨x₀⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced (EScheme Ω)

lemma pbOpen_iSup (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    ⨆ i : Fin 3,
      (pullback.fst (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⁻¹ᵁ
        chartOpen K i) = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [TopologicalSpace.Opens.mem_iSup]
  have hx : pullback.fst (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) x ∈
      ⨆ i, chartOpen K i := by rw [chartOpen_iSup]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨i, hi⟩

noncomputable def pbPiece (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] (i : Fin 3) :
    let sMap := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    (pullback.fst (eHom K) sMap ⁻¹ᵁ chartOpen K i).toScheme ⟶ EScheme Ω :=
  let sMap := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let fi := pullback.fst (eHom K) sMap ∣_ chartOpen K i
  mkEMor ((pullback.fst (eHom K) sMap ⁻¹ᵁ chartOpen K i).ι ≫ pullback.snd (eHom K) sMap)
    (fun j => fi.appTop.hom (chartCoord K i j))
    (by have h := chartCoord_cubic K i; unfold isCubicTriple at h ⊢; dsimp only
        rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, h,
          map_zero])
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))

lemma pbPiece_compat (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] (i k : Fin 3) :
    let sMap := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    let covPb := (pullback (eHom K) sMap).openCoverOfIsOpenCover _ (pbOpen_iSup K Ω)
    pullback.fst (covPb.f i) (covPb.f k) ≫ pbPiece K Ω i =
      pullback.snd (covPb.f i) (covPb.f k) ≫ pbPiece K Ω k := by
  intro sMap covPb
  let PB := pullback (eHom K) sMap
  let Upb : Fin 3 → PB.Opens := fun a => pullback.fst (eHom K) sMap ⁻¹ᵁ chartOpen K a
  let fi : ∀ a, (Upb a).toScheme ⟶ (chartOpen K a).toScheme :=
    fun a => pullback.fst (eHom K) sMap ∣_ chartOpen K a
  let W : PB.Opens := Upb i ⊓ Upb k
  refine opens_inf_glue_ext ?_
  have hml := mkEMor_comp (PB.homOfLE (inf_le_left : W ≤ Upb i))
    ((Upb i).ι ≫ pullback.snd (eHom K) sMap) (fun j => (fi i).appTop.hom (chartCoord K i j))
    (by have h := chartCoord_cubic K i; unfold isCubicTriple at h ⊢; dsimp only
        rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, h,
          map_zero])
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))
  have hmr := mkEMor_comp (PB.homOfLE (inf_le_right : W ≤ Upb k))
    ((Upb k).ι ≫ pullback.snd (eHom K) sMap) (fun j => (fi k).appTop.hom (chartCoord K k j))
    (by have h := chartCoord_cubic K k; unfold isCubicTriple at h ⊢; dsimp only
        rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, h,
          map_zero])
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩)
      (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))
  refine hml.trans (Eq.trans ?_ hmr.symm)
  obtain ⟨u, hu⟩ := chartCoord_overlap K i k
  let g : W.toScheme ⟶ (chartOpen K i ⊓ chartOpen K k : (EScheme K).Opens).toScheme :=
    (pullback.fst (eHom K) sMap).resLE _ W (fun _ hx => hx)
  let uW : Γ(W, ⊤)ˣ := Units.map g.appTop.hom.toMonoidHom u
  have hgl : PB.homOfLE (inf_le_left : W ≤ Upb i) ≫ fi i =
      g ≫ (EScheme K).homOfLE inf_le_left := by
    apply (cancel_mono (chartOpen K i).ι).mp
    have hR : g ≫ (EScheme K).homOfLE (inf_le_left : chartOpen K i ⊓ chartOpen K k ≤ _) ≫
        (chartOpen K i).ι = W.ι ≫ pullback.fst (eHom K) sMap := by
      rw [Scheme.homOfLE_ι]; exact Scheme.Hom.resLE_comp_ι _ _
    simp only [fi, Category.assoc, hR, morphismRestrict_ι]
    exact Scheme.homOfLE_ι_assoc PB (inf_le_left : W ≤ Upb i) (pullback.fst (eHom K) sMap)
  have hgr : PB.homOfLE (inf_le_right : W ≤ Upb k) ≫ fi k =
      g ≫ (EScheme K).homOfLE inf_le_right := by
    apply (cancel_mono (chartOpen K k).ι).mp
    have hR : g ≫ (EScheme K).homOfLE (inf_le_right : chartOpen K i ⊓ chartOpen K k ≤ _) ≫
        (chartOpen K k).ι = W.ι ≫ pullback.fst (eHom K) sMap := by
      rw [Scheme.homOfLE_ι]; exact Scheme.Hom.resLE_comp_ι _ _
    simp only [fi, Category.assoc, hR, morphismRestrict_ι]
    exact Scheme.homOfLE_ι_assoc PB (inf_le_right : W ≤ Upb k) (pullback.fst (eHom K) sMap)
  symm
  refine mkEMor_scale_eq uW
    ((Scheme.homOfLE_ι_assoc _ _ _).trans (Scheme.homOfLE_ι_assoc _ _ _).symm) fun j => ?_
  have hL := congrArg (fun q => q.appTop.hom (chartCoord K k j)) hgr
  have hR := congrArg (fun q => q.appTop.hom (chartCoord K i j)) hgl
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hL hR
  rw [hL, hu j, map_mul, ← hR]; rfl

noncomputable def pbToEMap (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    pullback (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ EScheme Ω :=
  ((pullback (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).openCoverOfIsOpenCover
    _ (pbOpen_iSup K Ω)).glueMorphisms (pbPiece K Ω) (pbPiece_compat K Ω)

lemma pbToEMap_restrict (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] (i : Fin 3) :
    (pullback.fst (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⁻¹ᵁ
      chartOpen K i).ι ≫ pbToEMap K Ω = pbPiece K Ω i :=
  ((pullback (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).openCoverOfIsOpenCover
    _ (pbOpen_iSup K Ω)).ι_glueMorphisms (pbPiece K Ω) (pbPiece_compat K Ω) i

noncomputable def eToEKPiece (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω]
    (i : Fin 3) : (chartOpen Ω i).toScheme ⟶ EScheme K :=
  mkEMor ((chartOpen Ω i).ι ≫ eHom Ω ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    (chartCoord Ω i) (chartCoord_cubic Ω i) (chartCoord_span Ω i)

lemma eToEKPiece_compat (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] (i k : Fin 3) :
    let covE := (EScheme Ω).openCoverOfIsOpenCover _ (chartOpen_iSup Ω)
    pullback.fst (covE.f i) (covE.f k) ≫ eToEKPiece K Ω i =
      pullback.snd (covE.f i) (covE.f k) ≫ eToEKPiece K Ω k := by
  intro covE
  let W := chartOpen Ω i ⊓ chartOpen Ω k
  refine opens_inf_glue_ext ?_
  dsimp only [eToEKPiece]; rw [mkEMor_comp, mkEMor_comp]
  obtain ⟨u, hu⟩ := chartCoord_overlap Ω i k
  symm
  exact mkEMor_scale_eq u
    ((Scheme.homOfLE_ι_assoc _ _ _).trans (Scheme.homOfLE_ι_assoc _ _ _).symm) hu

noncomputable def eToEKMap (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    EScheme Ω ⟶ EScheme K :=
  ((EScheme Ω).openCoverOfIsOpenCover _ (chartOpen_iSup Ω)).glueMorphisms
    (eToEKPiece K Ω) (eToEKPiece_compat K Ω)

lemma eToEKMap_restrict (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] (i : Fin 3) :
    (chartOpen Ω i).ι ≫ eToEKMap K Ω = eToEKPiece K Ω i :=
  ((EScheme Ω).openCoverOfIsOpenCover _ (chartOpen_iSup Ω)).ι_glueMorphisms
    (eToEKPiece K Ω) (eToEKPiece_compat K Ω) i

lemma eToEKMap_over (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    eToEKMap K Ω ≫ eHom K = eHom Ω ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω)) :=
  ((EScheme Ω).openCoverOfIsOpenCover _ (chartOpen_iSup Ω)).hom_ext _ _ fun (i : Fin 3) =>
    (Category.assoc (chartOpen Ω i).ι (eToEKMap K Ω) (eHom K)).symm.trans
      ((congrArg (· ≫ eHom K) (eToEKMap_restrict K Ω i)).trans (mkEMor_over _ _ _ _))

lemma pbToEMap_over (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    pbToEMap K Ω ≫ eHom Ω =
      pullback.snd (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
  ((pullback (eHom K) _).openCoverOfIsOpenCover _ (pbOpen_iSup K Ω)).hom_ext _ _
    fun (i : Fin 3) =>
      (Category.assoc _ (pbToEMap K Ω) (eHom Ω)).symm.trans
        ((congrArg (· ≫ eHom Ω) (pbToEMap_restrict K Ω i)).trans
          (by dsimp only [pbPiece]; exact mkEMor_over _ _ _ _))

noncomputable def eToPbMap (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    EScheme Ω ⟶ pullback (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
  pullback.lift (eToEKMap K Ω) (eHom Ω) (eToEKMap_over K Ω)

lemma mkEMor_comp_eToEKMap {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {T : Scheme.{0}} (tToΩ : T ⟶ Spec (.of Ω)) (v : Fin 3 → Γ(T, ⊤))
    (hv : isCubicTriple v) (i : Fin 3) (h1 : v i = 1)
    (hsp : Ideal.span (Set.range v) = ⊤) :
    mkEMor (tToΩ ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω))) v hv hsp =
      mkEMor tToΩ v hv hsp ≫ eToEKMap K Ω := by
  have hpre : mkEMor tToΩ v hv hsp ⁻¹ᵁ chartOpen Ω i = ⊤ :=
    (Proj.fromOfGlobalSections_preimage_basicOpen (EGrad Ω) _ _
      Nat.one_pos (eVar_mem_one Ω i)).trans
      (by rw [ringHomOfTriple_eVar, h1, T.basicOpen_of_isUnit isUnit_one])
  have hrange : Set.range (mkEMor tToΩ v hv hsp) ⊆ (chartOpen Ω i : Set (EScheme Ω)) := by
    rintro _ ⟨x, rfl⟩
    have : x ∈ mkEMor tToΩ v hv hsp ⁻¹ᵁ chartOpen Ω i := by rw [hpre]; trivial
    exact this
  let liftM := IsOpenImmersion.lift (chartOpen Ω i).ι (mkEMor tToΩ v hv hsp)
    (by rwa [Scheme.Opens.range_ι])
  have hlift : liftM ≫ (chartOpen Ω i).ι = mkEMor tToΩ v hv hsp :=
    IsOpenImmersion.lift_fac _ _ _
  have hstep : mkEMor tToΩ v hv hsp ≫ eToEKMap K Ω = liftM ≫ eToEKPiece K Ω i :=
    (congrArg (· ≫ eToEKMap K Ω) hlift.symm).trans
      ((Category.assoc liftM (chartOpen Ω i).ι (eToEKMap K Ω)).trans
        (congrArg (liftM ≫ ·) (eToEKMap_restrict K Ω i)))
  rw [hstep, eToEKPiece, mkEMor_comp]
  have hpull := chartCoord_pullback tToΩ v hv hsp i h1 liftM hlift
  exact mkEMor_congr (by rw [← Category.assoc, ← Category.assoc, hlift, mkEMor_over])
    (funext fun j => (hpull j).symm)

lemma eBaseChange_hom_inv (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    pbToEMap K Ω ≫ eToPbMap K Ω = 𝟙 _ := by
  let sMap := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  apply pullback.hom_ext
  · rw [Category.assoc, eToPbMap, pullback.lift_fst, Category.id_comp]
    refine ((pullback (eHom K) sMap).openCoverOfIsOpenCover _ (pbOpen_iSup K Ω)).hom_ext _ _
      fun (i : Fin 3) => ?_
    let Upb := pullback.fst (eHom K) sMap ⁻¹ᵁ chartOpen K i
    let fi : Upb.toScheme ⟶ (chartOpen K i).toScheme :=
      pullback.fst (eHom K) sMap ∣_ chartOpen K i
    refine (Category.assoc Upb.ι (pbToEMap K Ω) (eToEKMap K Ω)).symm.trans ?_
    rw [pbToEMap_restrict, pbPiece,
      ← mkEMor_comp_eToEKMap (Upb.ι ≫ pullback.snd (eHom K) sMap)
        (fun j => fi.appTop.hom (chartCoord K i j)) _ i
        (by rw [chartCoord, awayRatio_self, map_one, map_one]) _]
    have hth : (Upb.ι ≫ pullback.snd (eHom K) sMap) ≫ sMap =
        fi ≫ (chartOpen K i).ι ≫ eHom K := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc,
        ← morphismRestrict_ι (pullback.fst (eHom K) sMap) (chartOpen K i), Category.assoc]
    have hfc : mkEMor (fi ≫ (chartOpen K i).ι ≫ eHom K)
        (fun j => fi.appTop.hom (chartCoord K i j))
        (by have h := chartCoord_cubic K i; unfold isCubicTriple at h ⊢; dsimp only
            rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul,
              ← map_sub, h, map_zero])
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
          (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]
              exact isUnit_one)) =
        Upb.ι ≫ pullback.fst (eHom K) sMap := by
      rw [← mkEMor_comp fi ((chartOpen K i).ι ≫ eHom K) (chartCoord K i)
        (chartCoord_cubic K i) (chartCoord_span K i), mkEMor_chartCoord]
      exact morphismRestrict_ι (pullback.fst (eHom K) sMap) (chartOpen K i)
    exact (mkEMor_congr hth rfl).trans hfc
  · rw [Category.assoc, eToPbMap, pullback.lift_snd, Category.id_comp, pbToEMap_over]

lemma eBaseChange_inv_hom (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    eToPbMap K Ω ≫ pbToEMap K Ω = 𝟙 _ := by
  let sMap := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  refine ((EScheme Ω).openCoverOfIsOpenCover _ (chartOpen_iSup Ω)).hom_ext _ _
    fun (i : Fin 3) => ?_
  let Upb := pullback.fst (eHom K) sMap ⁻¹ᵁ chartOpen K i
  let fi : Upb.toScheme ⟶ (chartOpen K i).toScheme :=
    pullback.fst (eHom K) sMap ∣_ chartOpen K i
  have hfst : (chartOpen Ω i).ι ≫ eToPbMap K Ω ≫ pullback.fst (eHom K) sMap =
      eToEKPiece K Ω i := by
    rw [eToPbMap, pullback.lift_fst]; exact eToEKMap_restrict K Ω i
  have hrange : Set.range ((chartOpen Ω i).ι ≫ eToPbMap K Ω) ⊆ (Upb : Set _) := by
    rintro _ ⟨x, rfl⟩
    change ((chartOpen Ω i).ι ≫ eToPbMap K Ω ≫ pullback.fst (eHom K) sMap) x ∈ chartOpen K i
    rw [hfst]
    have hp : eToEKPiece K Ω i ⁻¹ᵁ chartOpen K i = ⊤ :=
      (Proj.fromOfGlobalSections_preimage_basicOpen (EGrad K) _ _
        Nat.one_pos (eVar_mem_one K i)).trans
        (by rw [ringHomOfTriple_eVar,
              show chartCoord Ω i i = 1 from by rw [chartCoord, awayRatio_self, map_one],
              (chartOpen Ω i).toScheme.basicOpen_of_isUnit isUnit_one])
    have hmem : x ∈ eToEKPiece K Ω i ⁻¹ᵁ chartOpen K i := by rw [hp]; trivial
    exact hmem
  let g := IsOpenImmersion.lift Upb.ι ((chartOpen Ω i).ι ≫ eToPbMap K Ω)
    (by rwa [Scheme.Opens.range_ι])
  have hg : g ≫ Upb.ι = (chartOpen Ω i).ι ≫ eToPbMap K Ω := IsOpenImmersion.lift_fac _ _ _
  have hstep : ((chartOpen Ω i).ι ≫ eToPbMap K Ω) ≫ pbToEMap K Ω = g ≫ pbPiece K Ω i :=
    (congrArg (· ≫ pbToEMap K Ω) hg.symm).trans
      ((Category.assoc g Upb.ι (pbToEMap K Ω)).trans
        (congrArg (g ≫ ·) (pbToEMap_restrict K Ω i)))
  have hgfi : (g ≫ fi) ≫ (chartOpen K i).ι = eToEKPiece K Ω i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hg, Category.assoc, hfst]
  have hhh : g ≫ Upb.ι ≫ pullback.snd (eHom K) sMap = (chartOpen Ω i).ι ≫ eHom Ω := by
    rw [← Category.assoc, hg, Category.assoc, eToPbMap, pullback.lift_snd]
  have hvv : (fun j => g.appTop.hom (fi.appTop.hom (chartCoord K i j))) = chartCoord Ω i :=
    funext fun j => by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      exact chartCoord_pullback ((chartOpen Ω i).ι ≫ eHom Ω ≫ sMap)
        (chartCoord Ω i) (chartCoord_cubic Ω i) (chartCoord_span Ω i) i
        (by rw [chartCoord, awayRatio_self, map_one]) (g ≫ fi) hgfi j
  have hcmp : g ≫ pbPiece K Ω i =
      mkEMor ((chartOpen Ω i).ι ≫ eHom Ω) (chartCoord Ω i)
        (chartCoord_cubic Ω i) (chartCoord_span Ω i) :=
    (mkEMor_comp g (Upb.ι ≫ pullback.snd (eHom K) sMap)
      (fun j => fi.appTop.hom (chartCoord K i j))
      (by have h := chartCoord_cubic K i; unfold isCubicTriple at h ⊢; dsimp only
          rw [← map_pow, ← map_mul, ← map_pow, ← map_sub, ← map_pow, ← map_mul, ← map_sub, h,
            map_zero])
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
        (by dsimp only; rw [chartCoord, awayRatio_self, map_one, map_one]; exact isUnit_one))).trans
      (mkEMor_congr hhh hvv)
  exact (Category.assoc (chartOpen Ω i).ι _ _).symm.trans
    (hstep.trans (hcmp.trans ((mkEMor_chartCoord Ω i).trans (Category.comp_id _).symm)))

noncomputable def eBaseChangeIso (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] :
    pullback (eHom K) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ≅ EScheme Ω where
  hom := pbToEMap K Ω
  inv := eToPbMap K Ω
  hom_inv_id := eBaseChange_hom_inv K Ω
  inv_hom_id := eBaseChange_inv_hom K Ω

instance instGeometricallyIntegralEOver (K : Type) [Field K] [CharZero K] :
    GeometricallyIntegral (EOver K).hom := by
  change GeometricallyIntegral (eHom K)
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro L _ _ Y fst snd hpb
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsIntegral (EScheme L) := isIntegral_eScheme L
  exact isIntegral_of_iso ((eBaseChangeIso K L).symm ≪≫ hpb.isoPullback.symm)

lemma over_ext_on_algClosure {K : Type} [Field K] [CharZero K]
    {X : Over (Spec (CommRingCat.of K))}
    [LocallyOfFiniteType X.hom]
    (hInt : IsIntegral ((Over.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).obj X).left)
    {α β : X ⟶ EOver K}
    (hpts : ∀ t : specLOver K (AlgebraicClosure K) ⟶ X, t ≫ α = t ≫ β) :
    α = β := by
  let Ω := AlgebraicClosure K
  let s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let F := Over.pullback s
  apply F.map_injective
  refine Over.OverMorphism.ext ?_
  let X' := F.obj X
  let E' := F.obj (EOver K)
  have : IsIntegral X'.left := hInt
  have : IsProper E'.hom := by dsimp [E', F]; infer_instance
  have : LocallyOfFiniteType X'.hom := by dsimp [X', F]; infer_instance
  have : JacobsonSpace X'.left := LocallyOfFiniteType.jacobsonSpace X'.hom
  have hαw : (F.map α).left ≫ E'.hom = X'.hom := (F.map α).w
  have : LocallyOfFiniteType ((F.map α).left ≫ E'.hom) := by rw [hαw]; infer_instance
  refine ext_of_apply_eq E'.hom Set.univ isClosed_univ.isLocallyClosed dense_univ
    (fun x _ hxc => ?_) (by rw [(F.map α).w, (F.map β).w])
  obtain ⟨⟨c, hc⟩, heq⟩ := (pointEquivClosedPoint X'.hom).surjective ⟨x, hxc⟩
  have hcx : c (IsLocalRing.closedPoint Ω) = x := congrArg Subtype.val heq
  let t : specLOver K Ω ⟶ X :=
    Over.homMk (c ≫ pullback.fst X.hom s) (by
      change (c ≫ pullback.fst X.hom s) ≫ X.hom = s
      rw [Category.assoc, pullback.condition, ← Category.assoc, show c ≫ pullback.snd X.hom s = 𝟙 _ from hc, Category.id_comp])
  have ht : t.left ≫ α.left = t.left ≫ β.left := congrArg CommaMorphism.left (hpts t)
  have hlift : ∀ γ : X ⟶ EOver K, c ≫ (F.map γ).left =
      pullback.lift (t.left ≫ γ.left) (𝟙 (Spec (.of Ω))) (by
        exact (Category.assoc _ _ _).trans
          ((congrArg (t.left ≫ ·) γ.w).trans (t.w.trans (Category.id_comp s).symm))) := fun γ => by
    apply pullback.hom_ext
    · simp only [F, Over.pullback_map_left, Category.assoc, pullback.lift_fst]
      exact (Category.assoc _ _ _).symm
    · simp only [F, Over.pullback_map_left, Category.assoc, pullback.lift_snd]; exact hc
  have hc_eq : c ≫ (F.map α).left = c ≫ (F.map β).left := by
    rw [hlift α, hlift β]; congr 1
  rw [← hcx]
  exact congrArg (fun q : Spec (.of Ω) ⟶ E'.left => q (IsLocalRing.closedPoint Ω)) hc_eq

noncomputable instance instMonObjEOver (K : Type) [Field K] [CharZero K] : MonObj (EOver K) where
  one := oneE K
  mul := mulE K
  one_mul := by
    let s := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have hI : IsIntegral ((Over.pullback s).obj (𝟙_ _ ⊗ EOver K)).left := by
      have : IsIntegral ((Over.pullback s).obj (EOver K)).left := by dsimp; infer_instance
      exact isIntegral_of_iso (X := ((Over.pullback s).obj (EOver K)).left) ((Over.forget _).mapIso ((Over.pullback s).mapIso (λ_ (EOver K)).symm))
    have : LocallyOfFiniteType (𝟙_ _ ⊗ EOver K).hom := by dsimp; infer_instance
    refine over_ext_on_algClosure hI fun t => ?_
    obtain ⟨P, hP⟩ := (ptOverEquiv K (AlgebraicClosure K)).surjective (t ≫ snd _ _)
    change ptToOver P = t ≫ snd _ _ at hP
    have ht : t ≫ (oneE K ▷ EOver K) = lift (ptToOver 0) (ptToOver P) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst, ptToOver_zero, ← Category.assoc]
        congr 1; exact Subsingleton.elim _ _
      · simpa using hP.symm
    rw [← Category.assoc, ht, ← ptToOver_add, zero_add, hP]; rfl
  mul_one := by
    let s := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have hI : IsIntegral ((Over.pullback s).obj (EOver K ⊗ 𝟙_ _)).left := by
      have : IsIntegral ((Over.pullback s).obj (EOver K)).left := by dsimp; infer_instance
      exact isIntegral_of_iso (X := ((Over.pullback s).obj (EOver K)).left) ((Over.forget _).mapIso ((Over.pullback s).mapIso (ρ_ (EOver K)).symm))
    have : LocallyOfFiniteType (EOver K ⊗ 𝟙_ _).hom := by dsimp; infer_instance
    refine over_ext_on_algClosure hI fun t => ?_
    obtain ⟨P, hP⟩ := (ptOverEquiv K (AlgebraicClosure K)).surjective (t ≫ fst _ _)
    change ptToOver P = t ≫ fst _ _ at hP
    have ht : t ≫ (EOver K ◁ oneE K) = lift (ptToOver P) (ptToOver 0) := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa using hP.symm
      · rw [Category.assoc, whiskerLeft_snd, lift_snd, ptToOver_zero, ← Category.assoc]
        congr 1; exact Subsingleton.elim _ _
    rw [← Category.assoc, ht, ← ptToOver_add, add_zero, hP]; rfl
  mul_assoc := by
    let s := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    let F := Over.pullback s
    have : IsIntegral (F.obj (EOver K) ⊗ F.obj (EOver K)).left := by dsimp [F]; infer_instance
    have : IsIntegral (F.obj (EOver K ⊗ EOver K)).left :=
      isIntegral_of_iso (X := (F.obj (EOver K) ⊗ F.obj (EOver K)).left)
        ((Over.forget _).mapIso (Functor.Monoidal.μIso F (EOver K) (EOver K)))
    have : IsIntegral (F.obj (EOver K ⊗ EOver K) ⊗ F.obj (EOver K)).left := by
      have : IsLocallyNoetherian (F.obj (EOver K ⊗ EOver K)).left := by dsimp [F]; infer_instance
      have : GeometricallyIntegral (F.obj (EOver K)).hom := by dsimp [F]; infer_instance
      have : Flat (F.obj (EOver K)).hom := by dsimp [F]; infer_instance
      have : UniversallyOpen (F.obj (EOver K)).hom := by dsimp [F]; infer_instance
      exact inferInstanceAs
        (IsIntegral (pullback (F.obj (EOver K ⊗ EOver K)).hom (F.obj (EOver K)).hom))
    have hEEE : IsIntegral (F.obj ((EOver K ⊗ EOver K) ⊗ EOver K)).left :=
      isIntegral_of_iso (X := (F.obj (EOver K ⊗ EOver K) ⊗ F.obj (EOver K)).left)
        ((Over.forget _).mapIso (Functor.Monoidal.μIso F (EOver K ⊗ EOver K) (EOver K)))
    have : LocallyOfFiniteType ((EOver K ⊗ EOver K) ⊗ EOver K).hom := by dsimp; infer_instance
    refine over_ext_on_algClosure hEEE fun t => ?_
    obtain ⟨P, hP⟩ := (ptOverEquiv K (AlgebraicClosure K)).surjective (t ≫ fst _ _ ≫ fst _ _)
    obtain ⟨Q, hQ⟩ := (ptOverEquiv K (AlgebraicClosure K)).surjective (t ≫ fst _ _ ≫ snd _ _)
    obtain ⟨R, hR⟩ := (ptOverEquiv K (AlgebraicClosure K)).surjective (t ≫ snd _ _)
    change ptToOver P = _ at hP; change ptToOver Q = _ at hQ; change ptToOver R = _ at hR
    have htl : t ≫ (mulE K ▷ EOver K) = lift (ptToOver (P + Q)) (ptToOver R) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst, ptToOver_add, ← Category.assoc]
        congr 1; apply CartesianMonoidalCategory.hom_ext
        · simpa [Category.assoc] using hP.symm
        · simpa [Category.assoc] using hQ.symm
      · simpa using hR.symm
    have htr : t ≫ (α_ _ _ _).hom ≫ (EOver K ◁ mulE K) =
        lift (ptToOver P) (ptToOver (Q + R)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [Category.assoc] using hP.symm
      · rw [Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd, ptToOver_add,
          ← Category.assoc, ← Category.assoc]
        congr 1; apply CartesianMonoidalCategory.hom_ext
        · simpa [Category.assoc] using hQ.symm
        · simpa [Category.assoc] using hR.symm
    rw [← Category.assoc, htl, ← ptToOver_add, add_assoc, ptToOver_add, ← htr]
    simp only [Category.assoc]

noncomputable instance instGrpObjEOver (K : Type) [Field K] [CharZero K] : GrpObj (EOver K) where
  inv := invE K
  left_inv := by
    let s := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have hE : IsIntegral ((Over.pullback s).obj (EOver K)).left := by dsimp; infer_instance
    refine over_ext_on_algClosure hE fun t => ?_
    obtain ⟨P, rfl⟩ := (ptOverEquiv K (AlgebraicClosure K)).surjective t
    have hl : ptToOver P ≫ lift (invE K) (𝟙 (EOver K)) = lift (ptToOver (-P)) (ptToOver P) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ptToOver_neg]
    change (ptToOver P ≫ lift (invE K) (𝟙 _)) ≫ mulE K = ptToOver P ≫ toUnit _ ≫ oneE K
    rw [hl, ← ptToOver_add, neg_add_cancel, ptToOver_zero, ← Category.assoc]
    congr 1; exact Subsingleton.elim _ _
  right_inv := by
    let s := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have hE : IsIntegral ((Over.pullback s).obj (EOver K)).left := by dsimp; infer_instance
    refine over_ext_on_algClosure hE fun t => ?_
    obtain ⟨P, rfl⟩ := (ptOverEquiv K (AlgebraicClosure K)).surjective t
    have hl : ptToOver P ≫ lift (𝟙 (EOver K)) (invE K) = lift (ptToOver P) (ptToOver (-P)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ptToOver_neg]
    change (ptToOver P ≫ lift (𝟙 _) (invE K)) ≫ mulE K = ptToOver P ≫ toUnit _ ≫ oneE K
    rw [hl, ← ptToOver_add, add_neg_cancel, ptToOver_zero, ← Category.assoc]
    congr 1; exact Subsingleton.elim _ _

noncomputable def ptAddEquiv (K : Type) [Field K] [CharZero K]
    (L : Type) [Field L] [Algebra K L] :
    let _ : IsCommMonObj (EOver K) := isCommMonObj_of_isProper_of_geometricallyIntegral (EOver K)
    ((WK K).toAffine.baseChange L).Point ≃+ Additive (specLOver K L ⟶ EOver K) :=
  let _ : IsCommMonObj (EOver K) := isCommMonObj_of_isProper_of_geometricallyIntegral (EOver K)
  { ptOverEquiv K L with
    map_add' := fun P Q => ptToOver_add P Q }

end M3

section Bridge

open OMA.S_mo_199638 AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open scoped BigOperators Classical MonObj

noncomputable abbrev e5Over : Over (Spec (CommRingCat.of M2.K5)) :=
  M3.EOver M2.K5

noncomputable def e5PtEquiv : M2.W5Pt ≃+ AbVarPoints M2.K5 e5Over :=
  M3.ptAddEquiv M2.K5 (PadicAlgCl 5)

lemma e5_gal_compat (g : AbsGal M2.K5) (P : M2.W5Pt) :
    galAbVarMap M2.K5 e5Over g (e5PtEquiv P) =
      e5PtEquiv (WeierstrassCurve.Affine.Point.map g.toAlgHom P) :=
  M3.ptToOver_gal g P

lemma zHat_mul_right_continuous (w : Multiplicative ZHat) :
    Continuous (fun z : Multiplicative ZHat => z * w) := by
  let _ : ∀ N : ℕ+, TopologicalSpace (ZMod N) := fun _ => ⊥
  let _ : ∀ N : ℕ+, DiscreteTopology (ZMod N) := fun _ => ⟨rfl⟩
  change @Continuous ZHat ZHat instTopologicalSpaceZHat instTopologicalSpaceZHat
    (fun z : ZHat => z + Multiplicative.toAdd w)
  refine Continuous.subtype_mk (continuous_pi fun N => ?_) _
  have hev : Continuous (fun z : ZHat => z.1 N) :=
    (continuous_apply N).comp continuous_subtype_val
  have hadd : Continuous (fun a : ZMod N => a + (Multiplicative.toAdd w).1 N) :=
    continuous_of_discreteTopology
  exact hadd.comp hev

lemma e5Pt_open_stabilizer (P : M2.W5Pt) :
    ∃ U : Set (AbsGal M2.K5), IsOpen U ∧ (1 : AbsGal M2.K5) ∈ U ∧
      ∀ g ∈ U, WeierstrassCurve.Affine.Point.map g.toAlgHom P = P := by
  cases P with
  | zero =>
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩
  | some x y _ =>
    let Ex : IntermediateField M2.K5 (PadicAlgCl 5) := IntermediateField.adjoin M2.K5 {x}
    let Ey : IntermediateField M2.K5 (PadicAlgCl 5) := IntermediateField.adjoin M2.K5 {y}
    have : FiniteDimensional M2.K5 Ex :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have : FiniteDimensional M2.K5 Ey :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    refine ⟨(Ex.fixingSubgroup : Set (AbsGal M2.K5)) ∩ (Ey.fixingSubgroup : Set (AbsGal M2.K5)),
      Ex.fixingSubgroup_isOpen.inter Ey.fixingSubgroup_isOpen,
      ⟨Ex.fixingSubgroup.one_mem, Ey.fixingSubgroup.one_mem⟩, ?_⟩
    rintro g ⟨hgx, hgy⟩
    have hx : g.toAlgHom x = x := hgx ⟨x, IntermediateField.subset_adjoin M2.K5 {x} rfl⟩
    have hy : g.toAlgHom y = y := hgy ⟨y, IntermediateField.subset_adjoin M2.K5 {y} rfl⟩
    rw [WeierstrassCurve.Affine.Point.map_some]
    simp_rw [hx, hy]

lemma e5_inertiaFixedRep_isDiscrete :
    isDiscreteZHatMod (inertiaFixedRep M2.K5 e5Over M2.inertiaSub M2.unramTopIso) := by
  let R := inertiaFixedRep M2.K5 e5Over M2.inertiaSub M2.unramTopIso
  intro m
  obtain ⟨U, hUopen, h1U, hUfix⟩ := e5Pt_open_stabilizer (e5PtEquiv.symm m.1)
  have hQopen : IsOpen ((QuotientGroup.mk : AbsGal M2.K5 → AbsGal M2.K5 ⧸ M2.inertiaSub) '' U) :=
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap U hUopen
  let V : Set (Multiplicative ZHat) :=
    M2.unramTopIso ⁻¹' ((QuotientGroup.mk : AbsGal M2.K5 → AbsGal M2.K5 ⧸ M2.inertiaSub) '' U)
  have hVopen : IsOpen V := hQopen.preimage M2.unramTopIso.continuous
  have h1V : (1 : Multiplicative ZHat) ∈ V := ⟨1, h1U, (map_one M2.unramTopIso).symm⟩
  have hVfix : ∀ v ∈ V, R.ρ v m = m := by
    rintro v ⟨g, hgU, hgv⟩
    apply Subtype.ext
    change (unramifiedGalAction M2.K5 e5Over M2.inertiaSub (M2.unramTopIso v) m).1 = m.1
    rw [← hgv]
    change galAbVarMap M2.K5 e5Over g m.1 = m.1
    rw [← e5PtEquiv.apply_symm_apply m.1, e5_gal_compat, hUfix g hgU]
  rw [isOpen_iff_forall_mem_open]
  intro z₀ hz₀
  refine ⟨(fun z : Multiplicative ZHat => z * z₀⁻¹) ⁻¹' V, ?_,
    hVopen.preimage (zHat_mul_right_continuous z₀⁻¹), ?_⟩
  · intro z hz
    have hz0 : R.ρ z₀ m = m := hz₀
    have hzz : R.ρ (z * z₀⁻¹) m = m := hVfix (z * z₀⁻¹) hz
    calc R.ρ z m = R.ρ (z * z₀⁻¹ * z₀) m := by rw [inv_mul_cancel_right]
      _ = R.ρ (z * z₀⁻¹) (R.ρ z₀ m) := by rw [map_mul]; rfl
      _ = m := by rw [hz0, hzz]
  · change z₀ * z₀⁻¹ ∈ V
    rw [mul_inv_cancel]
    exact h1V

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_199638.main) := by
  intro hmain
  let M : DiscreteZHatMod :=
    ⟨inertiaFixedRep M2.K5 e5Over M2.inertiaSub M2.unramTopIso, e5_inertiaFixedRep_isDiscrete⟩
  let F : M2.W5Pt →+ M2.W5Pt := WeierstrassCurve.Affine.Point.map M2.frobLift.toAlgHom
  have hsigma : ∀ (m : M.obj.V) (Q : M2.W5Pt), m.1 = e5PtEquiv Q →
      (M1.sigmaEnd M m).1 = e5PtEquiv (F Q) := by
    intro m Q hm
    change (unramifiedGalAction M2.K5 e5Over M2.inertiaSub
      (M2.unramTopIso (Multiplicative.ofAdd M2.zHatOne)) m).1 = e5PtEquiv (F Q)
    rw [M2.unramTopIso_one]
    change galAbVarMap M2.K5 e5Over M2.frobLift m.1 = e5PtEquiv (F Q)
    rw [hm, e5_gal_compat]
  have hsigma_iter : ∀ (j : ℕ) (m : M.obj.V) (Q : M2.W5Pt), m.1 = e5PtEquiv Q →
      ((M1.sigmaEnd M)^[j] m).1 = e5PtEquiv ((F^[j]) Q) := by
    intro j
    induction j with
    | zero => intro m Q hm; exact hm
    | succ j ih =>
      intro m Q hm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hsigma _ _ (ih m Q hm)
  have hP1_inv : ∀ g ∈ M2.inertiaSub,
      galAbVarMap M2.K5 e5Over g (e5PtEquiv M2.ptP1) = e5PtEquiv M2.ptP1 := by
    obtain ⟨Q₀, hQi, _, hQeq⟩ := M2.exists_universal_five_norm_W5 0
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton,
      Function.iterate_zero, id_eq] at hQeq
    intro g hg
    rw [← hQeq, e5_gal_compat, hQi g hg]
  let P₁ : M.obj.V := ⟨e5PtEquiv M2.ptP1, hP1_inv⟩
  have hP₁_nt : ∀ n : ℕ, 0 < n → n • P₁ ≠ 0 := by
    intro n hn h0
    have hval : (n • P₁).1 = 0 := congrArg Subtype.val h0
    change n • e5PtEquiv M2.ptP1 = 0 at hval
    rw [← map_nsmul] at hval
    exact M2.ptP1_nontorsion n hn (e5PtEquiv.injective (hval.trans (map_zero e5PtEquiv).symm))
  have hQ_ex : ∀ r : ℕ, ∃ q : M.obj.V,
      (M1.sigmaEnd M)^[5 ^ r] q = q ∧
      ∑ j ∈ Finset.range (5 ^ r), (M1.sigmaEnd M)^[j] q = P₁ := by
    intro r
    obtain ⟨Q₀, hQi, hQper, hQtr⟩ := M2.exists_universal_five_norm_W5 r
    let q : M.obj.V := ⟨e5PtEquiv Q₀, fun g hg => by rw [e5_gal_compat, hQi g hg]⟩
    refine ⟨q, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hsigma_iter (5 ^ r) q Q₀ rfl]
      exact congrArg e5PtEquiv hQper
    · have hsum_val : (∑ j ∈ Finset.range (5 ^ r), (M1.sigmaEnd M)^[j] q).1 =
          ∑ j ∈ Finset.range (5 ^ r), ((M1.sigmaEnd M)^[j] q).1 :=
        AddSubgroup.val_finsetSum _ _ _
      rw [hsum_val]
      have hterms : ∑ j ∈ Finset.range (5 ^ r), ((M1.sigmaEnd M)^[j] q).1 =
          ∑ j ∈ Finset.range (5 ^ r), e5PtEquiv ((F^[j]) Q₀) :=
        Finset.sum_congr rfl fun j _ => hsigma_iter j q Q₀ rfl
      rw [hterms, ← map_sum]
      exact congrArg e5PtEquiv hQtr
  let Q : ℕ → M.obj.V := fun r => (hQ_ex r).choose
  let _ : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
  obtain ⟨β, hβ_ne, hβ_kill⟩ := M1.exists_right_kernel_ext1 M P₁ hP₁_nt Q
    (fun r => (hQ_ex r).choose_spec.1) (fun r => (hQ_ex r).choose_spec.2)
  have hfd : FiniteDimensional ℚ_[5] M2.K5 := by unfold M2.K5; infer_instance
  have hnd := @hmain M1.instContainsZeroDiscrete M1.instClosedKernelsDiscrete
    M1.instClosedCokernelsDiscrete M1.instClosedFinProds M1.ext2ZEquiv
    5 M2.instFactPrime5 M2.K5 hfd M2.inertiaSub rfl M2.instInertiaNormal
    M2.unramTopIso e5Over (M3.instIsProperEOver M2.K5)
    (M3.instGeometricallyIntegralEOver M2.K5) (M3.instGrpObjEOver M2.K5)
    e5_inertiaFixedRep_isDiscrete 1 (by omega)
  refine hβ_ne (hnd.2 β fun α => ?_)
  change M1.ext2ZEquiv (α.comp β _) = 0
  rw [hβ_kill α, map_zero]

end Bridge

end Mo199638

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199638.main) :=
  Mo199638.disproof_aux
